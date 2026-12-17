#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <stdexcept>
#include <type_traits>
#include <vector>

struct State {
    int gap;
    int length;
};

struct Progress {
    int bound = 0;
    int lastProcessed = 3;
    int horizon = 3;
    int bestLength = 2;
    int firstBestEndpoint = 3;
    int lastBestEndpoint = 3;
    int requestedEndpoint = 0;
    int requestedLength = 0;
    std::uint64_t endpoints = 0;
    std::uint64_t states = 0;
};

constexpr int ringSize = 1 << 20;
constexpr std::uint64_t formatVersion = 1;

template <class T>
void writeValue(std::ostream &out, const T &value) {
    static_assert(std::is_trivially_copyable_v<T>);
    out.write(reinterpret_cast<const char *>(&value), sizeof(value));
}

template <class T>
void readValue(std::istream &in, T &value) {
    static_assert(std::is_trivially_copyable_v<T>);
    in.read(reinterpret_cast<char *>(&value), sizeof(value));
    if (!in) throw std::runtime_error("incomplete checkpoint");
}

using Buckets = std::vector<std::vector<State>>;

void checkpoint(const std::string &name, const Progress &progress, const Buckets &buckets) {
    if (name.empty()) return;
    const std::string temporary = name + ".tmp";
    std::ofstream out(temporary, std::ios::binary | std::ios::trunc);
    out.exceptions(std::ios::badbit | std::ios::failbit);
    writeValue(out, formatVersion);
    writeValue(out, progress);
    for (int p = progress.lastProcessed + 1; p <= progress.horizon; ++p) {
        const auto &states = buckets[static_cast<std::size_t>(p % ringSize)];
        if (states.empty()) continue;
        writeValue(out, p);
        writeValue(out, states.size());
        for (const auto &state : states) writeValue(out, state);
    }
    writeValue(out, 0);
    out.close();
    if (std::rename(temporary.c_str(), name.c_str()) != 0)
        throw std::runtime_error("checkpoint rename failed");
}

bool restore(const std::string &name, Progress &progress, Buckets &buckets, int limit) {
    if (name.empty()) return false;
    std::ifstream in(name, std::ios::binary);
    if (!in) return false;
    std::uint64_t version;
    readValue(in, version);
    if (version != formatVersion) throw std::runtime_error("different checkpoint version");
    Progress saved{};
    readValue(in, saved);
    if (saved.bound != progress.bound || saved.requestedEndpoint != progress.requestedEndpoint ||
        saved.lastProcessed < 3 || saved.horizon > limit ||
        saved.horizon - saved.lastProcessed >= ringSize)
        throw std::runtime_error("checkpoint parameters do not match");
    for (;;) {
        int p;
        readValue(in, p);
        if (p == 0) break;
        if (p <= saved.lastProcessed || p > saved.horizon)
            throw std::runtime_error("checkpoint endpoint outside the active interval");
        auto &states = buckets[static_cast<std::size_t>(p % ringSize)];
        std::size_t count;
        readValue(in, count);
        if (!states.empty() || count == 0 || count >= ringSize)
            throw std::runtime_error("invalid checkpoint bucket");
        states.resize(count);
        for (auto &state : states) readValue(in, state);
    }
    progress = saved;
    return true;
}

void report(std::ostream &out, const char *status, const Progress &progress) {
    out << status << " bound " << progress.bound
        << " length " << progress.bestLength
        << " first maximizing endpoint " << progress.firstBestEndpoint
        << " last maximizing endpoint " << progress.lastBestEndpoint
        << " last processed endpoint " << progress.lastProcessed
        << " frontier horizon " << progress.horizon
        << " endpoints " << progress.endpoints
        << " states " << progress.states
        << " requested endpoint " << progress.requestedEndpoint
        << " length there " << progress.requestedLength << '\n';
}

int main(int argc, char **argv) {
    if (argc != 4 && argc != 5) return 2;
    Progress progress{};
    progress.bound = std::atoi(argv[1]);
    const int limit = std::atoi(argv[2]);
    progress.requestedEndpoint = std::atoi(argv[3]);
    if (progress.bound < 0 || progress.bound >= ringSize || limit < 3 || limit > 2100000000)
        return 2;
    const std::string checkpointName = argc == 5 ? argv[4] : "";
    Buckets buckets(ringSize);
    const bool resumed = restore(checkpointName, progress, buckets, limit);
    if (!resumed) {
        buckets[3].push_back({1, 2});
        if (progress.requestedEndpoint == 3) progress.requestedLength = 2;
    }

    std::vector<bool> composite(std::size_t(limit / 2) + 1);
    std::vector<int> primes{2};
    for (int p = 3; p <= limit; p += 2) {
        if (composite[static_cast<std::size_t>(p / 2)]) continue;
        primes.push_back(p);
        if (p <= limit / p)
            for (std::int64_t m = std::int64_t(p) * p; m <= limit; m += 2 * p)
                composite[static_cast<std::size_t>(m / 2)] = true;
    }

    std::vector<unsigned> rangeMaximum;
    auto prime = std::lower_bound(primes.begin(), primes.end(),
                                 progress.lastProcessed + (resumed ? 1 : 0));
    for (; prime != primes.end() && *prime <= progress.horizon; ++prime) {
        const int q = *prime;
        auto &current = buckets[static_cast<std::size_t>(q % ringSize)];
        if (current.empty()) continue;
        const auto lastGap = current.front().gap;
        const int firstGap = current.back().gap;
        const auto maxOffset = std::int64_t(lastGap) + progress.bound;
        if (maxOffset >= ringSize) {
            report(std::cerr, "bucket-size limit", progress);
            return 4;
        }
        if (q + maxOffset > limit) {
            if (resumed || progress.lastProcessed > 3) checkpoint(checkpointName, progress, buckets);
            report(std::cerr, "sieve limit", progress);
            return 3;
        }

        // The gaps arrive in decreasing order because predecessors are visited by value.
        // Traverse them in reverse and keep a monotone queue of states eligible for the next gap.
        rangeMaximum.resize(current.size());
        unsigned added = 0, front = 0, back = 0;
        const int low = std::max(1, firstGap - progress.bound);
        auto successor = std::lower_bound(prime + 1, primes.end(), q + low);
        for (; successor != primes.end() && *successor <= q + maxOffset; ++successor) {
            const int r = *successor;
            const int gap = r - q;
            while (added < current.size()) {
                const unsigned index = unsigned(current.size() - 1 - added);
                if (current[index].gap > gap + progress.bound) break;
                while (back > front && current[rangeMaximum[back - 1]].length <= current[index].length)
                    --back;
                rangeMaximum[back++] = index;
                ++added;
            }
            while (front < back && current[rangeMaximum[front]].gap < gap - progress.bound)
                ++front;
            if (front == back) continue;

            const int length = current[rangeMaximum[front]].length + 1;
            buckets[static_cast<std::size_t>(r % ringSize)].push_back({gap, length});
            progress.horizon = std::max(progress.horizon, r);
            if (r == progress.requestedEndpoint)
                progress.requestedLength = std::max(progress.requestedLength, length);
            if (length > progress.bestLength) {
                progress.bestLength = length;
                progress.firstBestEndpoint = progress.lastBestEndpoint = r;
            } else if (length == progress.bestLength) {
                progress.firstBestEndpoint = std::min(progress.firstBestEndpoint, r);
                progress.lastBestEndpoint = std::max(progress.lastBestEndpoint, r);
            }
        }

        progress.states += current.size();
        current.clear();
        if (current.capacity() > 64) std::vector<State>().swap(current);
        progress.lastProcessed = q;
        ++progress.endpoints;
        if (progress.endpoints % 5000000 == 0) {
            checkpoint(checkpointName, progress, buckets);
            report(std::cerr, "progress", progress);
        }
    }
    checkpoint(checkpointName, progress, buckets);
    report(std::cout, "exhausted", progress);
}

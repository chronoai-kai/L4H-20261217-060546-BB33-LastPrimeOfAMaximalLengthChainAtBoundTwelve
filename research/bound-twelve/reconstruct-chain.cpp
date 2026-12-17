#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <filesystem>
#include <chrono>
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
        out.write(reinterpret_cast<const char *>(states.data()), states.size() * sizeof(State));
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
        in.read(reinterpret_cast<char *>(states.data()), count * sizeof(State));
        if (!in) throw std::runtime_error("incomplete checkpoint bucket");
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

std::vector<int> sieve(int limit) {
    std::vector<bool> composite(std::size_t(limit / 2) + 1);
    std::vector<int> primes{2};
    for (int p = 3; p <= limit; p += 2) {
        if (composite[static_cast<std::size_t>(p / 2)]) continue;
        primes.push_back(p);
        if (p <= limit / p)
            for (std::int64_t m = std::int64_t(p) * p; m <= limit; m += 2 * p)
                composite[static_cast<std::size_t>(m / 2)] = true;
    }

    return primes;
}

template <class Save>
void advance(Progress &progress, Buckets &buckets, const std::vector<int> &primes,
             int limit, int through, bool resumed, Save save) {
    std::vector<unsigned> rangeMaximum;
    auto prime = std::lower_bound(primes.begin(), primes.end(),
                                 progress.lastProcessed + (resumed ? 1 : 0));
    for (; prime != primes.end() && *prime <= through && *prime <= progress.horizon; ++prime) {
        const int q = *prime;
        auto &current = buckets[static_cast<std::size_t>(q % ringSize)];
        if (current.empty()) continue;
        const auto lastGap = current.front().gap;
        const int firstGap = current.back().gap;
        const auto maxOffset = std::int64_t(lastGap) + progress.bound;
        if (maxOffset >= ringSize) throw std::runtime_error("bucket-size limit");
        save(q, current, progress, buckets);

        // The gaps arrive in decreasing order because predecessors are visited by value.
        // Traverse them in reverse and keep a monotone queue of states eligible for the next gap.
        rangeMaximum.resize(current.size());
        unsigned added = 0, front = 0, back = 0;
        const int low = std::max(1, firstGap - progress.bound);
        auto successor = std::lower_bound(prime + 1, primes.end(), q + low);
        for (; successor != primes.end() && *successor <= std::min<std::int64_t>(limit, q + maxOffset); ++successor) {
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
    }
}


std::string snapshotName(const std::string &directory, int boundary) {
    return directory + "/" + std::to_string(boundary) + ".bin";
}

struct Range {
    std::size_t start = 0;
    std::size_t count = 0;
};

void initialize(Buckets &buckets, Progress &progress) {
    buckets[3].push_back({1, 2});
    if (progress.requestedEndpoint == 3) progress.requestedLength = 2;
}

int main(int argc, char **argv) {
    try {
        if (argc != 6 && argc != 7)
            throw std::runtime_error("usage: reconstruct-chain scan BOUND ENDPOINT BLOCK_SIZE SNAPSHOTS [RESUME_BOUNDARY]\n"
                                     "       reconstruct-chain chain BOUND ENDPOINT BLOCK_SIZE SNAPSHOTS LENGTH");
        const auto start = std::chrono::steady_clock::now();
        const std::string mode = argv[1];
        const int bound = std::stoi(argv[2]);
        const int endpoint = std::stoi(argv[3]);
        const int blockSize = std::stoi(argv[4]);
        const std::string directory = argv[5];
        if (bound < 0 || bound >= ringSize || endpoint < 3 || endpoint > 2000000000 ||
            blockSize < 3 || blockSize > 10000000)
            throw std::runtime_error("parameters exceed supported range");
        const auto primes = sieve(endpoint);
        const Progress initial{bound, 3, 3, 2, 3, 3, endpoint};
        if (mode == "scan") {
            Progress progress = initial;
            Buckets buckets(ringSize);
            int previousBoundary = 0;
            if (argc == 7) {
                previousBoundary = std::stoi(argv[6]);
                if (previousBoundary <= 0 || previousBoundary % blockSize ||
                    !restore(snapshotName(directory, previousBoundary), progress, buckets, endpoint) ||
                    progress.lastProcessed > previousBoundary)
                    throw std::runtime_error("invalid resume boundary");
            } else {
                if (!std::filesystem::create_directory(directory))
                    throw std::runtime_error("snapshot directory already exists");
                initialize(buckets, progress);
            }

            advance(progress, buckets, primes, endpoint, endpoint, previousBoundary > 0,
                [&](int q, const std::vector<State> &, const Progress &before, const Buckets &frontier) {
                    const int boundary = ((q - 1) / blockSize) * blockSize;
                    while (previousBoundary < boundary) {
                        previousBoundary += blockSize;
                        checkpoint(snapshotName(directory, previousBoundary), before, frontier);
                    }
                    if (before.endpoints && before.endpoints % 5000000 == 0)
                        report(std::cerr, "scanning", before);
                });
            report(std::cerr, "scan finished", progress);
            if (progress.requestedLength < 2) throw std::runtime_error("requested endpoint unreachable");
        } else if (mode == "chain" && argc == 7) {
            int q = endpoint;
            int length = std::stoi(argv[6]);
            if (length < 2 || length > endpoint) throw std::runtime_error("invalid length");
            int nextGap = 0;
            std::vector<int> reversed;
            std::size_t nextReport = 250000;
            std::vector<State> history;
            while (length > 1) {
                const int boundary = ((q - 1) / blockSize) * blockSize;
                std::vector<Range> ranges(static_cast<std::size_t>(q - boundary));
                history.clear();
                Progress progress = initial;
                Buckets buckets(ringSize);
                if (boundary == 0) {
                    initialize(buckets, progress);
                } else if (!restore(snapshotName(directory, boundary), progress, buckets, endpoint) ||
                           progress.lastProcessed > boundary) {
                    throw std::runtime_error("missing or invalid snapshot for requested block");
                }

                advance(progress, buckets, primes, endpoint, q, boundary > 0,
                    [&](int current, const std::vector<State> &states, const Progress &, const Buckets &) {
                        ranges.at(current - boundary - 1) = {history.size(), states.size()};
                        history.insert(history.end(), states.begin(), states.end());
                    });
                while (q > boundary && length > 1) {
                    const auto range = ranges.at(q - boundary - 1);
                    const auto first = history.begin() + range.start;
                    const auto past = first + range.count;
                    const auto parent = std::find_if(first, past, [&](State candidate) {
                        return candidate.length == length &&
                               (nextGap == 0 || std::abs(candidate.gap - nextGap) <= bound);
                    });
                    if (parent == past)
                        throw std::runtime_error("no compatible rank at endpoint " + std::to_string(q) +
                                                 " with length " + std::to_string(length));
                    reversed.push_back(q);
                    nextGap = parent->gap;
                    q -= nextGap;
                    --length;
                }
                if (reversed.size() >= nextReport) {
                    std::cerr << "reconstructed " << reversed.size() << " terms through " << q << '\n';
                    nextReport = (reversed.size() / 250000 + 1) * 250000;
                }
            }
            if (q != 2) throw std::runtime_error("chain did not end at seed prime 2");
            reversed.push_back(q);
            std::reverse(reversed.begin(), reversed.end());
            for (const int p : reversed) std::cout << p << '\n';
            std::cerr << "chain finished with " << reversed.size() << " terms ending at " << endpoint << '\n';
        } else {
            throw std::runtime_error("invalid mode or argument count");
        }
        std::cerr << "elapsed seconds "
                  << std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count() << '\n';
    } catch (const std::exception &error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}

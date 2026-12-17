#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>

using Word = std::uint64_t;

Word powerMod(Word base, Word exponent, Word modulus) {
    Word result = 1;
    for (; exponent > 0; exponent >>= 1) {
        if (exponent % 2) result = result * base % modulus;
        base = base * base % modulus;
    }
    return result;
}

// The bases 2, 7, and 61 determine primality up to 4,759,123,141.
bool isPrime(Word n) {
    if (n == 2) return true;
    if (n < 2 || n % 2 == 0) return false;
    Word odd = n - 1;
    unsigned shifts = 0;
    while (odd % 2 == 0) {
        odd /= 2;
        ++shifts;
    }
    for (Word base : {2, 7, 61}) {
        if (base % n == 0) continue;
        Word power = powerMod(base % n, odd, n);
        if (power == 1 || power == n - 1) continue;
        for (unsigned i = 1; i < shifts && power != n - 1; ++i)
            power = power * power % n;
        if (power != n - 1) return false;
    }
    return true;
}

int main(int argc, char **argv) {
    const auto start = std::chrono::steady_clock::now();
    try {
        if (argc != 5)
            throw std::runtime_error("usage: check-chain-witness BOUND ENDPOINT LENGTH FILE");
        const auto bound = std::stoll(argv[1]);
        const auto endpoint = std::stoll(argv[2]);
        const auto length = std::stoll(argv[3]);
        if (bound < 0 || endpoint < 3 || endpoint > 2000000000 || length < 2 || length > endpoint)
            throw std::runtime_error("invalid parameters");
        std::ifstream input(argv[4]);
        if (!input) throw std::runtime_error("cannot read witness");
        std::int64_t count = 0, previous = 0, previousGap = 0;
        std::int64_t maxSecondDifference = 0;
        for (std::string line; std::getline(input, line);) {
            std::size_t parsed = 0;
            const std::int64_t p = std::stoll(line, &parsed);
            ++count;
            if (parsed != line.size() || p <= previous || p > endpoint ||
                (count < 3 && p != count + 1) || !isPrime(p))
                throw std::runtime_error("invalid prime at position " + std::to_string(count));
            const std::int64_t gap = p - previous;
            if (count > 2) {
                const std::int64_t secondDifference = std::abs(gap - previousGap);
                if (secondDifference > bound)
                    throw std::runtime_error("gap difference exceeded at position " + std::to_string(count));
                maxSecondDifference = std::max(maxSecondDifference, secondDifference);
            }
            previousGap = gap;
            previous = p;
        }
        if (!input.eof() || count != length || previous != endpoint)
            throw std::runtime_error("unexpected end, length, or endpoint");
        std::cout << "verified " << count << " primes, ending at " << previous
                  << ", maximum gap difference " << maxSecondDifference << '\n';
    } catch (const std::exception &error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
    std::cout << "elapsed seconds "
              << std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count() << '\n';
}

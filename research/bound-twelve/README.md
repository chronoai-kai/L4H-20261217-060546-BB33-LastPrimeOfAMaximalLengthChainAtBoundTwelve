# A reconstructed prime chain at bound twelve

The attached list contains 2,964,603 primes. It begins with 2 and 3 and ends at 1,280,522,207. A separate C++ checker verified primality, strict increase, length and every successive gap change. The largest absolute gap change was 12.

The frozen proposition also asks for a universal upper bound on the length. The independent exhaustive replay reached 27,844,816,615 states and obtained the same maximum. A complete Lean proof still needs kernel-checked certificates for attainment and the upper bound. [Frozen proposition](../../lean/targets/proposition/Target.lean)

## Check the attached witness

Run from this directory with a C++17 compiler, gzip and shasum.

~~~sh
work=$(mktemp -d)
c++ -O3 -std=c++17 -Wall -Wextra -pedantic check-chain-witness.cpp -o "$work/check-prime-chain-witness"
gzip -dc bound12-witness.txt.gz > "$work/bound12-witness.txt"
shasum -a 256 "$work/bound12-witness.txt"
"$work/check-prime-chain-witness" 12 1280522207 2964603 "$work/bound12-witness.txt"
~~~

The SHA-256 of the decompressed list is 8961f7f175effddeb81ff583250c03299d7e9ab68fa0a0304cd0997108cb051d. The verifier uses the deterministic Miller–Rabin bases 2, 7 and 61 on the stated integer range. [Primality test](https://doi.org/10.1090/S0025-5718-1993-1192971-8)

## Reconstruct the witness

The first pass keeps the longest attainable length for every live pair of consecutive primes and saves the frontier after ranges of three million integers. The second pass replays each needed range and follows predecessors whose ranks decrease by one until it reaches the initial pair. The independent checker then uses the resulting list as its sole input.

~~~sh
c++ -O3 -std=c++17 -Wall -Wextra -pedantic reconstruct-chain.cpp -o "$work/reconstruct-prime-chain"
"$work/reconstruct-prime-chain" scan 12 1280522207 3000000 "$work/bound12-snapshots"
"$work/reconstruct-prime-chain" chain 12 1280522207 3000000 "$work/bound12-snapshots" 2964603 > "$work/bound12-reconstructed.txt"
cmp "$work/bound12-witness.txt" "$work/bound12-reconstructed.txt"
~~~

The scan and backward replay took about 746 and 723 seconds on an Apple arm64 machine. The separate checkpointed upper-bound replay can be run with the commands below. Its sieve limit is 1.7 billion and it reports any reachable transition range that exceeds that limit.

~~~sh
c++ -O3 -std=c++17 -Wall -Wextra -pedantic verify-chain-checkpointed.cpp -o "$work/replay-prime-chain-upper"
"$work/replay-prime-chain-upper" 12 1700000000 1280522207
~~~

Esteban Crespi de Valldaura supplied the problem and original values in OEIS A181437. ElonSG independently reproduced the state count and identified the last gap of 5,344. Codex with GPT-6 implemented the block replay and independently checked the reconstructed chain. The report and witness are available under CC BY 4.0. [OEIS entry](https://oeis.org/A181437) · [Independent computation](https://github.com/lean4human/L4H-20261217-060546-BB33-LastPrimeOfAMaximalLengthChainAtBoundTwelve/issues/2#issuecomment-7805208580) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

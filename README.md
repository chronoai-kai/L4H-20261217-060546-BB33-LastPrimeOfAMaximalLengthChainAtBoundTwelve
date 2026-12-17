# Last prime of a longest chain at bound twelve

## Original statement

Prove that for $b=12$ there is a longest admissible list of length $2964603$ whose last term is $1280522207$.

## Source or original work

Esteban Crespi de Valldaura, OEIS A181437, revision thirty five. The starting primes and the bound on successive gap changes follow the entry and its search rule.

## Definitions and assumptions

For a positive integer $b$, call a finite list $p_0,\ldots,p_{t-1}$ admissible if it consists of strictly increasing primes, begins with $2,3$ and satisfies $|p_{i+2}+p_i-2p_{i+1}|\le b$ for every $0\le i<t-2$. Primes may be skipped. Length counts both starting terms.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Lengths of increasing prime sequences with bounded second differences

https://raw.githubusercontent.com/oeis/oeisdata/4061f521d552fb414d05d1b7d3d77ef55902cbfb/seq/A181/A181437.seq

File SHA-256: b4ec45d93b5aa3bc488e01625018cec15832a90c0ba7cec1b7bd88c6b532314e

Largest prime at bound twelve, line 5, with length from line 2

%S A181437 4,57,57,421,421,1860,1860,24661,24661,380028,380028,2964603,2964603
%N A181437 Size of the longest increasing sequence of primes starting with 2, 3 and with second-order differences bounded by n.
%C A181437 For n > 1, a(2n + 1) = a(2n) because after the primes (2,3,5), all second differences are even numbers. It is not known if the sequence remains finite for all n.
%C A181437 To give an idea of the size of the sequences, the largest prime in the sequence corresponding to a(12) is 1280522207.

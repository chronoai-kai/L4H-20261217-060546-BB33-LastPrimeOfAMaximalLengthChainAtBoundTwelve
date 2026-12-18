from functools import lru_cache
from pathlib import Path
import sys

@lru_cache(None)
def factors(n):
    if n == 1:
        return ()
    result = []
    d = 2
    while d*d <= n:
        while n % d == 0:
            result.append(d)
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        result.append(n)
    return tuple(result)

@lru_cache(None)
def cert(p):
    fs = factors(p - 1)
    for a in range(1, p):
        if pow(a, p - 1, p) == 1 and all(pow(a, (p - 1)//r, p) != 1 for r in set(fs)):
            children = ", ".join(cert(q) for q in fs)
            return f".node {p} {a} [{children}]"
    raise ValueError(f"No primality certificate for {p}")

if __name__ == "__main__":
    import argparse
    from time import monotonic

    parser = argparse.ArgumentParser()
    parser.add_argument("path", type=Path)
    parser.add_argument("--chunk-size", type=int, default=64)
    args = parser.parse_args()
    if args.chunk_size < 1:
        parser.error("chunk size must be positive")
    started = monotonic()
    try:
        witness = list(map(int, args.path.read_text().splitlines()))
        assert len(witness) == 2964603 and witness[:2] == [2, 3]
        assert witness[-1] == 1280522207
        size = args.chunk_size
        center = len(witness) // 2
        windows = (("First", 2), ("Middle", center), ("Last", len(witness) - 2*size))
        for title, start in windows:
            outputs = ["import WitnessChunks", ""]
            for chunk in range(2):
                offset = start + chunk * size
                x, y = witness[offset-2:offset]
                block = witness[offset:offset+size]
                assert len(block) == size
                continuation = [x, y] + block
                assert all(a < b for a, b in zip(continuation, continuation[1:]))
                assert all(abs(a + c - 2*b) <= 12 for a, b, c in
                           zip(continuation, continuation[1:], continuation[2:]))
                proof = ",\n  ".join(cert(p) for p in block)
                name = f"witness{title}{chunk}"
                outputs.extend([
                    f"def {name} : List PrimeChainPratt := [",
                    f"  {proof}",
                    "]", "",
                    f"theorem {name}Valid : chainSegment 12 {x} {y} "
                    f"({name}.map PrimeChainPratt.value) :=",
                    "  chainSegment_of_check (by decide +kernel)",
                    "",
                ])
            p, q = witness[start-2:start]
            left = f"witness{title}0"
            right = f"witness{title}1"
            joined = f"(({left} ++ {right}).map PrimeChainPratt.value)"
            outputs.extend([
                f"theorem witness{title}Window : chainSegment 12 {p} {q} {joined} := by",
                "  rw [List.map_append]",
                f"  exact chainSegment_append {left}Valid {right}Valid",
                f"#print axioms witness{title}Window",
            ])
            if title == "First":
                outputs.extend([
                    "theorem witnessFirstPrefix :",
                    f"    length181437 12 {2+2*size} := by",
                    f"  exact ⟨2 :: 3 :: {joined}, "
                    "chain181437_of_chainSegment witnessFirstWindow, by decide +kernel⟩",
                    "#print axioms witnessFirstPrefix",
                ])
            Path(f"Block{title}.lean").write_text("\n".join(outputs) + "\n")
            print(f"window={title} first_index={start} terms={2*size} start_pair={p},{q} "
                  f"last_term={witness[start+2*size-1]}", flush=True)
        print("reason=generated each of the selected witness windows")
    finally:
        print(f"elapsed_seconds={monotonic()-started:.3f}")

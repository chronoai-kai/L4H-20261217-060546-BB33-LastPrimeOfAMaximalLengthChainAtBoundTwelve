from bisect import bisect_left, bisect_right
from collections import defaultdict
from math import isqrt
from time import monotonic


def primes_up_to(limit):
    sieve = bytearray(b"\1") * (limit+1)
    sieve[:2] = b"\0\0"
    for p in range(2, isqrt(limit)+1):
        if sieve[p]:
            sieve[p*p::p] = b"\0" * ((limit-p*p)//p+1)
    return [p for p, prime in enumerate(sieve) if prime]


def bitmaps_pass(q, row, next_scores):
    for level in set(row.values()):
        reachable = sum(1 << gap for gap, score in row.items() if score == level)
        for shift in (1,2,4,8,9):
            reachable |= reachable << shift
        too_low = sum(1 << (r-q+12) for r, score in next_scores.items() if score <= level)
        if reachable & too_low:
            return False
    return True


def replay(bound, cutoff):
    primes = primes_up_to(2*cutoff+bound)
    rows = defaultdict(dict, {3: {1: 2}})
    endpoints = states = retained = checked = 0
    selected = None
    for q in primes[1:bisect_right(primes,cutoff)]:
        row = rows.pop(q, {})
        if not row:
            continue
        endpoints += 1
        states += len(row)
        first = bisect_left(primes, q+max(1,min(row)-bound))
        stop = bisect_right(primes, q+max(row)+bound)
        winners = set()
        exact = {}
        for r in primes[first:stop]:
            gap = r-q
            compatible = [(score,-old) for old,score in row.items() if abs(old-gap) <= bound]
            winner = max(compatible, default=(0,0))
            exact[r] = winner[0]
            if winner[0]:
                winners.add(-winner[1])
        retained += len(winners)
        for r, expect in exact.items():
            gap=r-q
            observed=max((row[old] for old in winners if abs(old-gap)<=bound), default=0)
            assert expect==observed
            checked+=1
            if observed:
                assert gap not in rows[r]
                rows[r][gap]=observed+1
        if selected is None and q>1000 and len(row)>len(winners)>0:
            selected=(q,len(row),len(winners),len(exact))
            assert bound == 12
            next_scores = {r: score+1 if score else 0 for r,score in exact.items()}
            assert bitmaps_pass(q,row,next_scores)
            lowered = next(r for r,score in exact.items() if score)
            next_scores[lowered] -= 1
            assert not bitmaps_pass(q,row,next_scores)
            print("bitmap control q",q,"accepted exact scores and rejected a one-point decrease at",lowered)
    assert selected is not None
    print("bound",bound,"processed q up to",cutoff,"endpoints",endpoints,"incoming states",states)
    print("retained incoming winners",retained,"checked prime successor windows",checked)
    print("first tested reduction beyond 1000",*selected)
    print("unprocessed successor endpoints",len(rows),"unprocessed states",sum(map(len,rows.values())))
    print("stopping reason: requested endpoint cutoff")


start=monotonic()
try:
    replay(12,75000)
finally:
    print(f"elapsed seconds {monotonic()-start:.3f}")

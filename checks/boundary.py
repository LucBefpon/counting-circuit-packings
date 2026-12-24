"""Direct test of the deletion boundary on finite basis systems.

Enumerate all nonempty equicardinal basis families on at most five
labelled elements and filter by basis exchange. Also test a larger
rank-four example. Use no representation or duality computations.
"""

from collections import Counter
from itertools import combinations
from math import comb

stats = Counter()


def bits(S):
    while S:
        b = S & -S
        yield b
        S -= b


def exchange(bases):
    for a in bases:
        for b in bases:
            for x in bits(a & ~b):
                if not any((a ^ x ^ y) in bases for y in bits(b & ~a)):
                    return False
    return True


def independent_families(sets,start=0,used=0):
    yield ()
    for i in range(start,len(sets)):
        s = sets[i]
        if s & used:
            continue
        for rest in independent_families(sets,i+1,used | s):
            yield (s,)+rest


def check(n,bases):
    E = (1<<n)-1
    ranks = [max((b & S).bit_count() for b in bases) for S in range(E+1)]
    independent = {S for S,r in enumerate(ranks) if S.bit_count()==r}
    circuits = [C for C in range(1,E+1)
                if C not in independent and all(C ^ x in independent for x in bits(C))]
    packings = list(independent_families(circuits))
    hist = Counter(len(p) for p in packings)
    pi = max(hist)
    best = [p for p in packings if len(p)==pi]
    d = n-ranks[E]-pi
    assert d>=0
    stats["matroids"] += 1
    for A in bases:
        fundamental = []
        for i in bits(E ^ A):
            c, = [z for z in circuits if not z & ~(A|i)]
            fundamental.append(c)
        maxlen = 0
        for fam in independent_families(fundamental):
            maxlen = max(maxlen,len(fam))
            X = sum(fam)
            kappa = ranks[X]+ranks[E ^ X]-ranks[E]
            assert kappa>=0 and ranks[X]==X.bit_count()-len(fam)
            residual = Counter(len(p) for p in packings if not X & sum(p))
            reconstructed = Counter()
            for i,mult in residual.items():
                for j in range(len(fam)+1):
                    reconstructed[i+j] += mult*comb(len(fam),j)
            assert reconstructed <= hist
            assert (reconstructed == hist)==(kappa==0)
            assert (reconstructed[1] < hist[1])==(kappa>0)
            forced = all(set(fam)<=set(p) for p in best)
            assert (reconstructed[pi]==hist[pi])==forced
            stats["splits"] += 1
            stats["positive connectivity"] += int(kappa>0)
            stats["strict despite forcing"] += int(kappa>0 and forced)
        assert len(fundamental)-maxlen <= 2*d
        stats["bases"] += 1


def main():
    for n in range(6):
        previous = stats["matroids"]
        for r in range(n+1):
            candidates = [S for S in range(1<<n) if S.bit_count()==r]
            for mask in range(1,1<<len(candidates)):
                bases = {candidates[i] for i in range(len(candidates)) if mask>>i & 1}
                if exchange(bases):
                    check(n,bases)
        print(n,"labels",stats["matroids"]-previous,"basis systems")
    pairs = [3,12,48,192]
    excluded = {a|b for a,b in list(combinations(pairs,2))[:5]}
    special = {B for B in range(256) if B.bit_count()==4}-excluded
    assert len(special)==65 and exchange(special)
    check(8,special)
    for k in sorted(stats):
        print(k,stats[k])
    assert stats["strict despite forcing"]
    print("PASS   rank boundary, first coefficient, leading coefficient, and cover size")


if __name__=="__main__":
    assert __debug__
    main()

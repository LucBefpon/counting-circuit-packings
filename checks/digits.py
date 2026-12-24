"""Exact tests of the two field digits and the three-pair short construction.

The top count uses local elimination and accumulates integer multiplicities
by actual zero spans. Its comparison sums over subspaces independently.
All occurrences have their own private coordinate even for repeated inputs.
"""

from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from matrices import Field, units
from anchors import even_space, minimal

stats = Counter()


def projective(F,x):
    t = next(a for a in x if a)
    return F.scale(F.inv[t], x)


def mixed_count(F, D, Y, replicated):
    # A uniform group type is processed in one batch by support of the
    # *set* of shifts used. Surjections preserve labelled multiplicity.
    count = 0
    for f in F.vectors(D):
        if not any(f) or projective(F,f)!=f:
            continue
        zeros = [x for x in Y if not F.dot(f,x)]
        initial = frozenset(F.span(zeros,D))
        spans = Counter({initial:1})
        for offsets, copies in replicated.items():
            if not copies:
                continue
            pivot_sets = []
            for z in F.el:
                fibre = [x for x in offsets if F.add[z][F.dot(f,x)]==0]
                if fibre:
                    pivot_sets.append([F.minus(y,fibre[0]) for y in fibre[1:]])
            assert pivot_sets
            new = Counter()
            for k in range(1,min(len(pivot_sets),copies)+1):
                ways = sum((-1)**(k-i)*comb(k,i)*i**copies for i in range(k+1))
                for choice in combinations(pivot_sets,k):
                    add = [x for xs in choice for x in xs]
                    for zero,num in spans.items():
                        new[frozenset(F.span([*zero,*add],D))] += num*ways
            spans = new
        count += sum(num for s,num in spans.items() if len(s)==F.q**(D-1))
    return count


def certificate(F,D,Y,groups):
    # Test the three distinct roles of the first three unit pairs.
    zero = (0,)*D
    assert len({projective(F,y) for y in Y})==len(Y)
    assert all(len(set(g))==len(g) and g[0]==zero for g in groups)
    basis = units(D)
    picked = {k:[] for k in range(3)}
    for v in basis:
        ids = [i for i,g in enumerate(groups) if g==(zero,v)]
        assert len(ids)>=3
        for k in picked:
            picked[k].append(ids[k])
    assert len(set(sum(picked.values(),[])))==3*D
    # Incidence scan at the full standard basis. Each projected witness
    # consists of one remaining core and one private position.
    def supp(x):
        return {j for j,c in enumerate(x) if c}
    retired = set()
    for i in picked[0]:
        hit = (supp(groups[i][1]) | {D+i}) - retired
        assert len(hit)==2
        retired |= hit
    assert len(retired)==2*D and set(range(D))<=retired
    chosen = {groups[i][1]:i for i in picked[1]}
    assert F.rank(chosen,D)==D
    reachable = {chosen[groups[i][1]] for i in picked[2]}
    assert reachable==set(picked[1])
    omitted = set(range(len(groups)))-set(picked[0])-set(picked[1])
    assert F.rank((groups[i][1] for i in picked[2] if i in omitted),D)==D
    # Each omitted unit and every core direction is contracted. Exactly
    # 2D parallel pairs remain off the core, one coordinate per pair.
    assert Counter(len(groups[i]) for i in set(range(len(groups)))-omitted)=={2:2*D}
    stats["simple dual and three-pair certificates"] += 1


def read_signed(value,base,h):
    z = (value+base**h//2)//base**h
    return (z+base//2)%base-base//2


def field_digits(q):
    F = Field(q)
    # Work in dimension two so we can compare with every subspace explicitly.
    r,D,h = 2,3,1
    zero = (0,)*D
    e = units(D)
    Y = e + [F.minus(x,F.scale(c,e[0])) for x in e[1:] for c in range(2,q)]
    t = 4*(r+1)**2*(q-1).bit_length()
    base = 1 << t
    legal = [(1,x) for x in F.el]
    vertical = [(0,x) for x in range(1,q)]
    # A repeated legal position can exclude a line from degree h. Lists
    # may also overlap, so the coefficient is computed counting positions.
    for good,bad in [
        (legal,vertical), (legal,vertical+[(1,1)]),
        (legal+[(1,0)],vertical+[(1,1)]), (legal,vertical+legal),
    ]:
        pos = good*t + bad*((h+1)*t)
        p = (D+len(pos))*(q-1).bit_length()+2
        groups = [(zero,y) for y in Y for _ in range(p)]
        for x in pos:
            first = F.neg[F.dot((1,1),x)]
            groups.append((zero,e[0],(first,)+x))
        certificate(F,D,Y,groups)
        raw = len(groups)+mixed_count(F,D,Y,Counter(groups))
        top = (raw-len(groups)) >> (p*len(Y))
        spaces = {frozenset(F.span([x],2)) for x in F.vectors(2)}
        spaces.add(frozenset(F.vectors(2)))
        test = 0
        for s in spaces:
            c = 2-F.rank(s,2)
            test += ((-1)**c*q**comb(c,2)) << sum(x in s for x in pos)
        assert top==test
        expected = -sum(good.count(x)==h and x not in bad for x in legal)
        assert read_signed(top,base,h) == expected
        stats["signed decodes"] += 1
        stats["largest raw bit length"] = max(stats["largest raw bit length"],raw.bit_length())
    # A zero position can have equal non-pivot offsets without invalidating
    # the count, but it precludes the simplicity certificate.
    for positions in ([(1,0)],[(1,0),(0,1)],[(1,0),(1,0),(0,1),(0,0)]):
        p = (D+len(positions))*(q-1).bit_length()+2
        groups = [(zero,y) for y in Y for _ in range(p)]
        for x in positions:
            groups.append((zero,e[0],(F.neg[F.dot((1,1),x)],)+x))
        top = mixed_count(F,D,Y,Counter(groups)) >> (p*len(Y))
        n = len(positions)
        assert top == sum(F.rank([x for i,x in enumerate(positions) if mask>>i&1],2)==2
                          for mask in range(1<<n))
        stats["direct position checks"] += 1


def circulation(q, n, edges):
    # Edges start with the oriented path 0--1--...--n-1. Each chord
    # goes in the increasing direction and closes along the tree in reverse.
    F = Field(q)
    full = [(i,i+1) for i in range(n-1)]+edges
    D = len(edges)
    Y = units(D)
    v = [tuple(F.neg[1] if a<=i<b else 0 for a,b in edges)
         for i in range(n-1)]+Y
    assert all(any(x) for x in v)
    groups = [((0,)*D,x) for x in v for _ in range(3)]
    certificate(F,D,Y,groups)
    assert D+2*len(groups) <= 19*D
    obtained = mixed_count(F,D,Y,Counter(groups))
    expected = sum(8**x.bit_count() for x in minimal(even_space(full)))
    assert obtained == expected
    stats["weighted short field evaluations"] += 1


def main():
    for q in (2,3,4):
        field_digits(q)
        circulation(q,2,[(0,1),(0,1)])
        circulation(q,3,[(0,1),(1,2),(0,2)])
        circulation(q,4,[(0,2),(1,3),(0,3)])
        circulation(q,4,[(0,1),(1,2),(2,3),(0,3)])
    for key in sorted(stats):
        print(key,stats[key])
    print("PASS   two digits over GF(2), GF(3), GF(4), and signed flows")


if __name__ == "__main__":
    assert __debug__
    main()

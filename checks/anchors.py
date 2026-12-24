"""Bounded graph checks using edge masks and binary even spaces.

Exercise arbitrary optimal anchors, including nonfundamental ones,
and the stored product on true column coordinates. No review imports.
"""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb

stats = Counter()


def even_space(edges):
    incidence = [(1 << u) ^ (1 << v) for u,v in edges]
    boundary = [0]
    for inc in incidence:
        boundary.extend([x ^ inc for x in boundary])
    return [mask for mask,b in enumerate(boundary) if not b]


def rank(space):
    assert len(space).bit_count() == 1
    return len(space).bit_length()-1


def minimal(space):
    out = []
    for v in sorted(space, key=lambda c: (c.bit_count(),c)):
        if v and not any(c & v == c for c in out):
            out.append(v)
    return out


def packings(cycles, start=0, used=0):
    yield ()
    for i in range(start,len(cycles)):
        c = cycles[i]
        if not used & c:
            for p in packings(cycles, i+1, used | c):
                yield (c,)+p


def coordinates(space):
    # Choose edge labels that distinguish the rows of the projected space.
    use = []
    mask = 0
    for i in range(max(space).bit_length()):
        if any(x & (1<<i) and not x & mask for x in space):
            use.append(i)
            mask |= 1<<i
    table = {x:sum(((x>>i)&1)<<j for j,i in enumerate(use)) for x in space}
    assert len(set(table.values())) == len(space) == 1<<len(use)
    return table


def product_table(space, records, families, loops):
    basis = coordinates(space)
    size = len(space)
    n = max(space).bit_length()
    h = rank(space)
    tab = [Counter({(0,0,0):1}) for _ in space]
    assert len(records) == len(set(records))
    for c in records:
        tab[basis[c]][1,basis[c].bit_count(),c.bit_count()] += 1
    for k in range(h):
        bit = 1<<k
        for s in range(size):
            if not s & bit:
                continue
            prod = Counter()
            for (t,l,w),v in tab[s].items():
                for (d,a,b),q in tab[s ^ bit].items():
                    if l+a <= h and w+b <= n:
                        prod[t+d,l+a,w+b] += v*q
            tab[s] = prod
    for k in range(h):
        bit = 1<<k
        for s in range(size):
            if s & bit:
                tab[s].subtract(tab[s ^ bit])
    count = Counter()
    for x,bits in basis.items():
        free = loops + sum(m for D,m in families.items() if not x & D)
        fixed = sum(m-1 for D,m in families.items() if x & D)
        for (t,l,w),v in tab[bits].items():
            if not v or l != bits.bit_count() or w != x.bit_count():
                continue
            assert v>0
            for i in range(free+1):
                count[t+i] += (v << fixed)*comb(free,i)
            if any(x & D == D and m>1 for D,m in families.items()):
                stats["two-hit terms on repeated pairs"] += 1
    return count


def recover(space,cycles,pi):
    coord = coordinates(space)
    current = cycles[:]
    out = []
    while pi:
        left, right = 0,len(space)
        while right-left>1:
            mid = (left+right)//2
            allowed = [c for c in current if coord[c]>=mid]
            feasible = product_table(space,allowed,{},0)[pi]
            if feasible:
                left = mid
            else:
                right = mid
        c, = [x for x in current if coord[x]==left]
        out.append(c)
        current = [x for x in current if not x & c]
        pi -= 1
        stats["recovered members"] += 1
    return tuple(sorted(out))


def check_anchor(space,cycles,groups,loops,hist):
    b = rank(space)-len(groups)
    assert b >= 0
    digons = defaultdict(list)
    long = []
    for C in groups:
        if C.bit_count()>2:
            long.append(C)
        else:
            assert C.bit_count()==2
            direction = tuple((C & row).bit_count() % 2 for row in space)
            assert any(direction)
            digons[direction].append(C)
    assert len(long) <= max(0,2*(b-1))
    assert len(digons) <= (3*b-3 if b>1 else b)
    kept = {cs[0]:len(cs) for cs in digons.values()}
    lost = sum(sum(cs[1:]) for cs in digons.values())
    reduced = sorted({x & ~lost for x in space})
    assert rank(reduced) == b + len(kept) + len(long)
    assert rank(reduced) <= (6*b-5 if b>1 else 2*b)
    pure = long+list(kept)
    projected_min = minimal(reduced)
    mixed = [c for c in projected_min if not any(c & D == D for D in pure)]
    records = long+mixed
    originals = [c for c in cycles if c not in groups or c in long]
    multiplicities = Counter(c & ~lost for c in originals)
    assert set(multiplicities)==set(records)
    for r,m in multiplicities.items():
        assert m==1<<sum(k-1 for D,k in kept.items() if D&r)
    assert hist == product_table(reduced,records,kept,loops)
    stats["optimal anchors"] += 1
    stats["nonminimal pure pairs"] += sum(c not in projected_min for c in kept)
    stats["anchors with omissions"] += int(bool(lost))
    stats["anchors with several repeated directions"] += int(sum(m>1 for m in kept.values())>1)
    # Fundamental compatibility would require private edges isolating the
    # designated cycles in a forest basis. In particular a pure retained
    # cycle would remain minimal, so nonminimality tests the broader case.


def verify(edges):
    space = even_space(edges)
    cycles = minimal(space)
    original = Counter(len(p) for p in packings(cycles))
    first = {}
    for i in range(len(edges)):
        signature = tuple(x>>i & 1 for x in cycles)
        if any(signature):
            first.setdefault(signature,1<<i)
    used = sum(first.values())
    simple = {x & used for x in space}
    assert len(simple) == len(space)
    simple_c = minimal(simple)
    assert set(simple_c)=={c & used for c in cycles}
    singles = sum(c for c in simple_c if c.bit_count()==1)
    base = sorted({x & ~singles for x in simple})
    C = minimal(base)
    pk = list(packings(C))
    best = max(map(len,pk))
    assert rank(base)-best == rank(space)-max(original)
    if len(base) <= 32:
        found = recover(base,C,best)
        assert found in {tuple(sorted(p)) for p in pk if len(p)==best}
    for P in pk:
        if len(P)==best:
            check_anchor(base,C,P,singles.bit_count(),original)
    stats["graphs"] += 1


def main():
    edges = list(combinations(range(4),2))
    for mult in product(range(3),repeat=6):
        verify([e for e,m in zip(edges,mult) for _ in range(m)])
    for m in range(1,9):
        verify([(0,1)]*m)
    for m in range(2,6):
        verify([(i,i+1) for i in range(m) for _ in range(2)] + [(0,m)]*2)
    verify([(0,0),(1,1),(0,1),(1,2),(2,3),(3,1),(5,6),(5,6)])
    verify([(0,1)]*4+[(1,2)]*4+[(2,2)])
    verify([(0,1)]*2+[(1,2)]*2+[(0,2)]*2+[(2,3)]*2+[(3,4)]*2+[(2,4)]*2)
    for key in sorted(stats):
        print(key,stats[key])
    assert all(stats.values())
    print("PASS   original coefficients, retained transform, and threshold recovery")


if __name__ == "__main__":
    assert __debug__
    main()

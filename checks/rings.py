"""Check the signed calculation with one shared code and parity array.

Enumerate locally admissible edge codes, including disconnected covers, in
small cases. This program has no fast engine. It validates the resulting
integer sums modulo powers of two and compares them with the original graph.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import factorial, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from anchors import even_space, minimal, packings

stats = Counter()


def sign(word):
    inv = sum(x > y for x,y in combinations(word,2))
    return 1-2*(inv % 2)


def block_sign(arrows, blocks, g):
    # arrows[v] = (image, common token at source and target)
    incoming = {t:(s,i) for s,(t,i) in arrows.items()}
    assert set(incoming)==set(arrows)
    parity = [[0]*g for _ in range(g)]
    result = 1
    for r in range(g):
        here = sorted(v for v in arrows if blocks[v] == r)
        result *= sign([(blocks[arrows[v][0]],arrows[v][1]) for v in here])
        result *= sign([(blocks[incoming[v][0]],incoming[v][1]) for v in here])
        for v in here:
            parity[r][blocks[arrows[v][0]]] ^= 1
    # Cell arrays are the uniquely allowed parity assignment.
    for r,u in combinations(range(g),2):
        for v,s in combinations(range(g),2):
            result *= 1-2*parity[r][s]*parity[u][v]
    assert result == sign([arrows[v][0] for v in sorted(arrows)])
    stats["permutation signs"] += 1
    return result


def local_states(edges, a, pairs):
    # Occupied edges have one of two directions and one of two marks,
    # with matching tested at each vertex. No connectivity test here.
    n = 1+max(max(e) for e in edges)
    incoming = [dict() for _ in range(a)]
    outgoing = [dict() for _ in range(a)]
    code = [None]*len(edges)
    mate = {j:i for i,j in pairs}
    def assign(e):
        if e == len(edges):
            if all(out and out.keys()==inc.keys() and not out[min(out)][2]
                   for out,inc in zip(outgoing,incoming)):
                yield tuple(code)
            return
        yield from assign(e+1)
        v,w = edges[e]
        for c in range(a):
            if e in mate and (previous := code[mate[e]]) and previous[0]==c:
                continue
            inc,out = incoming[c],outgoing[c]
            for s,t in ((v,w),(w,v)):
                if s in out or t in inc:
                    continue
                for b in (0,1):
                    if s in inc and inc[s][2] != b or t in out and out[t][2] != b:
                        continue
                    code[e] = (c,s,t,b)
                    out[s] = (t,e,b)
                    inc[t] = (s,e,b)
                    yield from assign(e+1)
                    del out[s],inc[t]
                    code[e] = None
    assert all(0<=v<n for edge in edges for v in edge)
    yield from assign(0)


def evaluate(edges, a, pairs, N):
    n = max(max(e) for e in edges)+1
    M = n+len(edges)
    g = next(k for k in range(1,M+1) if k**4 >= M)
    high = {v for v in range(n) if g*sum(v in e for e in edges) > M}
    flagged = {j for j,e in enumerate(edges) if set(e) & high}
    precision = ((1+4*a)**len(edges)*(N+2)**N).bit_length()+2
    Z = 1<<precision
    sums = [0]*(N+1)
    for code in local_states(edges,a,pairs):
        stats["valid states"] += 1
        if high:
            stats["states with high-degree pins"] += 1
        kept = [e for i,e in enumerate(edges) if i not in flagged or code[i]]
        load = [0]*g
        blocks = {}
        for v in range(n-1,-1,-1):
            b = min(range(g),key=load.__getitem__)
            blocks[v] = b
            load[b] += 1+sum(v in e for e in kept)
        signed = 1
        for c in range(a):
            arrows = {v:(v,len(edges)+v) for v in range(n)}
            for i,state in enumerate(code):
                if state and state[0]==c and state[3]:
                    _,s,t,_ = state
                    arrows[s] = t,i
                    signed *= -1
            signed *= block_sign(arrows,blocks,g)
        stats["negative states"] += int(signed==-1)
        free = 0
        for (i,j),m in pairs.items():
            if code[i] or code[j]:
                signed *= 1<<(m-1)
                if code[i] and code[j]:
                    stats["shared pairs in two colours"] += 1
            else:
                free += m
                if i in flagged and j in flagged:
                    stats["both pinned absent"] += 1
        for z in range(N+1):
            sums[z] = (sums[z]+signed*(1+z)**free) % Z
    den = (1<<a)*factorial(a)
    nums = [(s+Z//2)%Z-Z//2 for s in sums]
    assert all(v>=0 and v%den==0 for v in nums)
    return [v//den for v in nums]


def coefficients(ys):
    # Lagrange interpolation in the monomial basis.
    out = [Fraction(0)]*len(ys)
    for z,y in enumerate(ys):
        poly = [Fraction(y,prod(z-x for x in range(len(ys)) if x!=z))]
        for x in range(len(ys)):
            if x!=z:
                poly = [u-x*v for u,v in zip([0]+poly,poly+[0])]
        out = [u+v for u,v in zip(out,poly)]
    assert all(y.denominator==1 for y in out)
    return list(map(int,out))


def check(H,pairs,loops,limit):
    fresh = 1+max(max(e) for e in H)
    original = [e for j,e in enumerate(H) if all(j not in p for p in pairs)]
    for (i,j),m in pairs.items():
        assert H[i]==H[j] and i<j
        v,w = H[i]
        for k in range(m):
            target = w if k==m-1 else fresh
            fresh += 1
            original.extend([(v,target)]*2)
            v = target
    original.extend([(0,0)]*loops)
    N = len(original)
    assert N<=18
    true = Counter(len(P) for P in packings(minimal(even_space(original))))
    values = [0]*(N+1)
    for a in range(limit+1):
        result = evaluate(H,a,pairs,N)
        for z,val in enumerate(result):
            values[z] += val*z**a*(1+z)**loops
    obtained = coefficients(values)
    assert obtained[:limit+1]==[true[j] for j in range(limit+1)]
    stats["compared coefficients"] += limit+1
    stats["test graphs"] += 1


def main():
    for b in (1,2,3,5):
        check([(0,1)]*4,{(0,1):b},1,3)
    check([(0,1),(0,1),(1,2),(2,0)],{(0,1):4},2,2)
    check([(0,1)]*3+[(1,2)]*3,{(0,1):2,(3,4):3},1,3)
    check([(0,1)]*4+[(2,3)]*3,{(0,1):2,(4,5):2},0,3)
    check([(0,1),(1,2),(2,0),(3,4),(4,5),(5,3)],{},0,2)
    check([(0,1),(1,2),(2,0),(0,3),(3,4),(4,0)],{},2,2)
    check([(0,1),(0,1),(0,1),(2,3),(2,3),(3,4),(4,2)],{(0,1):3,(3,4):2},0,3)
    assert all(stats.values()) and stats["negative states"]>0
    for k in sorted(stats):
        print(k,stats[k])
    print("PASS   block signs, centred modular lifts, orientations, weights, interpolation")


if __name__ == "__main__":
    assert __debug__
    main()

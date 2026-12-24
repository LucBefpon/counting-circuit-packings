"""Regression tests for §3.1, §3.4, and a context claim about Tutte data."""
from collections import Counter
from itertools import product,combinations
from random import Random
from math import prod
from field_checks import Field, basis

def subsets(A):return (s for i in range(len(A)+1) for s in combinations(A,i))
def weight(u):
    # A signed coefficient, longer than the core degree and exceeding a machine word.
    return [(0,1+sum(u)),(len(u)+3,-(2**110+1)*(2+sum((i+1)*v for i,v in enumerate(u))))]
def check(F,h,j,extras,records):
    cols=basis(h)+extras
    zero=(0,)*h
    vectors=list(product(F.E,repeat=h))
    def below(x,y):return all(a==0 or a==b for a,b in zip(x,y))
    support={v:{i for i,c in enumerate(cols) if F.eval(v,c)} for v in vectors}
    w=lambda v:sum(bool(x) for x in v)
    want=Counter(); got=Counter()
    for C in subsets(records):
        if sorted(k for v,k in C if k)!=list(range(1,j+1)):continue
        if any(support[v]&support[u] for (v,k),(u,l) in combinations(C,2)):continue
        u=zero
        for v,k in C:u=F.plus(u,v)
        for shift,b in weight(u):want[len(C)+shift]+=b
    # Calculate the coefficient extraction by a capped product, independently.
    for A in subsets(range(1,j+1)):
        for z in vectors:
            pol=Counter({(0,0,0,0):1})
            for v,k in records:
                if (k and k not in A) or not below(v,z):continue
                for (t,y,xi,x),b in list(pol.items()):
                    nxt=(t+1,y+bool(k),xi+w(v),x+len(support[v]))
                    if all(a<=u for a,u in zip(nxt,(h,j,h,len(cols)))):pol[nxt]+=b
            for u in vectors:
                if below(z,u):
                    eps=(-1)**(j-len(A)+w(u)-w(z))
                    for t in range(h+1):
                        c=pol[t,j,w(u),len(support[u])]
                        for shift,b in weight(u):got[t+shift]+=eps*b*c
    assert all(want[k]==got[k] for k in set(want)|set(got))

rng=Random(7452)
trials=0
for q in (2,3,4):
    F=Field(q)
    for h in range(3):
        vecs=list(product(F.E,repeat=h))
        for j in range(h+2):
            for trial in range(4):
                rec=[(rng.choice(vecs[1:]),rng.randrange(j+1)) for i in range(7)] if h else []
                check(F,h,j,[rng.choice(vecs) for k in range(4)],rec+rec[:1])
                trials+=1
print('§3.1 direct vs capped masks, signed high-degree final weight:',trials)

# Binary pool with shared row requirements realized in multiple groups.
pool=(3,1,2,4,6,5,7)
start=({4},{1,2})
caps=(2,1)
groups=[
    [({3,1},{4}),({2,4},{5}),({7},{1})],
    [({3,1},{4}),({4},{1,2}),({2},{6})],
    [({7},{7}),({2,6},{2}),({4},{4})],
    [({1,3},{4}),({1},{5})]]
def span(L):
    S={0}
    for x in L:S.update({x^y for y in S})
    return S
def greedy(row,present):
    L=[]
    for x in pool:
        if x in present and x not in span(start[row].union(L)):L.append(x)
    return tuple(L)
want=Counter()
for choices in product(*groups):
    want[tuple(greedy(r,set().union(*(x[r] for x in choices))) for r in (0,1))]+=1
lists=[[L for L in subsets(pool) if len(L)<=caps[r] and greedy(r,set(L))==L] for r in (0,1)]
got=Counter()
for cand in product(*lists):
    bans=set()
    for r,L in enumerate(cand):
        for i,x in enumerate(pool):
            if x not in L and x not in span(start[r].union(set(L)&set(pool[:i]))):bans.add((r,x))
    requirements=[(r,x) for r,L in enumerate(cand) for x in L]
    for forbidden in subsets(requirements):
        no=bans.union(forbidden)
        got[cand]+=(-1)**len(forbidden)*prod(sum(all(x not in z[r] for r,x in no) for z in g) for g in groups)
assert got==want and sum(got.values())==54
print('§3.4 abstract prefix/occurrence test:',len(got),'list tuples,',sum(want.values()),'choices,',len(want),'realized list tuples')

# Concrete GF(3) representatives of the pair in Brylawski-Oxley Fig. 6.1.
F=Field(3)
a,b,c=basis(3)
M1=[a,b,c,F.plus(a,F.times(2,b)),F.plus(a,F.times(2,c)),F.plus(b,F.times(2,c)),a]
M2=[a,b,F.plus(a,b),F.plus(F.times(2,a),b),c,F.plus(a,c),c]
def hist(M):
    data=Counter(); counts=Counter()
    for s in subsets(range(7)):
        dim=F.rank([M[i] for i in s]); data[len(s),dim]+=1
        if dim<len(s) and all(F.rank([M[i] for i in s if i!=j])==len(s)-1 for j in s):
            counts[len(s)]+=1
    return data,counts
h1,c1=hist(M1);h2,c2=hist(M2)
assert h1==h2 and sum(c1.values())==12 and sum(c2.values())==13
print('§1 rank/size histograms equal, circuit counts by size:',sorted(c1.items()),sorted(c2.items()))

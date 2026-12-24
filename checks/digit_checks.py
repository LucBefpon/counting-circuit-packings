"""Compare the three signed-digit encodings on the sixteen two-row tables."""
from collections import Counter
from itertools import product, combinations
from math import factorial, comb

def signed(terms,t,h):
    base=1<<t
    assert sum(abs(x) for x in terms.values())<base//2
    n=sum(a<<(t*e) for e,a in terms.items())
    assert n>=0
    d=(n+(base**h)//2)//(base**h)
    a=(d+base//2)%base-base//2
    assert a==terms[h]
    return a

def parts(n):
    def step(L):
        if len(L)==n:yield L
        else:
            for a in range(max(L)+2):yield from step(L+(a,))
    yield from step((0,))

def mu(P):return (-1)**max(P)*factorial(max(P))
def eq(P,x):return len({P[i] for i in x})==1

def one_bond(forbidden):
    # Literal IDs 0,1 and 2,3. False = 4 and true = 5.
    terms=Counter()
    for P in parts(6):
        hit=sum(P[v]==P[a] for v in range(4) for a in (4,5))
        bad=sum(eq(P,x) for x in [(0,1),(2,3),(4,5)]+[(i,2+j,4) for i,j in forbidden])
        terms[hit+5*bad]+=mu(P)
    return -signed(terms,4*7**2,4)

def two_bonds(forbidden):
    terms=Counter()
    for P,Q in product(parts(4),repeat=2):
        hit=sum(R[v]==R[a] for R in (P,Q) for v in (0,1) for a in (2,3))
        bad=sum(R[2]==R[3] for R in (P,Q))
        pairs=[(r,r,i,1-i) for r in (0,1) for i in (0,1)]+[(0,1,i,j) for i,j in forbidden]
        bad+=sum(P[x]==P[i+2] and Q[y]==Q[j+2] for x,y,i,j in pairs)
        terms[hit+5*bad]+=mu(P)*mu(Q)
    return signed(terms,4*9**2,4)

def subspaces(n):
    # All binary subspaces as sets, BFS by adjoining an outside vector.
    seen={frozenset([0])}; todo=list(seen)
    while todo:
        V=todo.pop()
        yield V
        for w in set(range(1<<n))-V:
            U=V.union(x^w for x in V)
            if U not in seen:seen.add(U);todo.append(U)
spaces=list(subspaces(6))
assert len(spaces)==2825

def field(forbidden):
    word=lambda side,r,i:(1<<(2*side+r))^(i<<(4+side))
    legal=[word(s,r,i) for s,r,i in product((0,1),repeat=3)]
    excluded=[16,32,48]+[word(0,r,i)^word(1,r,1-i) for r,i in product((0,1),repeat=2)]
    excluded.extend(word(0,0,i)^word(1,1,j) for i,j in forbidden)
    terms=Counter()
    for V in spaces:
        codim=6-(len(V).bit_length()-1)
        hit=sum(x in V for x in legal)
        bad=sum(x in V for x in excluded)
        terms[hit+5*bad]+=(-1)**codim*(1<<comb(codim,2))
    v=signed(terms,4*7**2,4)
    assert v%2==0
    return v//2

hist=Counter()
pairs=list(product((0,1),repeat=2))
for rel in product((0,1),repeat=4):
    missing=[p for p,on in zip(pairs,rel) if not on]
    actual=sum(rel)
    assert field(missing)==one_bond(missing)==two_bonds(missing)==actual
    hist[actual]+=1
print("16 two-row relations, 2825 subspaces, 203 partitions and 225 partition pairs per relation")
print("Decoded histograms agree with the direct counts",sorted(hist.items()))
Z=1<<36
assert ((Z-1)**2)//Z**2==0 and signed(Counter({2:1,1:-2,0:1}),36,2)==1
print("Signed floor counterexample reproduced")

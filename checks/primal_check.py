"""Check deletion by computing subset ranks in a permuted primal representation."""
import itertools as it
from math import comb
from random import Random
assert __debug__
class Ops:
    def __init__(self,q):
        assert q in [2,3,4,5]
        self.a=[[x^y if q==4 else (x+y)%q for y in range(q)] for x in range(q)]
        def mult(x,y):
            if q!=4:return x*y%q
            z=(x if y&1 else 0)^(x<<1 if y&2 else 0)
            return z^7 if z>=4 else z  # reduce by X^2+X+1
        self.m=[[mult(x,y) for y in range(q)] for x in range(q)]
        self.n=[r.index(0) for r in self.a]
        self.i=[0]+[r.index(1) for r in self.m[1:]]
    def unit(self,j,r):return tuple(int(i==j) for i in range(r))
    def add(self,x,y):return tuple(self.a[r][s] for r,s in zip(x,y,strict=True))
    def mul(self,t,x):return tuple(self.m[t][r] for r in x)
    def rank(self,vs):
        piv={}
        for v in vs:
            while v:
                c=len(v)-1
                if not v[c]:
                    v=v[:-1];continue
                if c not in piv:
                    piv[c]=self.mul(self.i[v[c]],v)
                    break
                v=self.add(v,self.mul(self.n[v[c]],piv[c]))
        return len(piv)

def brute(F,C):
    # Delete each element to identify coloops by rank. Then test subsets.
    labels=set(C)
    r=lambda X:F.rank(C[x] for x in X)
    top=r(labels)
    used=sorted(x for x in labels if r(labels-{x})==top)
    assert len(used)<=14
    cs=[]
    for k in range(1,len(used)+1):
        for S in it.combinations(used,k):
            X=frozenset(S)
            if not any(x<=X for x in cs) and r(X)<k:cs.append(X)
    assert len(cs)<12
    counts=[0]*(len(cs)+1)
    for k in range(len(cs)+1):
        for T in it.combinations(cs,k):
            if len(set().union(*T))==sum(map(len,T)):counts[k]+=1
    return len(labels)-top,cs,counts

def build(q,d,words,short=False):
    F=Ops(q); zero=(0,)*d; E=[F.unit(j,d) for j in range(d)]
    Y=E[:]; pairs=[]; triples=[]
    if short:
        assert d==3 and not words
        # Tree path 0->1->2->3, chords 2->0, 3->1, 3->0.
        flows=E+[(1,0,1),(1,1,1),(0,1,1)]
        p=3
        for v in flows:
            for copy in range(p):pairs.append([zero,v])
    else:
        for j in range(1,d):
            for c in range(2,q):Y.append(F.add(E[j],F.mul(F.n[c],E[0])))
        p=(len(words)+d)*(q-1).bit_length()+2
        for y in Y:
            for copy in range(p):pairs.append([zero,y])
        for w in words:
            assert len(w)==d-1
            neg=0
            for v in w:neg=F.a[neg][F.n[v]]
            triples.append([zero,E[0],(neg,)+w])
    groups=pairs+triples
    g=len(groups); R=d+g
    # Standard basis labels in [0,R). Other labels form a primal basis.
    N=[F.unit(j,R) for j in range(R)]+[y+(0,)*g for y in Y[d:]]
    G=[]
    for j,vs in enumerate(groups):
        ids=[d+j]
        for v in vs[1:]:
            ids.append(len(N))
            N.append(v+F.unit(j,g))
        G.append(ids)
    cols=len(N)
    assert R<cols<=330
    normals={F.mul(F.i[next(y for y in x if y)],x) for x in N}
    assert (len(normals)==cols)==all(any(w) for w in words)
    # Primal [-A^t I], invertible row mixing and permutation of labels.
    A=N[R:]
    P=[tuple(F.n[y[j]] for y in A) for j in range(R)]+[F.unit(j,cols-R) for j in range(cols-R)]
    P=[tuple(F.a[t][F.m[q-1][v[j-1]]] if j else t for j,t in enumerate(v)) for v in P]
    order=list(range(cols))
    Random(1009*q+g).shuffle(order)
    lab={orig:i for i,orig in enumerate(order)}
    primal={lab[j]:P[j] for j in order}
    assert F.rank(primal.values())==F.rank(P[R:])==cols-R
    for j in range(R):
        z=primal[lab[j]]
        for x in range(R,cols):
            if N[x][j]:z=F.add(z,F.mul(N[x][j],primal[lab[x]]))
        assert not any(z)
    selected=[j*p+1 for j in range(d)]
    thirds=[j*p+2 for j in range(d)]
    firsts=[j*p for j in range(d)]
    def run(alt=False):
        news=[(G[len(pairs)][2],len(pairs))] if alt else [(G[j][1],j) for j in firsts[::-1]]
        left=set(range(R)); retired=set()
        loss=d
        for x,i in news:
            S={j for j in left if N[x][j]}
            assert len(S)>=2 and len(S)%2==0
            assert {j-d for j in S if j>=d}=={i}
            loss-=len(S)-1
            retired.add(i);left-=S
        assert loss==0 and min(left)>=d and max(sum(bool(v[j]) for j in left) for v in N)<=1
        b=R-len(left); omit=set(range(g))-retired-set(selected)
        assert b<=7*d//3 and (q!=2 or b<=2*d) and len(selected)<=d
        allowed=sorted(set(range(R))-left)
        offset=lambda x:tuple(N[x][j] for j in allowed)
        reps=[offset(G[j][1]) for j in selected]
        assert all(F.rank(reps[:i])==i for i in range(1,d+1))
        assert {offset(G[j][1]) for j in thirds}==set(reps)
        off=[offset(x) for i in omit for x in G[i]]
        assert F.rank(off)==F.rank(off+reps)==d
        deleted={lab[x] for i in omit for x in G[i]}
        # Literal deletion on shuffled primal columns, retaining original rows.
        retained={x:col for x,col in primal.items() if x not in deleted}
        corank,cs,counts=brute(F,retained)
        expected={frozenset(lab[x] for x in G[i]) for i in retired|set(selected)}
        assert set(cs)==expected and corank==b
        assert counts==[comb(b,i) for i in range(b+1)]
        if alt:assert q==3 and d==3 and b==4 and sorted(map(len,cs))==[2,2,2,3]
        else:assert b==2*d and all(len(c)==2 for c in cs)
        kind='chords' if short else 'zero-control' if any(not any(w) for w in words) else 'markers'
        print(f'{kind} q={q} d={d} g={g} n={cols} {"alternate" if alt else "prescribed"} b={b} |L|=|T|=s={d} corank={corank} surviving_sizes={sorted(map(len,cs))} F={counts}')
    run()
    if q==3 and words==[(1,1)]:run(True)
for q in (2,3,4,5):
    build(q,1,[])
    build(q,2,[(q-1,),(q-1,)])
    build(q,2,[(0,)])
    build(q,3,[(1,1)])
    build(q,3,[],short=True)
print("PASS 20 prescribed deletions (4 zero controls), 1 different legal run")

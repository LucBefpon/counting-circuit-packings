"""Finite regression checks. No imports from the evidence. All arithmetic exact."""
from itertools import product
from math import comb
from collections import Counter

class Field:
    # GF(4) encoded by 0,1,x,x+1, x^2=x+1.  Other orders used are prime.
    def __init__(self,q):
        assert q in (2,3,4,5)
        self.q=q
        self.E=range(q)
        self.add=lambda x,y:x^y if q==4 else (x+y)%q
        self.mul=lambda x,y:((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))[x][y] if q==4 else x*y%q
        self.neg=[next(y for y in self.E if not self.add(x,y)) for x in self.E]
        self.inv=[0]+[next(y for y in self.E if self.mul(x,y)==1) for x in range(1,q)]
    def plus(self,x,y):return tuple(map(self.add,x,y))
    def times(self,c,x):return tuple(self.mul(c,a) for a in x)
    def rank(self,rows):
        piv={}
        for x in rows:
            for col in range(len(x)):
                a=x[col]
                if a:
                    if col in piv:
                        x=self.plus(x,self.times(self.neg[a],piv[col]))
                    else:
                        piv[col]=self.times(self.inv[a],x)
                        break
        return len(piv)
    def eval(self,x,y):
        z=0
        for a,b in zip(x,y):
            z=self.add(z,self.mul(a,b))
        return z

def basis(d):
    return [tuple(int(i==j) for i in range(d)) for j in range(d)]

def all_circuits(F,cols):
    # Enumerate all dual row combinations up to scaling, then minimize their supports
    # by literal inclusion, without using the pivot criterion or the deletion proof.
    R=len(cols[0])
    assert F.q**R<=4500000
    # Split each linear form into two partial evaluations.
    def partial(lo,hi):
        return {v:tuple(F.eval(v,x[lo:hi]) for x in cols)
                for v in product(F.E,repeat=hi-lo)}
    left=partial(0,R//2)
    right=partial(R//2,R)
    minimal=[]
    for w,A in left.items():
        first=next((z for z in w if z),0)
        if first>1:continue
        for v,B in right.items():
            if not first and next((z for z in v if z),0)!=1:continue
            mask=sum(1<<i for i,(a,b) in enumerate(zip(A,B)) if a!=F.neg[b])
            if not any(m&mask==m for m in minimal):
                minimal=[m for m in minimal if (m&mask)!=mask]+[mask]
    return minimal

def pack(circs):
    # Enumerate disjoint families in increasing order.
    c=sorted(circs,key=lambda m:(m.bit_count(),m))
    counts=Counter()
    def rec(i,used,k):
        counts[k]+=1
        for j in range(i,len(c)):
            if not used&c[j]:rec(j+1,used|c[j],k+1)
    rec(0,0,0)
    return [counts[k] for k in range(len(counts))]

def test_dual(F,Y,groups,brute,expected=None,digit=None):
    d=len(Y[0]); g=len(groups); R=d+g
    assert Y[:d]==basis(d)
    cols=[v+(0,)*g for v in Y]; ids=[]
    private=basis(g)
    for i,group in enumerate(groups):
        ids.append(list(range(len(cols),len(cols)+len(group))))
        cols.extend(v+private[i] for v in group)
    assert F.rank(cols)==R
    assert len({F.times(F.inv[next(a for a in c if a)],c) for c in cols})==len(cols)
    # Three distinguished copies of each core direction, in unit-major order.
    first=list(range(0,3*d,3)); second=list(range(1,3*d,3)); third=list(range(2,3*d,3))
    inc=[{j for j,a in enumerate(c) if a} for c in cols]
    surv=set(range(R)); traces={d+i for i in range(g)}
    for h,i in enumerate(reversed(first)):
        hit=inc[ids[i][1]]
        assert hit=={d+i,i//3} and len(hit&traces)==1
        surv-=hit; traces-=hit
        inc=[S-hit for S in inc]
        assert len(surv)-len(traces)==d-h-1
    b=R-len(surv)
    assert max(map(len,inc))<=1 and b==2*d<=7*d//3
    # Read the surviving offsets as vectors on the cover, including retired privates.
    offset=lambda i:[tuple(cols[x][j] for j in sorted(set(range(R))-surv)) for x in ids[i]]
    L=[]; reps=[]
    for i in reversed(second):
        rep=offset(i)[1]
        assert F.rank(reps+[rep])==len(reps)+1
        L.append(i);reps.append(rep)
    O=sorted(set(range(g))-set(first)-set(L))
    A=[x for i in O for x in offset(i)]
    assert F.rank(reps+A)==F.rank(A)==len(L)==d
    assert {offset(i)[1] for i in third}==set(reps)
    omitted=[x for i in O for x in ids[i]]
    X=[cols[x] for x in omitted]
    assert F.rank(X)==len(O)+d
    assert F.rank(X+cols[:len(Y)])==len(O)+d
    assert all(F.rank(X+[cols[x] for x in ids[i]])==len(O)+d+1 for i in first+second)
    assert F.rank(X+[cols[ids[i][0]] for i in first+second])==R
    msg=f"q={F.q} d={d} g={g} n={len(cols)} b={b} s=|T|=|L|={d} rank_after={R-len(O)-d}"
    if brute:
        circuits=all_circuits(F,cols)
        masks={sum(1<<x for x in row) for row in ids}
        assert masks.issubset(circuits)
        assert all(sum(bool(y&c) for y in masks)>=3 for c in circuits if c not in masks)
        fn=pack(circuits)
        assert len(fn)==g+1 and fn[-1]==1
        om=sum(1<<x for x in omitted)
        actual=pack([m for m in circuits if not m&om])
        assert actual==[comb(2*d,j) for j in range(2*d+1)]
        if expected!=None:assert fn[1]==expected,(fn[1],expected)
        if digit is not None:
            exponent,target=digit
            assert (fn[1]-g)//(1<<exponent)==target
        msg+=f" direct f1={fn[1]} top={fn[-1]} residual={actual}"
    print(msg)

def encoding(q,words,brute):
    F=Field(q)
    d=1+(len(words[0]) if words else 0)
    Y=basis(d)
    for i in range(1,d):
        for a in range(2,q):
            Y.append(F.plus(Y[i],F.times(F.neg[a],Y[0])))
    assert [c for c in product(F.E,repeat=d) if c[0]==1 and all(F.eval(c,y) for y in Y)]==[(1,)*d]
    p=(d+len(words))*(q-1).bit_length()+2
    z=(0,)*d
    groups=[(z,v) for v in Y for _ in range(3)]+[(z,v) for v in Y for _ in range(p-3)]
    for w in words:
        groups.append((z,Y[0],(F.neg[F.eval(w,(1,)*len(w))],)+w))
    print("§6.1",end=" ")
    actual=sum(F.rank(w for w,on in zip(words,mask) if on)==d-1
               for mask in product((0,1),repeat=len(words)))
    test_dual(F,Y,groups,brute,digit=(p*len(Y),actual))

def short(q):
    # Three parallel edges, chord-normalized circulation columns (1,0),(0,1),(-1,-1).
    F=Field(q)
    U=basis(2)
    groups=[((0,0),v) for v in U+[(F.neg[1],)*2] for _ in range(3)]
    print("App.A",end=" ")
    test_dual(F,U,groups,q<=4,9+3*8**2)

if __name__=="__main__":
    for q in (2,3,4,5):
        encoding(q,[],True)
        encoding(q,[(1,)],q==2)
        encoding(q,[(1,0),(1,1),(1,0)],False)
        short(q)
    for q in (2,3,4):
        F=Field(q)
        cols=[(1,)]*3
        assert pack(all_circuits(F,cols))==[1,1]
        assert F.rank(cols[:1])+F.rank(cols[1:])-F.rank(cols)+1==2
    print("Width-two, zero-deficit single-circuit example checked.")

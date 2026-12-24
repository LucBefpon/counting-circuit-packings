"""Two independent small-case counts for Appendix B. Run with python3 -B, without -O."""
from collections import Counter, defaultdict
from itertools import combinations, product, permutations
from math import factorial, comb
from fractions import Fraction

def adjacent(E, m):
    A=defaultdict(list)
    for i,(x,y) in enumerate(E):
        if (m>>i)&1:
            A[x].append(y)
            A[y].append(x)
    return A

def connected(A):
    todo=[next(iter(A))]
    seen=set()
    while todo:
        x=todo.pop()
        if x not in seen:
            seen.add(x)
            todo.extend(A[x])
    return len(seen)==len(A)

def direct(E):
    # Independent enumeration by the definition of an undirected labelled cycle.
    assert len(E)<=18
    cycles=[]
    for m in range(1,1<<len(E)):
        A=adjacent(E,m)
        if all(len(v)==2 for v in A.values()) and connected(A):
            cycles.append(m)
    c=Counter()
    def visit(i,used,k):
        c[k]+=1
        for j in range(i,len(cycles)):
            if not cycles[j]&used:visit(j+1,used|cycles[j],k+1)
    visit(0,0,0)
    return c

def sign(seq):
    return (-1)**sum(x>y for x,y in combinations(seq,2))

def factored(arrows,blocks):
    # arrows[v] = target, token. Include the fixed points explicitly.
    parity=Counter((blocks[u],blocks[v]) for u,(v,t) in enumerate(arrows))
    ans=1
    for g in sorted(set(blocks)):
        outgoing=[(blocks[v],t) for u,(v,t) in enumerate(arrows) if blocks[u]==g]
        incoming=[(blocks[u],t) for v,u,t in sorted((v,u,t) for u,(v,t) in enumerate(arrows) if blocks[v]==g)]
        ans*=sign(outgoing)*sign(incoming)
    odd=[(r,s) for (r,s),multiplicity in parity.items() if multiplicity%2]
    ans*=(-1)**sum(r<u and s>v for r,s in odd for u,v in odd)
    assert ans==sign([v for v,t in arrows])
    return ans

def signed(H,pairs,loops,original,a):
    # Loopless H, possible parallel labels. Choose every complete edge state once.
    n=max((max(e) for e in H),default=-1)+1
    M=len(H)+n; N=len(original)
    g=1
    while g**4<M:g+=1
    high={x for x in range(n) if sum(x in e for e in H)*g>M}
    assert (1+4*a)**len(H)<600000
    buckets=defaultdict(Counter)
    negative=coincident=miss_pinned=both_hit=0
    for state in product(range(1+4*a),repeat=len(H)):
        # Nonzero codes pack (colour, orientation, mark).
        roots=[]; eps=1
        for k in range(a):
            out={}; inc={}
            for i,c in enumerate(state):
                if c and (c-1)//4==k:
                    x,y=H[i] if (c-1)%4<2 else H[i][::-1]
                    if x in out or y in inc:break
                    inc[y]=(c-1)%2
                    out[x]=(y,i,(c-1)%2)
            else:
                if not out or inc.keys()!=out.keys() or any(inc[x]!=out[x][2] for x in out):break
                root=min(out)
                if inc[root] or any((state[i]-1)//4==(state[j]-1)//4==k for i,j in pairs):break
                roots.append(root)
                arrows=[out[x][:2] if inc.get(x) else (x,len(H)+x) for x in range(n)]
                eps*=(-1)**sum(inc.values())*factored(arrows,[(x*3+1)%g for x in range(n)])
                continue
            break
        else:
            pins=tuple((i,c) for i,c in enumerate(state) if high.intersection(H[i]))
            assert len(set(roots))<=a
            coincident+=len(set(roots))<a
            beta=gamma=0
            for (i,j),m in pairs.items():
                if state[i] or state[j]:
                    beta+=m-1
                    both_hit+=int(bool(state[i] and state[j]))
                else:
                    gamma+=m
                    miss_pinned+=int(bool(high.intersection(H[i])))
            negative+=eps<0
            buckets[tuple(roots),pins][gamma]+=eps*(1<<beta)
    modulus=1<<(2+((1+4*a)**len(H)*(N+2)**N).bit_length())
    div=(1<<a)*factorial(a)
    values=[]
    bad_branches=set()
    for z in range(N+1):
        acc=0
        for key,pol in buckets.items():
            subtotal=sum(c*(1+z)**i for i,c in pol.items())
            if subtotal%div:bad_branches.add(key)
            acc=(acc+subtotal%modulus)%modulus
        lifted=acc if 2*acc<modulus else acc-modulus
        assert abs(lifted)<modulus//2 and lifted%div==0
        values.append(lifted//div)
    # Exact Newton interpolation from values on 0,...,N.
    coeff=[Fraction(0)]*(N+1)
    term=[Fraction(1)]
    for i in range(N+1):
        for t,c in enumerate(term):coeff[t]+=c*values[0]
        term=[(a0-i*b0)/(i+1) for a0,b0 in zip([Fraction(0)]+term,term+[Fraction(0)])]
        values=[y-x for x,y in zip(values,values[1:])]
    assert all(c.denominator==1 for c in coeff)
    return list(map(int,coeff)),(len(buckets),len(bad_branches),negative,coincident,miss_pinned,both_hit)

def compare(name,H,pairs,loops,G):
    truth=direct(G)
    out=Counter()
    for a in range(3):
        p,stats=signed(H,pairs,loops,G,a)
        for i,c in enumerate(p):
            for l in range(loops+1):out[a+i+l]+=c*comb(loops,l)
        print(name,'a',a,'stats',stats,'quotient',p[:1+max([0]+[i for i,x in enumerate(p) if x])])
    assert [truth[j] for j in range(3)]==[out[j] for j in range(3)]
    print(name,'f0..2 =',*[truth[j] for j in range(3)])

if __name__=='__main__':
    print('stats = (root/pin buckets, indivisible buckets at some integer node, negative states, coincident roots, missed pinned pairs, pairs hit twice)')
    compare("empty",[],{},0,[])
    compare("loops",[],{},4,[(0,0)]*4)
    for e in (1,2,4):
        # p doubled links on a path, e extra closing edges, one loop.
        p=4
        G=[(x,x+1) for x in range(p) for _ in (0,1)]+[(p,0)]*e+[(0,0)]
        compare(f"path+{e}",[(0,1)]*(e+2),{(0,1):p},1,G)
    H=[(0,1)]*3+[(2,3)]*3
    compare("two components",H,{(0,1):1,(3,4):1},0,H)
    H=[(0,1)]*3+[(1,2)]*3
    compare("shared vertex",H,{(0,1):1,(3,4):1},0,H)
    H=list(combinations(range(4),2))
    compare("K4",H,{},0,H)
    t=0
    for n in range(1,6):
        for perm in permutations(range(n)):
            # Token order reversed, diagonal fixed-point labels have distinct names.
            arrows=[(v,2*n-u if u==v else n-1-u) for u,v in enumerate(perm)]
            for blocks in product(range(3),repeat=n):
                factored(arrows,blocks)
                t+=1
    print('permutation/block sign comparisons:',t)

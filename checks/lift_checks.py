"""Independent DFS checks of occurrence multiplicities, amplification and interpolation."""
from itertools import product, combinations
from functools import lru_cache
from collections import defaultdict,Counter
from fractions import Fraction

def gate(x,y):
    sols=[]
    for z,p,q,r in product((0,1),repeat=4):
        triples=[(1-x,p,r),(1-y,q,r),(1-z,x,q)]
        if all(sum(t)==1 for t in triples):
            factor=1
            for t in triples:
                factor*=sum(t)
                for a,b in combinations(t,2):factor*=2-a-b
            assert factor==8
            sols.append((z,p,q,r))
    assert len(sols)==1 and sols[0][0]==(x or y)
for x,y in product((0,1),repeat=2):gate(x,y)

def row_count(v,clauses):
    rows=[[] for _ in range(v)]
    for j,c in enumerate(clauses):
        for x in c:rows[abs(x)-1].append((j,x>0))
    edges=defaultdict(set)
    def arc(x,y):edges[x].add(y)
    label=v+len(clauses)
    for i,row in enumerate(rows):
        path=[label,label+1]; label+=2
        for j,positive in row:
            l,r=label,label+1
            path.extend([l,r,label+2]); label+=3
            entry,exit=(l,r) if positive else (r,l)
            arc(entry,v+j);arc(v+j,exit)
        path.append(label);label+=1
        for a,b in zip(path,path[1:]):arc(a,b);arc(b,a)
        for end in (path[0],path[-1]):arc(i,end);arc(end,(i+1)%v)
    w=sum(map(len,clauses))
    assert len(edges)==label==4*v+3*w+len(clauses)
    assert sum(map(len,edges.values()))==8*v+8*w
    # Count Hamiltonian cycles rooted at connector 0. Prune if a vertex
    # other than the current endpoint has no possible successor/predecessor.
    incoming=[0]*label
    for x in edges:
        for y in edges[x]:incoming[y]|=1<<x
    outgoing=[sum(1<<z for z in edges[i]) for i in range(label)]
    near=[x|y for x,y in zip(incoming,outgoing)]
    steps=0
    @lru_cache(maxsize=40000)
    def step(v,rem):
        nonlocal steps
        steps+=1
        assert steps<1500000
        if not rem:return int(0 in edges[v])
        choices=rem&outgoing[v]
        # Only neighbors of v lose v as a possible successor now, or can
        # lose v as a predecessor on the next step. Any delayed detection
        # would only reduce pruning, since we still visit each vertex once.
        candidates=rem&near[v]
        while candidates and choices:
            bit=candidates&-candidates; y=bit.bit_length()-1; candidates-=bit
            if outgoing[y]&(rem|1)==0:return 0
            # In a spanning cycle of length >=3 the predecessor and successor
            # must be distinct. A vertex with fewer than two neighbors remaining
            # in rem + {0} must immediately follow v.
            if (near[y] & (rem|1|(1<<v))).bit_count()<2:return 0
            if incoming[y]&rem==0 or (near[y] & (rem|1)).bit_count()<2:choices&=bit
        total=0
        while choices:
            bit=choices&-choices; choices-=bit
            total+=step(bit.bit_length()-1,rem^bit)
        return total
    answer=step(0,(1<<label)-2)
    step.cache_clear()
    return answer

def by_assignment(v,cs):
    c=0
    for b in product(range(2),repeat=v):
        w=1
        for clause in cs:w*=sum(b[abs(i)-1]==(i>0) for i in clause)
        c+=w
    return c
trials=0
for v in (1,2):
    alphabet=[s*i for s in (1,-1) for i in range(1,v+1)]
    cls=[t for w in (1,2,3) for t in product(alphabet,repeat=w)]
    for c in cls:
        if len({abs(i) for i in c})==v:
            assert row_count(v,[c])==by_assignment(v,[c])
            trials+=1
for x,y in ((1,1),(1,-1),(-1,-2),(1,2)):
    v=max(abs(x),abs(y)); z,p,q,r=range(v+1,v+5)
    cs=[(z,)]
    for triple in [(-x,p,r),(-y,q,r),(-z,x,q)]:
        cs.append(triple)
        cs.extend((-a,-b) for a,b in combinations(triple,2))
    source=sum((b[abs(x)-1]==(x>0)) or (b[abs(y)-1]==(y>0)) for b in product((0,1),repeat=v))
    assert row_count(v+4,cs)==by_assignment(v+4,cs)==8*source
    trials+=1
for x,y,u in [(1,2,3),(1,-1,1),(-1,2,2)]:
    v=max(abs(x),abs(y),abs(u))
    cs=[(v+5,)]
    for i,j,t in [(x,y,v),(v+1,u,v+4)]:
        z,p,q,r=range(t+1,t+5)
        for triple in [(-i,p,r),(-j,q,r),(-z,i,q)]:
            cs.append(triple)
            cs.extend((-a,-b) for a,b in combinations(triple,2))
    source=sum(any(b[abs(t)-1]==(t>0) for t in (x,y,u)) for b in product((0,1),repeat=v))
    counted=row_count(v+8,cs)
    assert counted==by_assignment(v+8,cs)==64*source
    print("two-gate case",x,y,u,":",counted,"directed cycles")
    trials+=1
print("gate truth table OK,",trials,"directed Hamiltonian DFS comparisons")

def cycles(E):
    # Simple vertex paths, minimum vertex first and a canonical order of the
    # two incident edge labels at the minimum, also for parallel pairs.
    A=defaultdict(list)
    for i,(x,y) in enumerate(E):
        assert x!=y
        A[x].append((y,i));A[y].append((x,i))
    counts=Counter()
    visits=0
    def walk(x,used,first):
        nonlocal visits
        visits+=1
        assert visits<15000000
        for y,i in A[x]:
            if y==root and i>first:counts[used.bit_count()]+=1
            elif y>root and not (used>>y)&1:walk(y,used|1<<y,first)
    for root in A:
        for x,i in A[root]:
            if x>root:walk(x,(1<<x)|(1<<root),i)
    return counts

def replace(E,new):
    result=[]; nxt=max(map(max,E))+1
    for x,y in E:
        edges,t=new()
        ids={0:x,t:y}
        for key in sorted({z for e in edges for z in e}-set(ids)):
            ids[key]=nxt;nxt+=1
        result.extend((ids[a],ids[b]) for a,b in edges)
    return result,nxt
def amp(r,bip):
    E=[]
    for i in range(r):
        t=r+1+2*i
        E.extend([(i,t),(t,i+1)])
        if bip:E.extend([(i,t+1),(t+1,i+1)])
        else:E.append((i,i+1))
    return E,r
assert cycles(list(combinations(range(7),2)))[7]==360>2**7
for E,L in [([(0,1)]*2,5), (list(combinations(range(3),2)),6), (list(combinations(range(4),2)),3)]:
    c=cycles(E)
    for bip in [False,True]:
        R,n=replace(E,lambda:amp(L,bip))
        assert len({tuple(sorted(e)) for e in R})==len(R)
        assert len(R)-n+1-L*len(E)==len(E)-max(map(max,E))
        f=sum(cycles(R).values())
        assert f==L*len(E)+sum(m*(1<<(L*i)) for i,m in c.items())
        assert all((f-L*len(E))//(1<<(L*i))%(1<<L)==m for i,m in c.items())
        print('chains:',len(E),L,'square' if bip else 'triangle','f1',f)

def gadget(s):
    E=[(0,1)]*2; P,A=16,64
    for i,b in enumerate(s,1):
        E.extend([(i,i+1)]*2)
        if b:E.append((0,i+1))
        P,A=16*P+8*b,A+64+128*b*P
    adj=defaultdict(list)
    for x,y in E:adj[x].append(y);adj[y].append(x)
    t=len(s)+1
    def paths(x,visited):
        if x==t:return 1
        return 8*sum(paths(y,visited|{y}) for y in adj[x] if y not in visited)
    assert paths(0,{0})==P and sum(8**i*c for i,c in cycles(E).items())==A
    return E,t,P,A

base=list(combinations(range(3),2))
nodes={}
for s in product((0,1),repeat=2):
    D,t,P,A=gadget(s)
    J,n=replace(base,lambda:(D,t))
    d=len(J)-n+1
    assert len(J)<=3*d and d+6*len(J)<=19*d and 9*len(J)<=27*d
    nodes[P]=sum(c*8**i for i,c in cycles(J).items())-len(base)*A
    assert nodes[P]==P**3
assert len(nodes)==4
def denom(x):
    val=1
    for y in nodes:
        if y!=x:val*=x-y
    return val
assert sum(Fraction(nodes[x],denom(x)) for x in nodes)==1
print('4-node cubic interpolation exact, nodes',list(nodes))

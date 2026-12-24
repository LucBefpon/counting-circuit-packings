"""Tiny independent tests for Sections 2-3. Standard library, no snapshot imports.

Brute force takes minimal support sets without a rank test. The second
enumerator guesses hit patterns, greedy pool lists and presence masks.
Core disjointness there is enumerated directly to isolate the pool test.
These are bounded regression tests, not implementations of the time bounds.
"""

from collections import Counter, deque
from itertools import combinations, product
from random import Random

stats = Counter()


def subsets(xs):
    xs = tuple(xs)
    for r in range(len(xs)+1):
        yield from combinations(xs, r)


class Field:
    def __init__(self, q):
        self.q = q
        self.el = range(q)
        self.add = [[(x+y) % q if q != 4 else x ^ y for y in self.el] for x in self.el]
        # Polynomial basis 1, X with X^2 = X + 1 over GF(2).
        def times(x, y):
            if q != 4:
                return (x*y) % q
            z = (x if y & 1 else 0) ^ (x << 1 if y & 2 else 0)
            return z ^ (7 if z & 4 else 0)
        self.mul = [[times(x, y) for y in self.el] for x in self.el]
        self.neg = [row.index(0) for row in self.add]
        self.inv = [0] + [row.index(1) for row in self.mul[1:]]

    def vectors(self, d):
        return product(self.el, repeat=d)

    def scale(self, a, x):
        return tuple(self.mul[a][t] for t in x)

    def plus(self, x, y):
        return tuple(self.add[a][b] for a,b in zip(x,y,strict=True))

    def minus(self, x, y):
        return self.plus(x, self.scale(self.neg[1], y))

    def dot(self, f, x):
        ans = 0
        for a, b in zip(f, x, strict=True):
            ans = self.add[ans][self.mul[a][b]]
        return ans

    def span(self, xs, h):
        # Explicit vector sets avoid numerical or row-reduction conventions.
        space = {(0,) * h}
        for x in xs:
            if x not in space:
                space = {self.plus(y, self.scale(a,x)) for a in self.el for y in space}
        return space

    def grow(self, xs, h):
        basis = []
        for x in xs:
            if x not in self.span(basis,h):
                basis.append(x)
        return basis

    def rank(self, xs, h):
        return len(self.grow(xs,h))


def units(h):
    return [tuple(int(i == j) for i in range(h)) for j in range(h)]


def supports(F, cols, r):
    """All nonempty supports, then delete strict supersets."""
    full = {sum(1 << i for i,x in enumerate(cols) if F.dot(v,x))
            for v in F.vectors(r)}
    full.discard(0)
    small = []
    for c in sorted(full, key=lambda x: (x.bit_count(), x)):
        if not any(c & b == b for b in small):
            small.append(c)
    return small


def disjoint(masks, start=0, used=0):
    yield ()
    for i in range(start, len(masks)):
        if masks[i] & used:
            continue
        for tail in disjoint(masks, i+1, used | masks[i]):
            yield (i,) + tail


def augment(F, h, groups):
    chosen = {}
    while True:
        queue = deque(i for i in range(len(groups)) if i not in chosen)
        parent = {i: None for i in queue}
        all_chosen = F.span(chosen.values(), h)
        others = {i: F.span((x for j,x in chosen.items() if j != i), h) for i in chosen}
        end = None
        while queue and end is None:
            i = queue.popleft()
            for x in groups[i]:
                if i in chosen and chosen[i] == x:
                    continue
                if x not in all_chosen:
                    end = (i,x)
                    break
                for j, space in others.items():
                    if x not in space and j not in parent:
                        parent[j] = (i,x)
                        queue.append(j)
        if end is None:
            return set(chosen), set(chosen) & set(parent)
        size = len(chosen)
        path = 0
        while end is not None:
            i,x = end
            chosen[i] = x
            end = parent[i]
            path += 1
        assert F.rank(chosen.values(),h) == len(chosen) == size+1
        stats["nontrivial augmentations"] += int(path > 1)


def check_selection(F, h, groups, sites, pack, hist):
    ix = set(range(len(groups)))
    rank = {frozenset(J): F.rank([x for i in J for x in groups[i]],h) for J in subsets(ix)}
    rho = lambda J: rank[frozenset(J)]
    pi = max(hist)
    d = h+len(ix)-pi
    L,T = augment(F,h,groups)
    O = ix-L
    assert len(T) == rho(T) == rho(T | O) and rho(O) <= len(L) <= d
    assert all(sum(1 for i in L if i in J) <= rho(J) for J in rank)
    for best in (p for p in pack if len(p) == pi):
        good = {i for i in ix if sites[i] in best}
        assert O <= good
        for P in subsets(good):
            for J in subsets(ix-good):
                assert rho(P)+len(J) <= d
                assert len(J)+rho(P) <= rho(P+J)
                stats["loss inequalities"] += 1
    for J in rank:
        removed = sum(sites[i] for i in J)
        residual = Counter(len(p) for p in pack if all(not (c & removed) for c in p))
        if J == O:
            assert max(residual)+len(O) == pi and residual[max(residual)] == hist[pi]
            assert h+len(L)-rho(O)-max(residual) == d-rho(O)
        for _ in J:
            residual = residual + Counter({z+1:n for z,n in residual.items()})
        assert residual <= hist and (residual == hist) == (rho(J) == 0)
        assert (residual[1] == hist[1]) == (rho(J) == 0)
        stats["deletion splits"] += 1
        stats["strict first coefficient"] += int(residual[1] < hist[1])


def greedy_guesses(F, h, start, pool, limit):
    # A branch can guess an earlier unavailable vector, later rejected by IE.
    def step(i, space, guessed, blocked):
        if i == len(pool):
            yield space, guessed, blocked
            return
        x = pool[i]
        if x in space:
            yield from step(i+1, space, guessed, blocked)
        else:
            yield from step(i+1, space, guessed, blocked | {x})
            if len(guessed) < limit:
                yield from step(i+1, F.span([*space,x],h), guessed | {x}, blocked)
    yield from step(0, F.span(start,h), set(), set())


def shifts(F, rows, group):
    opt = []
    image = [tuple(F.dot(v,x) for v in rows) for x in group]
    # Enumerate every shift in the product space, including inadmissible ones.
    for z in F.vectors(len(rows)):
        values = [F.plus(z,y) for y in image]
        if any(sum(bool(y) for y in w)>1 for w in values):
            continue
        if any(all(y[k] for y in values) for k in range(len(rows))):
            continue
        hit = [next((k for k,v in enumerate(y) if v),-1) for y in values]
        diffs = []
        for k in range(len(rows)):
            zeros = [x for x,y in zip(group,values) if not y[k]]
            diffs.append({F.minus(x,y) for x in zeros for y in zeros})
        opt.append((hit,diffs,max(hit)==-1))
    return image, opt
def pool_sum(F, h, core, groups, rows):
    j = len(rows)
    zeros = [[x for x in core if not F.dot(row,x)] for row in rows]
    fixed = [set() for _ in rows]
    choices, variable = [], []
    T, witnesses = [], []
    common_pool = set()
    for i, group in enumerate(groups):
        image, opts = shifts(F,rows,group)
        if not opts:
            return Counter()
        choices.append(opts)
        # A row has a zero for every admissible shift. Distinct values
        # therefore have distinct nonempty zero sets, also over GF(4).
        active = [k for k in range(j)
                  if len({tuple(c==k for c in hit) for hit,_,_ in opts}) > 1]
        variable.append(active)
        assert len(active) <= 2
        if len(opts) > 1:
            for hit,_,_ in opts:
                assert all(k in active or k == -1 for k in hit)
                for k in active:
                    assert len({x for x,c in zip(image,hit) if c != k}) == 1
            for a,b in combinations(range(len(group)),2):
                if image[a] == image[b]:
                    x = F.minus(group[a],group[b])
                    if x not in F.span(T,h):
                        T.append(x)
                        witnesses.append((i,a,b))
        for k in range(j):
            if k not in active:
                fixed[k].update(opts[0][1][k])
            else:
                for _,diffs,_ in opts:
                    common_pool.update(diffs[k])
    assert common_pool <= F.span(T,h)
    pool = sorted(common_pool)
    answer = Counter()
    for marks in product(*[[-1]+variable[i] for i,_,_ in witnesses]):
        local = [opts[:] for opts in choices]
        for mark,(i,a,b) in zip(marks,witnesses):
            local[i] = [entry for entry in local[i] if entry[0][a]==entry[0][b]==mark]
        if not all(local):
            continue
        stats["feasible basis hit patterns"] += 1
        guesses = []
        for k in range(j):
            start = fixed[k] | {x for x,mark in zip(T,marks) if mark != k}
            guesses.append(list(greedy_guesses(F,h,start,pool,marks.count(k))))
        for plan in product(*guesses):
            if any(len(F.span([*space,*zeros[k]],h)) != F.q**(h-1)
                   for k,(space,_,_) in enumerate(plan)):
                continue
            required = [(k,x) for k,(_,needed,_) in enumerate(plan) for x in sorted(needed)]
            assert len(required)<=len(T)
            value = Counter()
            for avoid in subsets(required):
                poly = {0: (-1)**len(avoid)}
                for i,opts in enumerate(local):
                    counts = [0,0]
                    for _,diffs,optional in opts:
                        if any(plan[k][2] & diffs[k] for k in variable[i]):
                            continue
                        if any(k in variable[i] and x in diffs[k] for k,x in avoid):
                            continue
                        counts[0] += 1
                        counts[1] += int(optional)
                    out = Counter()
                    for degree,c in poly.items():
                        for inc,times in enumerate(counts):
                            out[degree+inc] += c*times
                    poly = out
                value.update(poly)
                stats["negative nonzero pool terms"] += int(bool(len(avoid)%2) and any(poly.values()))
            assert all(n>=0 for n in value.values())
            if any(value.values()):
                stats["largest successful presence list"] = max(
                    stats["largest successful presence list"],len(required))
                if len(required)>=2:
                    stats["successful multi-presence lists"] += 1
            answer.update(value)
    # Independent pivot test with the unrestricted Cartesian product of local options.
    direct = Counter()
    for chosen in product(*choices):
        if all(F.rank(zeros[k]+[x for _,diff,_ in chosen for x in diff[k]],h)==h-1
               for k in range(j)):
            part = Counter({0:1})
            for _,_,optional in chosen:
                if optional:
                    part.update({u+1:n for u,n in part.items()})
            direct.update(part)
    assert direct == answer
    stats["compared lift sets"] += 1
    return answer


def instance(F, h, extra, additions):
    core = units(h) + extra
    groups = [[(0,)*h] + g for g in additions]
    r = h+len(groups)
    columns = [x+(0,)*len(groups) for x in core]
    sites = []
    for i,g in enumerate(groups):
        sites.append(((1<<len(g))-1)<<len(columns))
        columns.extend(x+units(len(groups))[i] for x in g)
    circuits = supports(F, columns, r)
    assert set(sites)<=set(circuits)
    pack = [tuple(circuits[i] for i in ids) for ids in disjoint(circuits)]
    hist = Counter(map(len,pack))
    check_selection(F,h,groups,sites,pack,hist)

    W = F.grow((x for g in groups for x in g),h)
    records = []
    for v in F.vectors(h):
        if not any(v):
            continue
        # W-profile first, then the core convention if it is zero.
        key = tuple(F.dot(v,x) for x in W)+v
        if next(x for x in key if x) == 1:
            records.append(v)
    masks = [sum(1<<i for i,x in enumerate(core) if F.dot(v,x)) for v in records]
    got = Counter()
    for ids in disjoint(masks):
        rows = [records[i] for i in ids]
        profiles = [tuple(F.dot(v,x) for x in W) for v in rows]
        used = [p for p in profiles if any(p)]
        assert len(used) <= 2*F.rank(used,len(W))
        ways = pool_sum(F,h,core,groups,rows)
        if any(ways.values()) and len(used) != len(set(used)):
            stats["successful equal restrictions"] += 1
        got.update({len(ids)+i:n for i,n in ways.items()})
    assert got == hist,(F.q,h,extra,additions,got,hist)
    stats[f"matrices over GF({F.q})"] += 1


def main():
    rng = Random(314159)
    for q in (2,3,4):
        F = Field(q)
        instance(F,0,[],[])
        instance(F,0,[()],[[],[()]])
        x,y = units(2)
        instance(F,2,[],[[x,y],[x],[y]])
        instance(F,2,[],[[x,y],[x]])
        instance(F,2,[(0,0),x], [[(1,1),(1,1)],[(1,1)],[]])
        v,x,y = units(3)
        instance(F,3,[],[[x,y,v,F.plus(v,x),F.plus(v,y)]])
        if q == 2:
            a,b,c,d = units(4)
            u = F.plus(a,b)
            instance(F,4,[],[[c,d,u,F.plus(u,c),F.plus(u,d)],[u]])
        for _ in range(36):
            h = rng.randrange(1,4)
            def vector():
                return tuple(rng.randrange(q) for _ in range(h))
            groups = [[vector() for _ in range(rng.randrange(4))]
                      for _ in range(rng.randrange(1,4))]
            if rng.randrange(2):
                groups[0] *= 2
            instance(F,h,[vector() for _ in range(rng.randrange(4))],groups)
    for key in ("nontrivial augmentations", "strict first coefficient",
                "negative nonzero pool terms","successful multi-presence lists",
                "successful equal restrictions"):
        assert stats[key] > 0
    for key in sorted(stats):
        print(key,stats[key])
    print("PASS   selection, original histograms, and local greedy recovery")


if __name__ == "__main__":
    assert __debug__
    main()

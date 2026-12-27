"""Local and end-to-end finite checks for LGRAPH015.
From the output folder run python3 -B check.py
Uses only the standard library. All graphs and set families are processed one at a time.
"""
from collections import Counter
from itertools import combinations, product
from random import Random

SEED = 150337
rng = Random(SEED)
stats = Counter()
X, Y = set(range(3)), set(range(3, 6))
x = 0

def graph(n):
    return [set() for _ in range(n)]

def edge(g, u, v):
    assert u != v
    g[u].add(v)
    g[v].add(u)

def join(g, a, b):
    for u in a:
        for v in b:
            edge(g, u, v)

def nb(g, a):
    return set().union(*(g[u] for u in a))

def components(g, a):
    left = set(a)
    while left:
        start = left.pop()
        seen = {start}
        stack = [start]
        while stack:
            nxt = g[stack.pop()] & left
            seen |= nxt
            left -= nxt
            stack.extend(nxt)
        yield seen

def connected(g, a):
    return bool(a) and next(components(g, a)) == a

def verify(g, a, b, left, right, proper=None):
    # Check all 28 unordered pairs of bags against the exact target graph.
    assert len(left) == len(right) == 3
    bags = [a, b] + [{u} for u in sorted(left)] + [{u} for u in sorted(right)]
    used = set().union(*bags)
    assert len(used) == sum(map(len, bags))
    if proper is not None:
        assert used < proper
    for i, s in enumerate(bags):
        assert connected(g, s)
        ns = nb(g, s)
        for j in range(i+1, 8):
            need = (i == 0 and j <= 4) or (i == 1 and j >= 5)
            assert bool(ns & bags[j]) == need

def path_instance(sizes, nB=1):
    # Three initial gaps each have one noncontact. There is a contact on either side of each later gap.
    red = [6, 8, 10, 12]
    gaps = []
    for d in sizes:
        gaps.append(list(range(red[-1]+1, red[-1]+d+1)))
        red.append(red[-1]+d+1)
    p = list(range(6, red[-1]+1))
    b = list(range(red[-1]+1, red[-1]+1+nB))
    g = graph(b[-1]+1)
    for seq in [p, b]:
        for u, v in zip(seq, seq[1:]):
            edge(g, u, v)
    join(g, {x}, red)
    edge(g, 1, p[0])
    edge(g, 2, p[-1])
    for j, y in enumerate(sorted(Y)):
        edge(g, y, b[(j*(nB-1))//2])
    return g, red, p, b, gaps

def flanks(g, red, u, s, t):
    verify(g, {x}, set(range(s+1, t)), set(red[:3]), {s,t,u}, set(range(len(g))))

def exhaustive_local():
    # Every ordering of 1..7 gap vertices with every pattern of gap boundaries
    # and every possible neighbourhood of one vertex missing D.
    for n in range(1, 8):
        for cuts in product(range(2), repeat=n-1):
            sizes = [1]
            for cut in cuts:
                if cut:
                    sizes.append(1)
                else:
                    sizes[-1] += 1
            g, red, p, b, gaps = path_instance(sizes)
            u = b[0]
            z = sum(gaps, [])
            which = {v:i for i,L in enumerate(gaps) for v in L}
            edge(g, u, red[3])
            for mask in range(1 << n):
                stats['local_neighbourhoods'] += 1
                hit = {v for j,v in enumerate(z) if mask >> j & 1}
                miss = sorted(set(z) - hit)
                for v in z:
                    if v in hit:
                        edge(g, u, v)
                    else:
                        g[u].discard(v)
                        g[v].discard(u)
                pairs = [(s,t) for s,t in combinations(miss,2)
                         if which[s] != which[t] and any(s<v<t for v in hit)]
                if pairs:
                    flanks(g, red, u, *pairs[0])
                    stats['interval_replacements'] += 1
                elif miss and which[miss[0]] != which[miss[-1]]:
                    assert not any(miss[0] < v < miss[-1] for v in hit)
                elif miss and any(miss[0] < v < miss[-1] for v in hit):
                    stats['noninterval_one_gap'] += 1
                # All possible triples of private witnesses for the cover argument.
                for s, v, t in combinations(z, 3):
                    if v not in hit or s in hit or t in hit:
                        continue
                    if which[s] != which[t]:
                        flanks(g, red, u, s, t)
                        stats['private_different'] += 1
                    else:
                        other = [w for w in miss if which[w] != which[s]]
                        if other:
                            w = other[0]
                            flanks(g, red, u, min(w,s), max(w,t))
                            stats['private_same_flank'] += 1
                        else:
                            assert all(w in hit or which[w] == which[s] for w in z)
                            stats['private_same_cover'] += 1
    assert stats['noninterval_one_gap'] > 0

def check_replacements():
    # Empty gaps, adjacent single-vertex gaps and all triples of removed vertices,
    # including the case where the connection from B avoids D.
    for sizes in product(range(4), repeat=4):
        for nbags in (1, 3):
            g, red, p, b, gaps = path_instance(sizes, nbags)
            a, B = set(p), set(b)
            edge(g, p[0], b[0])
            verify(g, a, B, X, Y)
            for indices in combinations(range(4), 3):
                for triple in product(*(gaps[i] for i in indices)):
                    L = set(triple)
                    verify(g, ({x} | set(p[6:]))-L, B | set(p[:5]), L, Y, a | B | X | Y)
                    stats['prefix_replacements'] += 1
            g[p[0]].remove(b[0])
            g[b[0]].remove(p[0])
            if all(gaps):
                for i in range(4):
                    q = len(g)
                    g.append(set())
                    edge(g, q, b[0])
                    edge(g, q, gaps[i][0])
                    verify(g, a | {q}, B, X, Y)
                    L = {gap[-1] for j,gap in enumerate(gaps) if j!=i}
                    verify(g, (a | {q,x})-L, B, L, Y, a | B | X | Y | {q})
                    stats['reserved_endpoint_replacements'] += 1
                    g[b[0]].remove(q)
                    g[gaps[i][0]].remove(q)
                    g.pop()

def root_trial(g, red, p, b, gaps):
    # T is pruned by connectivity and attachment alone, U by set cover alone.
    Z = set(sum(gaps, []))
    Q = set(p[:5])
    T = set(b)
    for v in b:
        t = T - {v}
        if connected(g, t | Q) and Y <= nb(g, t):
            T = t
    assert connected(g, T | Q) and Y <= nb(g,T)
    assert len(T & nb(g,Q)) <= 3
    missing = [min(set(gap) - nb(g,T)) for gap in gaps if set(gap)-nb(g,T)]
    if len(missing) >= 3:
        L = set(missing[:3])
        verify(g, ({x} | set(p[6:]))-L, Q | T, L, Y, set(range(len(g))))
        stats['random_prefix_replacements'] += 1
        return
    U = set(T)
    for v in sorted(T):
        if Z & nb(g, U-{v}) == Z & nb(g,T):
            U.remove(v)
    M = U
    if len(U) > 5:
        private = []
        for u in sorted(U - nb(g,Q))[:3]:
            private.append((min((Z & g[u])-nb(g,U-{u})),u))
        (s,_),(v,u),(t,_) = sorted(private)
        earlier = [w for w in Z - g[u] if w < v]
        later = [w for w in Z - g[u] if v < w]
        s,t = min(earlier),max(later)
        if any(s < r < t for r in red):
            flanks(g, red, u, s, t)
            stats['random_private_replacements'] += 1
            return
        M = {u}
        stats['random_one_gap'] += 1
    assert len(M) <= 5
    assert sum(bool(set(c)&set(red)) for c in components(g, set(p)&(g[x]|nb(g,M)))) <= 6
    stats['random_bound'] += 1

def trial_suite():
    for trial in range(1500):
        k = rng.randrange(3,13)
        sizes = [rng.randrange(4) for _ in range(k)]
        if trial%10 == 0:
            sizes = [1]*k
        g, red, p, b, gaps = path_instance(sizes, rng.randrange(1,15))
        edge(g, p[0], b[0])
        if trial%10 == 0:
            for j,L in enumerate(gaps):
                edge(g, L[0], b[j%len(b)])
        else:
            prob = rng.choice([0, .05, .25, .75, 1])
            for v in p:
                for u in b:
                    if rng.random() < prob:
                        edge(g, v, u)
        verify(g, set(p), set(b), X, Y)
        root_trial(g, red, p, b, gaps)
    # Seven private contacts all in one long gap.
    g, red, p, b, gaps = path_instance([7,0,0], 7)
    edge(g, p[0], b[0])
    for u,v in zip(b,gaps[0]):
        edge(g, u, v)
    root_trial(g, red, p, b, gaps)
    assert stats['random_one_gap'] and stats['random_private_replacements']

def picks(c):
    for i in range(1,len(c)+1):
        yield from combinations(c,i)

def test_selection(g, ca, cb):
    # Brute force on the contracted component implements the decision oracle for tiny tests.
    va, vb = set().union(*ca), set().union(*cb)
    if not X <= nb(g,va) or not Y <= nb(g,vb):
        return False
    free = set(range(6,len(g)))-nb(g,X|Y)-va-vb
    units = list(ca)+list(cb)+[{u} for u in sorted(free)]
    h = graph(len(units))
    for i,S in enumerate(units):
        for j in range(i):
            if nb(g,S)&units[j]:
                edge(h,i,j)
    ra = set(range(len(ca)))
    rb = set(range(len(ca),len(ca)+len(cb)))
    c = next(C for C in components(h,range(len(h))) if 0 in C)
    if not ra|rb <= c:
        return False
    neutral = sorted(c-ra-rb)
    for bits in product(range(2), repeat=len(neutral)):
        A = ra | {v for bit,v in zip(bits,neutral) if bit}
        B = c - A
        if connected(h,A) and connected(h,B):
            verify(g, set().union(*(units[i] for i in A)), set().union(*(units[j] for j in B)), X,Y)
            return True
    return False

def direct(g):
    for labels in product(range(3),repeat=len(g)-6):
        a = {i for i,t in enumerate(labels,6) if t==1}
        b = {i for i,t in enumerate(labels,6) if t==2}
        na, n_b = nb(g,a), nb(g,b)
        if X <= na and Y <= n_b and not Y&na and not X&n_b and na&b and connected(g,a) and connected(g,b):
            return True
    return False

def small():
    # All free graphs on 2..4 vertices, each free vertex complete or anticomplete
    # to each of two independent leaf triples. Empty marks suffice at these sizes.
    for size in range(2,5):
        V = set(range(6,6+size))
        pairs = list(combinations(sorted(V),2))
        for mask in range(1<<len(pairs)):
            for lab in product(range(4), repeat=size):
                g = graph(6+size)
                for i,(u,v) in enumerate(pairs):
                    if mask>>i&1:
                        edge(g,u,v)
                for v,l in enumerate(lab,6):
                    if l&1:
                        join(g,X,{v})
                    if l&2:
                        join(g,Y,{v})
                sa,sb = nb(g,X),nb(g,Y)
                ca = list(components(g,sa-sb))
                cb = list(components(g,sb-sa))
                reduced = any(test_selection(g,i,j) for i in picks(ca) for j in picks(cb))
                assert direct(g)==reduced
                stats['small_yes' if reduced else 'small_no'] += 1

def lifted_trial(g,a,b,ma,mb):
    verify(g,a,b,X,Y)
    V = set(range(6,len(g)))
    ea,eb = a&nb(g,ma), b&nb(g,mb)
    assert len(ea)<=4*len(ma) and len(eb)<=4*len(mb)
    sa = V & (nb(g,X)|(nb(g,mb)-eb))
    sb = V & (nb(g,Y)|(nb(g,ma)-ea))
    assert not sa&b and not sb&a
    ca = [c for c in components(g,sa-sb) if c&a&nb(g,X)]
    cb = [c for c in components(g,sb-sa) if c&b&nb(g,Y)]
    va,vb = set().union(*ca),set().union(*cb)
    verify(g,a|va,b|vb,X,Y)
    stats['enlarged'] += int(bool((va-a)|(vb-b)))
    stats['overlap'] += int(bool(sa&sb))
    stats['released_internal'] += int(bool(((sa-va)&a)|((sb-vb)&b)))
    assert test_selection(g,ca,cb)
    stats['planted_lifts'] += 1

def plant():
    for _ in range(800):
        na,nbb = rng.randrange(1,6),rng.randrange(1,6)
        a = set(range(6,6+na))
        b = set(range(6+na,6+na+nbb))
        g = graph(6+na+nbb+3)
        for c,W in [(a,X),(b,Y)]:
            for v in sorted(c)[1:]:
                edge(g,v,rng.choice(sorted(w for w in c if w<v)))
            for w in sorted(W):
                edge(g,w,rng.choice(sorted(c)))
        edge(g,rng.choice(sorted(a)),rng.choice(sorted(b)))
        for u,v in combinations(range(len(g)),2):
            if u in X and v in Y|b|X or u in Y and v in Y|X|a:
                continue
            if rng.randrange(7)==0:
                edge(g,u,v)
        ma = {u for u in sorted(a) if rng.randrange(2)}
        mb = {u for u in sorted(b) if rng.randrange(2)}
        lifted_trial(g,a,b,ma,mb)
    assert all(stats[k] for k in ('enlarged','overlap','released_internal'))

def regressions():
    # Check the obstruction to using three consecutive contacts as leaves.
    g = graph(12)
    for v in range(1,10):
        edge(g,v,v+1)
    join(g,{0},{1,2,3,4,6,8,10})
    edge(g,11,7)
    assert 2 in g[1] and 3 in g[2]
    assert {1,2,3} <= g[0]
    assert not nb(g,{1,6,8}) & {1,6,8}
    # Representatives of the first three runs for all binary strings up to length 11.
    for n in range(1,12):
        for sig in product(range(2),repeat=n):
            start = [i for i,b in enumerate(sig) if b and (i==0 or not sig[i-1])]
            assert all(j-i>=2 for i,j in zip(start,start[1:]))
            if len(start)>=4:
                assert start[3]-start[2]>=2
            stats['run_strings'] += 1
    # Degree four and three branches at the contracted prefix.
    g = graph(14)
    a,b = set(range(6,11)),set(range(11,14))
    join(g,{6},a-{6})
    for i in range(3):
        edge(g,i,7+i)
        edge(g,i+3,11+i)
        edge(g,10,11+i)
    edge(g,11,12)
    edge(g,12,13)
    assert len(g[6]&a)==4 and len(g[10]&b)==3
    lifted_trial(g,a,b,{6},b)

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions are required')
    print('command: python3 -B check.py')
    print('seed:',SEED)
    print('run strings: lengths 1..11; local masks: 1..7 gap vertices with every gap boundary pattern')
    print('replacement tests: four gap lengths 0..3, opposite sizes 1 and 3')
    print('rooted trials: 1500 random, 3..12 later gaps of lengths 0..3, opposite size 1..14, and one long-gap case')
    print('fixed leaves: all graphs on 2..4 other vertices with all-or-none triple adjacencies')
    print('lifting: 800 random cases with centre sizes 1..5, 3 extra vertices, and one degree-four case')
    exhaustive_local()
    check_replacements()
    trial_suite()
    small()
    plant()
    regressions()
    for k,v in sorted(stats.items()):
        print(k,v)
    print('PASS')

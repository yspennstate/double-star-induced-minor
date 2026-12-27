"""Run python3 -B endpoint_check.py in the output folder. Standard library only.
Streaming checks, one small graph at a time. Assertions must be enabled.
"""
from collections import Counter
from itertools import combinations, product
from random import Random
from check import (graph, edge, join, nb, connected, components, verify, test_selection, X, Y)

SEED = 15033702
rng = Random(SEED)
counts = Counter()
x, u, w = 0, 1, 2

def four_sets():
    # All connected centres on 1..4 labels. Each of the four attachment sets
    # is any nonempty subset, independently. Filter by single-vertex deletions.
    for n in range(1, 5):
        V = set(range(n))
        pairs = list(combinations(range(n), 2))
        for pattern in range(1 << len(pairs)):
            g = graph(n)
            for j, (v, z) in enumerate(pairs):
                if pattern >> j & 1:
                    edge(g, v, z)
            if not connected(g, V):
                continue
            removable = sum(1 << v for v in V if connected(g, V - {v}))
            singleton = [a if a and not a & (a-1) else 0 for a in range(1 << n)]
            for a, b, c, d in product(range(1, 1 << n), repeat=4):
                counts['connected_attachments'] += 1
                fixed = singleton[a] | singleton[b] | singleton[c] | singleton[d]
                if removable & ~fixed:
                    continue
                counts['deletion_minimal'] += 1
                multi = sum(not singleton[z] for z in (a,b,c,d))
                assert multi <= 2
                if multi == 2:
                    assert sum(map(len, g)) == 2*(n-1) and max(map(len, g)) <= 2
                    assert sum(1 << v for v in V if len(g[v]) == 1) == fixed
                    counts['forced_path'] += 1

def build(sig, size):
    p = list(range(6, 6+len(sig)))
    B = list(range(6+len(sig), 6+len(sig)+size))
    g = graph(B[-1]+1)
    for seq in (p, B):
        for a,b in zip(seq,seq[1:]):
            edge(g,a,b)
    edge(g,u,p[0])
    edge(g,w,p[-1])
    join(g, {x}, [v for v,bit in zip(p,sig) if bit])
    for i,y in enumerate(sorted(Y)):
        edge(g,y,B[(i*(size-1))//2])
    return g,p,B

def gaps_on(g,p):
    starts,ends = [],[]
    for v in p:
        if v in g[x]:
            if v-1 not in g[x]:
                starts.append(v)
            if v+1 not in g[x]:
                ends.append(v)
    return starts,[list(range(i+1,j)) for i,j in zip(ends,starts[1:])]

def unique():
    for n in range(1,12):
        for sig in product(range(2), repeat=n):
            if not any(sig):
                continue
            g,p,B = build(sig,1)
            edge(g,p[0],B[0])
            verify(g,set(p),set(B),X,Y)
            counts['unique_strings'] += 1
            _,gaps = gaps_on(g,p)
            for g1,g2 in combinations(gaps,2):
                for s,t in product(g1,g2):
                    verify(g,(set(p)-{s,t})|{x},set(B),{w,s,t},Y,set(range(len(g))))
                    counts['unique_replacements'] += 1

def route(g,B,y,D):
    # Search from all neighbours of y in B. Stop as soon as a vertex sees D.
    q = [[v] for v in sorted(g[y]&B)]
    seen = set(g[y]&B)
    for path in q:
        v = path[-1]
        if g[v]&D:
            return path
        for z in sorted((g[v]&B)-seen):
            seen.add(z)
            q.append(path+[z])
    raise AssertionError('No path to D')

def sharp(g,p,B,method):
    # Each branch must produce either a strict submodel or a bounded mark set.
    orig = set(range(len(g)))
    a = set(p)
    B = set(B)
    verify(g,a,B,X,Y)
    starts,gaps = gaps_on(g,p)
    assert len(starts) >= 6
    D = set(starts[:3])
    Q = {v for v in p if v <= starts[2]}
    R = {v for v in p if v >= starts[3]}
    Z = set(sum(gaps[3:],[]))
    ypair = {3,5}
    def smaller(s,b):
        verify(g,{x},{v for v in p if v>s},D,{w,s,b},orig)
        counts[method+'_suffix'] += 1
    if method == 'segments':
        hit = bool(nb(g,B)&D)
        M = set()
        if hit:
            paths = [route(g,B,y,D) for y in sorted(ypair)]
            T = set().union(*paths)
            M = {r[-1] for r in paths}
            counts['coincident_ends'] += int(len(M)==1)
        else:
            T = B
        for b in sorted(B-nb(g,D)):
            if g[b]&Z:
                last = max(g[b]&Z)
                misses = [s for s in Z-g[b] if s < last]
                if misses:
                    smaller(min(misses),b)
                    return
        eligible = B-nb(g,D)
        if eligible:
            b = max(sorted(eligible),key=lambda v:len(g[v]&Z))
            if g[b]&Z:
                M.add(b)
    else:
        hit = bool(nb(g,B)&Q)
        T = set(B)
        if hit:
            for v in sorted(B):
                t = T-{v}
                if connected(g,t|Q) and ypair <= nb(g,t):
                    T = t
            assert len(T&nb(g,Q)) <= 2
        M = set(T)
        for b in sorted(T):
            if Z&nb(g,M-{b}) == Z&nb(g,T):
                M.remove(b)
        if len(M) > 3:
            private = []
            for b in sorted(M-nb(g,Q)):
                private.append((min((Z&g[b])-nb(g,M-{b})),b))
            (s,_),(t,b) = sorted(private)[:2]
            assert s<t and s not in g[b] and t in g[b]
            smaller(s,b)
            return
    assert len(M) <= 3 and Z&nb(g,T) <= Z&nb(g,M)
    if hit:
        counts[method+'_disconnected_T'] += int(not connected(g,T))
    missed = [min(set(gap)-nb(g,M)) for gap in gaps[3:] if set(gap)-nb(g,M)]
    if len(missed) >= 2:
        s,t = missed[0],missed[-1]
        if hit:
            verify(g,(R-{s,t})|{x},Q|T,{s,t,w},ypair|{u},orig)
            counts[method+'_transfer'] += 1
        else:
            verify(g,(a-{s,t})|{x},B,{s,t,w},Y,orig)
            counts[method+'_retain'] += 1
    else:
        contacts = a&nb(g,X)
        cc = [c for c in components(g,contacts|(a&nb(g,M))) if c&contacts]
        assert len(cc) <= 7
        counts[method+'_bound'] += 1
        counts[method+'_three_marks'] += int(len(M)==3)
        counts[method+'_seven_groups'] += int(len(cc)==7)

def multiple():
    # All profiles of hitting D, Q only, or neither, and all 3-by-3
    # adjacencies to later gaps. The two layouts have gap lengths 1,1,1 and 2,1.
    for late in ([1,1,1],[2,1]):
        sig = [0,0,1,0,1,0,1,0,1]
        for d in late:
            sig += [0]*d+[1]
        sig += [0,0]
        for mode in product(range(3),repeat=3):
            for mask in range(512):
                g,p,B = build(sig,3)
                starts,gaps = gaps_on(g,p)
                z = sum(gaps[3:],[])
                edge(g,starts[3],B[0])
                edge(g,starts[4],B[2])
                for i,b in enumerate(B):
                    if mode[i]:
                        edge(g,b,p[0] if mode[i]==1 else starts[0])
                    for j,v in enumerate(z):
                        if mask>>(3*i+j)&1:
                            edge(g,b,v)
                for m in ('segments','private'):
                    sharp(g,p,B,m)
                counts['enumerated_profiles'] += 1
    # Longer runs and gaps, varying opposite graphs and opposite leaves.
    for iteration in range(2400):
        sig = [0]*rng.randrange(4)
        runs = rng.randrange(6,13)
        for i in range(runs):
            if i:
                sig += [0]*rng.randrange(1,5)
            sig += [1]*rng.randrange(1,4)
        sig += [0]*rng.randrange(4)
        g,p,B = build(sig,rng.randrange(1,11))
        for a,b in combinations(B,2):
            if rng.randrange(8)==0:
                edge(g,a,b)
        for y in sorted(Y):
            for b in B:
                if rng.randrange(6)==0:
                    edge(g,y,b)
        starts,gaps = gaps_on(g,p)
        edge(g,starts[3],B[0])
        edge(g,starts[4],B[-1])
        if iteration%4 == 0:
            # Many private neighbours beyond the prefix.
            for i,z in enumerate(sum(gaps[3:],[])):
                edge(g,z,B[i%len(B)])
        else:
            prob = rng.choice([.02,.1,.6,.95,1])
            for v,b in product(p,B):
                if rng.random() < prob:
                    edge(g,v,b)
        for m in ('segments','private'):
            sharp(g,p,B,m)
        counts['random_profiles'] += 1
    for m in ('segments','private'):
        for key in ('suffix','transfer','retain','bound','three_marks','seven_groups','disconnected_T'):
            assert counts[m+'_'+key] > 0

def enumerate_models(g):
    # All singleton-leaf placements, up to automorphisms of the pattern.
    # Unused vertices and arbitrary disjoint connected centres are allowed.
    V = set(range(len(g)))
    for leaves in combinations(sorted(V),6):
        L = set(leaves)
        if L & nb(g,L):
            continue
        counts['independent_sixes'] += 1
        for two in combinations(leaves[1:],2):
            left = {leaves[0],*two}
            right = L-left
            free = V-L
            ca = free-nb(g,right)
            cb = free-nb(g,left)
            if not left <= nb(g,ca) or not right <= nb(g,cb):
                continue
            vertices = sorted(ca|cb)
            options = [[0]+[j for j,c in enumerate((ca,cb),1) if v in c] for v in vertices]
            for assignment in product(*options):
                counts['admissible_assignments'] += 1
                a = {v for v,j in zip(vertices,assignment) if j==1}
                b = {v for v,j in zip(vertices,assignment) if j==2}
                if (left <= nb(g,a) and right <= nb(g,b) and b & nb(g,a)
                    and connected(g,a) and connected(g,b)):
                    verify(g,a,b,left,right)
                    yield a,b,left,right

def alternating():
    for k in (1,2,3,4,5,8,24):
        g,p,B = build([1,0]*(k-1)+[1],1)
        join(g,p,B)
        verify(g,set(p),set(B),X,Y)
        if k<=5:
            solutions = list(enumerate_models(g))
            assert solutions == [(set(p),set(B),X,Y)]
            print('k',k,'order',len(g),'singleton-leaf models up to symmetry',len(solutions))
        for marks in (set(), set(B)):
            # Build the two candidate families with no internal exceptions.
            sa = nb(g,X)|nb(g,marks)
            sb = nb(g,Y)
            V = set(p+B)
            ca = list(components(g,V&(sa-sb)))
            cb = list(components(g,V&(sb-sa)))
            assert len(ca) == (1 if marks else k)
            assert len(cb)==1
            if marks:
                assert test_selection(g,ca,cb)
                counts['one_mark_lifts'] += 1

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions are required')
    print('command: python3 -B endpoint_check.py')
    print('seed:',SEED)
    print('labelled connected centres of order 1..4, all ordered nonempty attachment sets')
    print('one bridge endpoint: all nonzero strings of lengths 1..11 and all pairs of distinct interior gaps')
    print('two layouts (1,1,1) and (2,1), 3^3 prefix profiles, 2^9 later gap adjacencies')
    print('2400 seeded path cases: 6..12 runs of length 1..3, gaps 1..4, opposite order 1..10')
    print('alternating family: exhaustive k=1..5, one-mark lifts also at k=8,24')
    four_sets()
    unique()
    multiple()
    alternating()
    for k,v in sorted(counts.items()):
        print(k,v)
    print('PASS')

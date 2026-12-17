"""Exact finite controls for the cut formula, pencil and six-direction normalization.

No high precision Kc input. Only Python's standard library is required.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from collections import defaultdict, deque

assert __debug__


def cycle(n, t):
    edges = [tuple(sorted((i, (i+1) % n))) for i in range(n)]
    inc = [[i for i, e in enumerate(edges) if x in e] for x in range(n)]
    states = []
    for mask in range(1 << n):
        odd = {x for x in range(n) if sum((mask >> i) & 1 for i in inc[x]) % 2}
        head = odd ^ {0}
        if len(head) == 1:
            states.append((mask, head.pop()))
    index = {v: i for i,v in enumerate(states)}
    assert len(index) == 2*n
    weight = [t**m.bit_count() for m,x in states]
    A = sum(w for w,(_,x) in zip(weight,states) if x==0)
    Z = sum(weight)
    # Independent Boltzmann enumeration using exp(-2K) for every disagreement.
    b = (1-t)/(1+t)
    denom = numer = Q(0)
    for spins in product((-1,1), repeat=n):
        w = b**sum(spins[x]!=spins[y] for x,y in edges)
        denom += w
        numer += w*spins[0]*sum(spins)
    assert A/Z == denom/numer
    c = {}
    for i, (mask, x) in enumerate(states):
        for e in inc[x]:
            j = index[mask^(1<<e), sum(edges[e])-x]
            if j>i:
                c[i,j] = min(weight[i],weight[j])/(1+t)
    # Enumerate paired walks and check capacity and divergence exactly.
    flow = defaultdict(Q)
    for (f,o), wf in zip(states,weight):
        if o!=0:
            continue
        for (h,x), wh in zip(states,weight):
            mass = wf*wh/Z
            diff = f^h
            y, u, v = 0, f, h
            while y!=x:
                e, = [e for e in inc[y] if diff&(1<<e)]
                diff ^= 1<<e
                z = sum(edges[e])-y
                i = index[u,y]
                u ^= 1<<e
                v ^= 1<<e
                j = index[u,z]
                assert t**(u.bit_count()+v.bit_count()) == wf*wh
                flow[i,j] += mass
                y = z
            assert (v,0) in index
    divergence = [Q(0)]*len(states)
    for (i,j), cv in c.items():
        assert max(flow[i,j], flow[j,i]) <= cv
        divergence[i] += flow[i,j]-flow[j,i]
        divergence[j] -= flow[i,j]-flow[j,i]
    assert divergence == [w*(int(x==0)-A/Z) for w,(_,x) in zip(weight, states)]
    for s in range(1<<len(states)):
        selected = [(s>>i)&1 for i in range(len(states))]
        gap = abs(sum(d for d, yes in zip(divergence, selected) if yes))
        cost = sum(cv for (i,j),cv in c.items() if selected[i]!=selected[j])
        assert gap <= cost
    return 1<<len(states)


def edge(x,y):
    return tuple(sorted((x,y)))


def nb(x):
    for i in range(3):
        for sign in (-1,1):
            yield x[:i]+(x[i]+sign,)+x[i+1:]


def cubic():
    o = (0,0,0)
    a = (1,0,0)
    start = frozenset([edge(o,a)]),a
    layer = {start}
    S = {start}
    for _ in range(4):
        layer = {(F^{edge(x,y)},y) for F,x in layer for y in nb(x) if y!=o} - S
        S |= layer
    order = sorted(S,key=lambda pair:(pair[1],sorted(pair[0])))
    f = {v:(i*17+2)%19-9 for i,v in enumerate(order)}
    # Include two states with 5 occupied spokes at head a using plaquettes.
    p=(2,0,0)
    for sign in (-1,1):
        F = start[0]
        for j in (1,2):
            end = tuple(x+sign*(i==j) for i,x in enumerate(a))
            corner = tuple(x+(i==0) for i,x in enumerate(end))
            if j==2:
                # Reuse no spokes. The first square used +x and sign*y.
                p2=(1,-sign,0)
                c2=(1,-sign,sign)
                loop = [a,p2,c2,end,a]
            else:
                loop = [a,p,corner,end,a]
            F ^= {edge(x,y) for x,y in zip(loop,loop[1:])}
        assert sum(edge(a,y) in F for y in nb(a)) == 5
        f[F,a] = 7
    ds = set()
    for lam in (Q(1,2),Q(1),Q(7,4),Q(-2)):
        b = (lam**2-1)/(lam**2+1)
        s = 2*lam/(1+lam**2)
        qform = sq = pencil = 0
        # Pencil energy per move is |lambda*f_high - f_low|^2.
        for (F,x),fx in f.items():
            d = sum(edge(x,y) in F for y in nb(x))
            ds.add(d)
            adj = 0
            for y in nb(x):
                e = edge(x,y)
                w = F^{e},y
                fy = f.get(w,0)
                if y==o:
                    assert w not in f
                adj += fy
                if e in F:
                    sq += (lam*fx-fy)**2
                elif w not in f:
                    sq += fx**2
            qform += 3*(1+lam**2)*fx*(fx-b*(1-Q(d,3))*fx-s*adj/6)
            pencil += fx*((lam**2*d+6-d)*fx-lam*adj)
            g = lam*fx
            second = lam*g+Q(6-d,d)*fx-lam*adj/d
            assert d*second == (lam**2*d+6-d)*fx-lam*adj
        assert sq==pencil==qform>0
    assert ds=={1,3,5}
    print('PASS cubic support',len(f),'states, degrees',sorted(ds), '4 signed rational values, killed and exterior terms')


def stars():
    o=(0,0,0)
    a=(1,0,0)
    target={edge(o,a)}
    spokes=list(nb(o))
    count=0
    max_size=0
    for size in (1,3,5):
        for choice in combinations(spokes,size):
            toggle = {edge(o,x) for x in choice} ^ target
            ends = sorted(set(choice)^{a})
            for x,y in zip(ends[::2],ends[1::2]):
                queue=deque([(x,[])])
                seen={o,x}
                while queue:
                    u,path=queue.popleft()
                    if u==y:
                        toggle ^= set(path)
                        break
                    for v in nb(u):
                        if max(map(abs,v))<=2 and v not in seen:
                            seen.add(v)
                            queue.append((v,path+[edge(u,v)]))
                else:
                    raise AssertionError('no completion')
            odd=set()
            for u,v in toggle:
                odd ^= {u,v}
            assert not odd
            assert {edge(o,x) for x in choice}^{e for e in toggle if o in e} == target
            count+=1
            max_size=max(max_size,len(toggle))
    assert count==32
    print('PASS',count,'star completions, largest toggle',max_size,'edges')


total = sum(cycle(n,t) for n in (3,4,5,6) for t in (Q(1,5),Q(1,3),Q(1,2),Q(1)))
print("PASS", total, "exhaustive cuts on cycles of lengths 3 to 6 at four activities")
stars()
cubic()



def sectors():
    o = (0,0,0)
    a = (1,0,0)
    paths = [(o,a)]
    for _ in range(4):
        paths = [p+(v,) for p in paths for v in nb(p[-1]) if v!=p[-2]]
    assert len(paths)==625 and sum(p[-1]==a for p in paths)==20
    # Build three plaquettes, then sample a neighbourhood of a five-spoke state.
    F = {edge(o,a)}
    for loop in [
        [a,(2,0,0),(2,1,0),(1,1,0),a],
        [a,(1,-1,0),(1,-1,1),(1,0,1),a],
        [(1,0,-1),(2,0,-1),(2,0,-2),(1,0,-2),(1,0,-1)],
    ]:
        F ^= {edge(u,v) for u,v in zip(loop,loop[1:])}
    start = frozenset(F), a
    def moves(state):
        f,x=state
        return {(f^{edge(x,y)},y) for y in nb(x) if y!=o}
    def degree(state):
        f,x=state
        return sum(edge(x,y) in f for y in nb(x))
    S = {start}
    for _ in range(3):
        S |= set().union(*(moves(v) for v in S))
    ordered = sorted(S,key=lambda pair:(pair[1],sorted(pair[0])))
    low = [v for v in ordered if degree(v)==1]
    high = [v for v in ordered if degree(v)>1]
    assert {degree(v) for v in high}=={3,5}
    adj = {v:moves(v)&S for v in S}
    assert any(adj[v]&set(high) for v in high)
    assert any(adj[v]&set(high) for v in low)
    for v in low:
        parents=[u for u in adj[v] if degree(u)==1 and len(u[0])<len(v[0])]
        assert len(parents)<=1
    for z in [Q(6,5),Q(2),Q(9,4)]:
        def diag(v):
            d=degree(v)
            return d*z+(6-d)/z
        f = {v:(i*5)%11-5 for i,v in enumerate(ordered)}
        # Solve B_+ h = C^* f_1 using exact rational elimination.
        rhs = {v:sum(f[u] for u in adj[v] if degree(u)==1) for v in high}
        mat = [[diag(v) if u==v else Q(-int(u in adj[v])) for u in high]+[rhs[v]] for v in high]
        for i,row in enumerate(mat):
            assert row[i]>0
            row[:] = [x/row[i] for x in row]
            for j,other in enumerate(mat):
                if i!=j and other[i]:
                    other[:] = [y-other[i]*x for x,y in zip(row,other)]
        h = {v:mat[i][-1] for i,v in enumerate(high)}
        def form(g):
            return sum(g[v]*(diag(v)*g[v]-sum(g.get(u,0) for u in adj[v])) for v in g)
        sc = form({v:f[v] for v in low}) - sum(h[v]*rhs[v] for v in high)
        assert sc>0 and form(f)==sc+form({v:f[v]-h[v] for v in high})
    print('PASS 20 squares among 625 continuations, rational Schur identity for',len(low),
          'low and',len(high),'high states at 3 parameters')


sectors()

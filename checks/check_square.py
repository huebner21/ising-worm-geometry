"""Finite square-lattice calibration in Q[sqrt(2)]. Python 3.10+.

The identification of the winding equation with criticality is the
Cimasoni--Duminil-Copin theorem. This script checks the remaining algebra.
"""
from fractions import Fraction as Q
from itertools import product
from collections import Counter

assert __debug__
ONE = (1, 0)
ZERO = (0, 0)


def add(*args):
    return sum(a for a, _ in args), sum(b for _, b in args)


def mul(p, q):
    a, b = p
    c, d = q
    return (a*c + 2*b*d, a*d + b*c)


def reciprocal(p):
    a, b = p
    return Q(a, a*a-2*b*b), Q(-b, a*a-2*b*b)


def power(p, k):
    acc = ONE
    for _ in range(k):
        acc = mul(acc, p)
    return acc


t = (-1, 1)
edge_squared = reciprocal(t)
assert edge_squared == (1, 1)
assert add(power(edge_squared, 2), mul((-2, 0), edge_squared), (-1, 0)) == ZERO
b = mul(add(ONE, mul((-1, 0), t)), reciprocal(add(ONE, t)))
assert b == t
assert mul((2, 0), add(ONE, mul((-1, 0), b))) == (4, -2)
print("PASS t=b=sqrt(2)-1, edge^2=1+sqrt(2), quartic, mean degree=4-2sqrt(2)")


def winding(side):
    # Positive x,y bonds once per site. Side 1 gives two topological loops.
    edges = []
    for x, y in product(range(side), repeat=2):
        u = x + side*y
        edges += [(u,(x+1)%side+side*y,int(x+1==side)),
                  (u,x+side*((y+1)%side),2*int(y+1==side))]
    histogram = Counter()
    # Enumerate even edge sets via spanning-tree elimination.
    tree, other = [], []
    for i, e in enumerate(edges):
        x, y = e[0] % side, e[0] // side
        if (i%2 == 0 and x+1<side) or (i%2 == 1 and x==0 and y+1<side):
            tree.append(e)
        else:
            other.append(e)
    assert len(tree)==side*side-1
    for mask in range(1<<len(other)):
        odd = hom = 0
        count = mask.bit_count()
        for i,(u,v,w) in enumerate(other):
            if mask>>i & 1:
                odd ^= (1<<u) ^ (1<<v)
                hom ^= w
        for u,v,w in reversed(tree):
            if odd>>v & 1:
                odd ^= (1<<u) ^ (1<<v)
                hom ^= w
                count += 1
        assert odd==0
        histogram[hom,count]+=1
    assert sum(histogram.values())==2**(side*side+1)
    diff = ZERO
    for (hom,k), n in histogram.items():
        diff = add(diff, mul((n if hom==0 else -n,0),power(t,k)))
    assert diff==ZERO
    print("PASS square torus",side,"by",side,"even sets",sum(histogram.values()),
          "signed winding sum",diff)


for size in range(1,5):
    winding(size)

a=(1,0)
paths=[((0,0),a)]
for _ in range(4):
    paths=[p+((p[-1][0]+i,p[-1][1]+j),) for p in paths
           for i,j in [(0,1),(0,-1),(1,0),(-1,0)]
           if (p[-1][0]+i,p[-1][1]+j)!=p[-2]]
assert len(paths)==81 and sum(p[-1]==a for p in paths)==6
print("PASS square sector: 6 closed paths in 81 four-step continuations")

"""Period-23 instance of Xu and Wang (arXiv:2608.14396), (4.1)-(4.4), in exact arithmetic."""
from fractions import Fraction as Fr
import itertools

def M(rows): return [[Fr(s) for s in r.split()] for r in rows]
A  = M(["5/36 1/60 25/97", "1/60 5/77 5/91", "25/97 5/91 11/12"])
B  = M(["4/61 1/54 5/83", "1/54 13/92 23/88", "5/83 23/88 53/58"])
Qx = M(["85/93 -1/57 -3/11", "-1/57 99/100 -5/86", "-3/11 -5/86 7/78"])
Qy = M(["99/100 -1/51 -3/47", "-1/51 72/79 -18/65", "-3/47 -18/65 4/43"])
b  = [Fr(s) for s in "-2/17 -1/14 56/73".split()]
c1 = [Fr(s) for s in "33/98 -33/25 -24/55".split()]
c2 = [Fr(s) for s in "-31/99 19/36 -11/20".split()]
WORD = [(1,0,1)]*5 + [(0,1,1)]*7 + [(0,0,1)]*2 + [(0,0,0)] + [(0,0,1)]*8
P2 = [[2,0,0,0,-1,1],[0,2,1,0,-2,2],[0,1,6,2,-7,7],[0,0,2,3,-3,3],[-1,-2,-7,-3,16,-13],[1,2,7,3,-13,14]]
P = [[Fr(v,2) for v in r] for r in P2]
RHO = Fr(1,4000)

def mm(X,Y): return [[sum(X[i][k]*Y[k][j] for k in range(len(Y))) for j in range(len(Y[0]))] for i in range(len(X))]
def mv(X,v): return [sum(X[i][k]*v[k] for k in range(len(v))) for i in range(len(X))]
def tr(X): return [list(r) for r in zip(*X)]
def add(X,Y): return [[X[i][j]+Y[i][j] for j in range(len(X[0]))] for i in range(len(X))]
def det(X):
    n=len(X)
    if n==1: return X[0][0]
    return sum((-1)**j*X[0][j]*det([r[:j]+r[j+1:] for r in X[1:]]) for j in range(n))
def inv(X):
    n=len(X); W=[list(X[i])+[Fr(int(i==j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p=next(r for r in range(c,n) if W[r][c]!=0); W[c],W[p]=W[p],W[c]
        W[c]=[v/W[c][c] for v in W[c]]
        for r in range(n):
            if r!=c: W[r]=[vr-W[r][c]*vc for vr,vc in zip(W[r],W[c])]
    return [r[n:] for r in W]
def minors(X): return [det([r[:k] for r in X[:k]]) for k in range(1,len(X)+1)]

Hx = add(Qx, mm(tr(A),A)); Hy = add(Qy, mm(tr(B),B)); Kx = inv(Hx); Ky = inv(Hy)

def step(w):
    """One sweep x -> y -> z -> lambda, penalty 1, on the full state (x, y, z, lam)."""
    x,y,z,l = w
    x1 = mv(Kx, [u-v for u,v in zip(mv(tr(A), [b[i]-mv(B,y)[i]-z[i]+l[i] for i in range(3)]), c1)])
    y1 = mv(Ky, [u-v for u,v in zip(mv(tr(B), [b[i]-mv(A,x1)[i]-z[i]+l[i] for i in range(3)]), c2)])
    t  = [b[i]-mv(A,x1)[i]-mv(B,y1)[i]+l[i] for i in range(3)]
    z1 = [max(v,Fr(0)) for v in t]
    return (x1,y1,z1,[t[i]-z1[i] for i in range(3)])

def red_affine(sig):
    """The branch map on v = (y, t) for projection signs sig, as (R, r) with v+ = R v + r."""
    def f(v):
        y,t=v[:3],v[3:]
        z=[t[i] if sig[i] else Fr(0) for i in range(3)]; l=[Fr(0) if sig[i] else t[i] for i in range(3)]
        w=step(([Fr(0)]*3,y,z,l))
        # step uses max; replace by the branch-independent t: recompute t' directly
        x1=w[0]; y1=w[1]
        t1=[b[i]-mv(A,x1)[i]-mv(B,y1)[i]+l[i] for i in range(3)]
        return y1+t1
    h=f([Fr(0)]*6)
    R=[[f([Fr(int(i==j)) for i in range(6)])[r]-h[r] for j in range(6)] for r in range(6)]
    return R,h

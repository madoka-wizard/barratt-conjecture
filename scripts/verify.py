#!/usr/bin/env python3
"""Check the word calculation and compare the lambda and normalized bar complexes.

Python 3.9+. Run with charts.py in the same folder. All results are algebraic.
The geometric source and the Adams differential are proved in the paper.
"""
from functools import cache
from itertools import product
from math import comb
from collections import Counter
import charts as lam


def require(ok, *msg):
    if not ok:
        raise ArithmeticError(*msg)


def check_words():
    deg = dict(a=23,b=24,c=27,d=28)
    beta = dict(b="a",d="c")
    terms = [()]
    for i in range(4):
        terms = [w+(i,) for w in terms]+([(i,)+w for w in terms] if i else [])
    require([w for w in terms if w[-1]==0]==[(3,2,1,0)])
    hits = []
    for i,j in product((0,2),(1,3)):
        word = ("d" if 0 in (i,j) else "b")+"".join(
            "c" if k in (i,j) else "a" for k in (1,2,3))
        for w in terms:
            if "".join(word[t] for t in w)=="ccab":
                hits.append((word,w))
    require(hits==[("bacc",(3,2,1,0))],hits)
    # The degree-102 words. Apply the signed Leibniz rule before reducing.
    words = ["".join(w) for w in product(deg,repeat=4)
             if sum(deg[a] for a in w)==102]
    db,diag,pairs,edge = Counter(), Counter(), Counter(), set()
    for w in words:
        for i,a in enumerate(w):
            if a in beta and w[:i]+beta[a]+w[i+1:]=="ccab":
                db[w] += (-1)**sum(deg[x] for x in w[:i])
            if a=="d" and w[:i]+w[i+1:]=="cab":
                diag[w]+=(-1)**(deg[a]*sum(deg[x] for x in w[i+1:]))
        for j in (1,2,3):
            if w[0]+w[j]+w[1:j]+w[j+1:]=="cdab":
                pairs[w]+=1
        if w[0]=="c" and all(c in "bd" for c in w[2:]) and w[1] in "ac":
            edge.add(w)
    require(dict(db)==dict(dcab=1,cdab=-1,ccbb=1),db)
    require(dict(diag)==dict(dcab=1,cdab=1,cadb=1,cabd=1),diag)
    require(dict(pairs)==dict(cdab=1,cadb=1,cabd=1),pairs)
    require(edge=={"ccbb","cadb","cabd"},edge)
    solutions=[(b,t) for b,t in product(range(4),repeat=2)
               if (b+t)%4==0 and (b-t)%4==2]
    require(solutions==[(1,3),(3,1)],solutions)
    print("James words:",len(words),"degree-102 words. Pairings, shuffle, edge and signs agree.")
    print("Residue pairs modulo four:",solutions)


@cache
def steenrod(n,bound=99):
    """Admissible sequences of positive squares of total degree n."""
    if n==0:
        return ((),)
    return tuple((a,)+w for a in range(1,min(bound,n)+1)
                 for w in steenrod(n-a,a//2))


@cache
def reduce_adem(w):
    # The rightmost inadmissible pair is reduced first.
    for i in range(len(w)-2,-1,-1):
        a,b = w[i:i+2]
        if a>=2*b:
            continue
        result=set()
        for r in range(a//2+1):
            if comb(b-r-1,a-2*r)%2:
                pair=(a+b-r,r) if r else (a+b,)
                result.symmetric_difference_update(reduce_adem(w[:i]+pair+w[i+2:]))
        return frozenset(result)
    return frozenset((w,))


# The two complexes share the Cartan/Nishida module but have different
# bases, different relations, and separate linear-algebra implementations.
M = lam.square("D2U",lam.make_reduced(),15)
@cache
def act(w,x):
    v={x}
    for r in reversed(w):
        v=M.sq(r,v)
    return tuple(sorted(v))


@cache
def bar(s,t):
    # t has the suspension 96 removed. Each term is (operators, cohomology basis cell).
    if s==0:
        return tuple(((),x) for x,d in M.cells.items() if d==t)
    return tuple(((op,)+rest,x) for b in range(1,t-s+2)
                 for op in steenrod(b) for rest,x in bar(s-1,t-b))


@cache
def index(s,t):
    return {term:i for i,term in enumerate(bar(s,t))}


@cache
def bar_d(s,t):
    out=[]
    rows=index(s-1,t) if s else {}
    for w,x in bar(s,t):
        col=0
        if s:
            for i in range(s-1):
                for v in reduce_adem(w[i]+w[i+1]):
                    col ^= 1<<rows[(w[:i]+(v,)+w[i+2:],x)]
            for y in act(w[-1],x):
                col ^= 1<<rows[(w[:-1],y)]
        out.append(col)
    return tuple(out)


def bits(x):
    while x:
        low=x & -x
        yield low.bit_length()-1
        x^=low


def evaluate(cols,vec):
    r=0
    for i in bits(vec):
        r ^= cols[i]
    return r


@cache
def eliminate(s,t):
    # Binary column elimination. Retain the combinations exhibiting all cycles.
    pivots,cycles={},[]
    for i,v in enumerate(bar_d(s,t)):
        w=1<<i
        while v:
            j=v.bit_length()-1
            if j not in pivots:
                pivots[j]=(v,w)
                break
            c,z=pivots[j]
            v^=c
            w^=z
        if not v:
            cycles.append(w)
    return tuple(cycles),tuple(z for z,_ in pivots.values())


def rank(vectors):
    p={}
    for v in vectors:
        while v:
            i=v.bit_length()-1
            if i not in p:
                p[i]=v
                break
            v ^= p[i]
    return len(p)


def cap(s,t,j):
    # Cap with h_j removes a leading one-term square of degree 2^j.
    r=2**j
    ids=index(s,t)
    cols=[(1<<ids[(w[1:],x)]) if w[0]==(r,) else 0
          for w,x in bar(s+1,t+r)]
    source,rel=eliminate(s+1,t+r)
    z=[evaluate(cols,v) for v in source]
    b=eliminate(s+1,t)[1]
    require(all(evaluate(bar_d(s,t),v)==0 for v in z),"cap fails on cycles")
    boundary_images=[evaluate(cols,v) for v in eliminate(s+2,t+r)[1]]
    require(rank(list(b)+boundary_images)==len(b),"cap fails on boundaries")
    return rank(list(b)+z)-len(b)


def check_cellular():
    # Order columns by increasing cell degree, and pivot on the highest row.
    # A pivot in cell j-r of a column in cell j accounts for one rank of d_r.
    expected = {
        0: {(1,9):5, (2,9):1, (4,9):1, (8,9):1},
        1: {(1,1):1, (1,5):3, (1,8):1, (2,7):1},
        2: {(1,4):1, (1,7):1, (2,5):1},
    }
    for s in (0,1,2):
        pivots = {}
        ranks = Counter()
        for z in sorted(M.basis(9-s,s),key=lambda z:(M.cells[z[0]],z)):
            j = M.cells[z[0]]
            col = {(M.cells[x],x,w) for x,w in M.d([z])}
            while col:
                a = max(col)
                if a not in pivots:
                    pivots[a] = col
                    if j != a[0]:
                        ranks[j-a[0],j] += 1
                    break
                col ^= pivots[a]
        require(ranks==expected[s],"cellular ranks",s,ranks)
        print("  s =",s,": ranks by (r, source cell j) for r > 0",dict(sorted(ranks.items())))


def check_bar():
    products=0
    print("Figure 2. Lambda and bar values checked separately for each entry.")
    print("A dash indicates that the target is outside the window.")
    print("stem  s  dim  rank_h0 rank_h1 rank_h2")
    for s,k in product(range(4),range(11)):
        t=k+s
        cycles,_=eliminate(s,t)
        _,bd=eliminate(s+1,t)
        require(all(evaluate(bar_d(s,t),x)==0 for x in bd),"d^2",k,s)
        require(len(cycles)-len(bd)==len(M.ext(k,s)),"bar vs lambda",k,s)
        ranks = ["-"]*3
        for j in range(3):
            b=2**j-1
            if s==3 or k+b>10:
                continue
            lam_rank=M.rank(k+b,s+1,[lam.multiply(v,j) for v in M.ext(k,s)])
            require(cap(s,t,j)==lam_rank,"cap rank",s,k,j)
            ranks[j] = str(lam_rank)
            products+=1
        print(f"{k+96:4}  {s}  {len(cycles)-len(bd):3}  "+" ".join(f"{r:>7}" for r in ranks))
    print("Bar vs lambda: 44 dimensions and",products,"multiplication ranks agree.")
    q=('Q','o0',1)
    z=0
    for w in (((4,),(4,)), ((3,),(4,1)), ((2,),(4,2))):
        z^=1<<index(2,9)[w,q]
    require(evaluate(bar_d(2,9),z)==0,"cycle")
    b=eliminate(3,9)[1]
    require(rank(list(b)+[z])==len(b)+1,"bar class")
    print("Bar cycle survives modulo boundaries. At internal degree 105:")
    for s in (1,2,3):
        print("  s =",s,": normalized bar dimension",len(bar(s,9)),
              "rank out", len(eliminate(s,9)[1]))
    for s in (1,2):
        k=9-s
        pivots={}
        sizes=[]
        for i in range(9):
            for x,w in M.basis(k,s):
                if M.cells[x]==i:
                    lam.insert(pivots,M.d([(x,w)]))
            sizes.append(len(pivots))
        print("  Lambda differential from filtration",s,"cumulative ranks",sizes)
    check_cellular()
    print("These checks do not determine an Adams differential.")


if __name__=="__main__":
    check_words()
    check_bar()

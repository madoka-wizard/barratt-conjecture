#!/usr/bin/env python3
"""Mod 2 Adams E2 and right h_i action for the Adams charts in the Barratt paper.
Run charts.py --help. Python 3.9+, no external packages.
The differentials in the paper require geometric input.
"""
import argparse
import csv
import hashlib
from pathlib import Path
from functools import cache
from math import comb

SCRIPT_DIR = Path(__file__).resolve().parent
PAPER_DIR = SCRIPT_DIR.parent / "paper"


def check(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def odd(n, j):
    return 0 <= j <= n and comb(n, j) % 2


# A term is (homology cell, tuple of lambda indices).
# Polynomials and vectors are supports. Addition is symmetric difference.
@cache
def normalize(word):
    for i, (a, b) in enumerate(zip(word, word[1:])):
        if b <= 2*a:
            continue
        m = b - 2*a - 1
        out = set()
        for j in range((m+1)//2):
            if odd(m-j-1, j):
                pair = (a+m-j, 2*a+1+j)
                out ^= normalize(word[:i] + pair + word[i+2:])
        return frozenset(out)
    return frozenset([word])


@cache
def d_lambda(word):
    out = set()
    for i, a in enumerate(word):
        for j in range(a//2):
            if odd(a-j-1, j+1):
                out ^= normalize(word[:i] + (a-j-1, j) + word[i+1:])
    return frozenset(out)


def admissible(n, s, limit):
    if s == 0:
        if n == 0:
            yield ()
        return
    if s == 1:
        if 0 <= n <= limit:
            yield (n,)
        return
    for i in range(min(n, limit)+1):
        for rest in admissible(n-i, s-1, 2*i):
            yield (i,) + rest


def insert(pivots, v):
    """Add v to an echelon basis. Return whether the rank increased."""
    v = set(v)
    while v:
        a = max(v)
        if a not in pivots:
            pivots[a] = v
            return True
        v ^= pivots[a]
    return False


class Module:
    def __init__(self, name, cells, arrows):
        # arrows: (a,b) when Sq^(deg(b)-deg(a)) a contains b in cohomology.
        self.name = name
        self.cells = cells
        self.lower = {b: [] for b in cells}
        for a, b in arrows:
            r = cells[b] - cells[a]
            check(r > 0, name, a, b)
            self.lower[b].append((a, r))

    def sq(self, j, v):
        """Apply Sq^j in cohomology."""
        if j == 0:
            return set(v)
        return {b for b, edges in self.lower.items()
                if sum(r == j and a in v for a, r in edges) % 2}

    def check_adem(self):
        for x, degree in self.cells.items():
            n = max(self.cells.values()) - degree
            for b in range(1, n):
                for a in range(1, min(2*b, n-b+1)):
                    residue = self.sq(a, self.sq(b, [x]))
                    for j in range(a//2 + 1):
                        if odd(b-j-1, a-2*j):
                            residue ^= self.sq(a+b-j, self.sq(j, [x]))
                    check(not residue, 'Adem', self.name, x, a, b)

    def basis(self, k, s):
        if s >= 0:
            for a, degree in self.cells.items():
                for word in admissible(k-degree, s, k-degree):
                    yield a, word

    def d(self, vec):
        out = set()
        for a, word in vec:
            out.symmetric_difference_update((a, w) for w in d_lambda(word))
            for b, r in self.lower[a]:
                out.symmetric_difference_update(
                    (b, w) for w in normalize((r-1,) + word))
        return out

    @cache
    def boundaries(self, k, s):
        pivots = {}
        for term in self.basis(k+1, s-1):
            v = self.d([term])
            check(not self.d(v), 'd^2', self.name, term)
            insert(pivots, v)
        return pivots

    @cache
    def ext(self, k, s):
        """Return cocycles representing a basis modulo boundaries."""
        pivots = {}
        span = self.boundaries(k, s).copy()
        result = []
        for term in self.basis(k, s):
            v, preimage = self.d([term]), {term}
            while v:
                a = max(v)
                if a not in pivots:
                    pivots[a] = v, preimage
                    break
                v ^= pivots[a][0]
                preimage ^= pivots[a][1]
            if not v and insert(span, preimage):
                result.append(preimage)
        return result

    def dims(self, k):
        return tuple(len(self.ext(k, s)) for s in range(4))

    def rank(self, k, s, vectors):
        pivots = self.boundaries(k, s).copy()
        for v in vectors:
            check(all(self.cells[a]+sum(w) == k and len(w) == s
                      for a, w in v), 'bidegree', self.name, k, s)
            check(not self.d(v), 'not a cocycle', self.name, k, s, v)
            insert(pivots, v)
        return len(pivots) - len(self.boundaries(k, s))


S = Module("S", {"o": 0}, [])


def square(name, X, limit, m=48):
    """Desuspend D_2(Sigma^m X) by 2m. Cells in homology:
    Q(x,r) represents Q^(m+r) x, P(x,y) the product for distinct letters.
    Nishida and Cartan; discard cells above the internal-degree bound."""
    cells, arrows = {}, []
    def prod(x,y):
        if x==y:
            return ("Q",x,X.cells[x])
        return ("P",min(x,y),max(x,y))
    for x,dx in X.cells.items():
        for r in range(dx,limit-dx+1):
            cells[("Q",x,r)] = dx+r
        for y,dy in X.cells.items():
            if x<y and dx+dy<=limit:
                cells[prod(x,y)] = dx+dy
    J = {x:[(x,0)] + X.lower[x] for x in X.cells}
    for b,d in cells.items():
        typ,x,y = b
        if typ == "Q":
            for j in range(1,d+1):
                for a,i in J[x]:
                    r = y-j+i
                    if odd(m+y-j,j-2*i) and r>=X.cells[a]:
                        arrows.append((("Q",a,r),b))
        else:
            for a,i in J[x]:
                for z,j in J[y]:
                    if i+j:
                        arrows.append((prod(a,z),b))
    # Symmetric difference in case different Cartan terms coincide.
    edges = set()
    for e in arrows:
        edges ^= {e}
    M = Module(name,cells,sorted(edges))
    M.check_adem()
    return M

def make_U():
    # o: bottom. l,r: the two C coordinates. t: the top C^2 cell.
    # Appending 1 uses the upper D = S/4 cell.
    base = {"o":0, "l":4, "r":4, "t":8}
    arrows = [("o","l"),("o","r"),("l","t"),("r","t"),("o","t")]
    cells = {x+str(i):d+i for x,d in base.items() for i in [0,1]}
    return Module("U", cells, [(x+i,y+i) for x,y in arrows for i in "01"])

def make_reduced():
    X = make_U()
    # Tensor with S/2 replaces the trivial two-cell Steenrod action by Sq^1.
    for a in ('o','l','r','t'):
        X.lower[a+'1'].append((a+'0',1))
    for a in ('l','r'):
        X.lower[a+'1'].append(('o0',5))
        X.lower['t1'].append((a+'0',5))
    X.lower['t1'].append(('o0',9))
    X.check_adem()
    return X

def multiply(v, j):
    result = set()
    for x,w in v:
        result.symmetric_difference_update((x,t) for t in normalize(w+(2**j-1,)))
    return result


def coordinates(M, k, s, v):
    check(not M.d(v), M.name, k, s, v)
    basis = M.ext(k,s)
    for mask in range(1 << len(basis)):
        subset = tuple(i for i in range(len(basis)) if mask >> i & 1)
        w = set(v)
        for i in subset:
            w ^= basis[i]
        if not insert(M.boundaries(k,s).copy(), w):
            return subset
    raise ArithmeticError((M.name,k,s,v))


def sphere_window(ranks,products):
    # Baer (n, s, f) = dimension of sphere, stem, Adams filtration.
    for p in (ranks,products):
        print(p.name,hashlib.sha256(p.read_bytes()).hexdigest())
    dims, actions = {}, {}
    with ranks.open(encoding="utf-8-sig",newline="") as stream:
        for a in csv.DictReader(stream):
            n,k,s,d = (int(a[i]) for i in ("n","s","f","dimension"))
            if n==64 and 40<=k<=55 and s<=8:
                dims[k,s] = d
    def parse(t):
        n,k,s,*i = map(int,t.split("_"))
        check(n==64)
        return (k,s,i[0] if i else 0)
    with products.open(encoding="utf-8-sig",newline="") as stream:
        for a in csv.DictReader(stream):
            if not a["factor1"].startswith("64_"):
                continue
            k,s,i = parse(a["factor1"])
            if not (40<=k<=55 and s<8):
                continue
            for b in (0,1,3):
                if k+b<=55 and a["factor2"]==f"{64+k}_{b}_1":
                    actions[k,s,i,b] = set(map(parse,a["result"].split(" + ")))
    # Use e0, e0+e1 at (48,7), so that all nonzero products are singletons.
    edges = []
    for (k,s),d in sorted(dims.items()):
        for i in range(d):
            for b in [0,1,3]:
                v = actions.get((k,s,i,b),set()).copy()
                if (k,s,i)==(48,7,1):
                    v ^= actions.get((48,7,0,b),set())
                if (48,7,1) in v:
                    v ^= {(48,7,0)}
                check(len(v)<=1,v)
                for z in v:
                    check(z[:2]==(k+b,s+1) and z[2]<dims[z[:2]])
                    edges.append([k,s,i,*z])
    return {"ranks":[[k,s,d] for (k,s),d in sorted(dims.items())],"products":edges}


def sphere_data(args):
    import json
    path = SCRIPT_DIR / "sphere.json"
    if args.rank and args.products:
        data = sphere_window(args.rank,args.products)
        if path.exists():
            check(data==json.loads(path.read_text()),"Input data differ")
        else:
            path.write_bytes((json.dumps(data, separators=(",",":"))+"\n").encode("ascii"))
    else:
        check(not (args.rank or args.products),"Use --rank and --products together")
        data = json.loads(path.read_text())
    dims = {(k,s):d for k,s,d in data["ranks"]}
    for k in range(40,56):
        check(S.dims(k)==tuple(dims.get((k,s),0) for s in range(4)),k)
    check(S.rank(45,3,[{('o',(15,15,15))}])==1)
    check(all((k,s) not in dims for k in range(46,56) for s in range(4)))
    print("S: low rows agree in 64 bidegrees. h4^3 is nonzero. Gap checked.")
    return dims,data["products"]


def square_data():
    K = square("D2U",make_reduced(),15)
    x = ('P','o0','t0')
    v = ('P','l0','r0')
    l = ('Q','l0',4)
    r = ('Q','r0',4)
    prim = [{(x,()),(v,())},{(l,()),(r,())}]
    check(set(z for z,d in K.cells.items() if d==8)==
          {x,v,l,r,('Q','o1',7),('Q','o0',8)})
    check(K.ext(8,0)==prim)
    print("H104(D2 U) has rank 6. Ext(0,104) = <ut+lr, l^2+r^2>.")
    a = ('Q','o0',1)
    target = {(a,(3,3))}
    check(K.ext(1,0)==[{(a,())}])
    check(K.ext(4,1)==[multiply({(a,())},2)])
    check(multiply(K.ext(4,1)[0],2)==target)
    check(K.ext(7,2)[0]==target and K.rank(7,2,[target])==1)
    check(len(K.ext(7,2))==6)
    # A linear functional on admissible monomials in stem 103, filtration 2.
    # It is one on the target, and zero on every boundary.
    test = {(a,(3,3)),(a,(4,2)),(('Q','o1',2),(3,1))}
    nonempty = {}
    basis = list(K.basis(8,1))
    for z in basis:
        hits = test & K.d([z])
        check(len(hits)%2==0,"certificate",z)
        if hits:
            nonempty[z]=hits
    check(nonempty=={
        (('Q','o0',2),(6,)):{(a,(3,3)),(a,(4,2))},
        (('Q','o1',2),(5,)):{(a,(3,3)),(('Q','o1',2),(3,1))}})
    print("Checked the three coefficients on all",len(basis),"incoming monomials.")
    print("Ext(2,105) has rank 6. The target (Q^49 u) h2^2 is nonzero.")
    # A second check in dual Steenrod notation: the right entries in the
    # bar cycle [4|4]+[3|4 1]+[2|4 2] vanish on the class dual to a.
    check(K.sq(1,[a])=={('Q','o0',2)})
    check(K.sq(2,[a])=={('Q','o1',2)})
    check(all(not K.sq(4,K.sq(r,[a])) for r in (0,1,2)))
    print("Dual bar-cycle check passed.")
    dims, edges = {}, []
    for k in range(11):
        for s in range(4):
            basis = K.ext(k,s)
            if basis:
                dims[k,s] = len(basis)
            for i,v in enumerate(basis):
                for j,b in enumerate((0,1,3)):
                    if k+b<=10 and s<3:
                        dest = coordinates(K,k+b,s+1,multiply(v,j))
                        if (j==2 and (k,s) not in ((1,0),(4,1))) or (k,s)==(6,1):
                            continue
                        if len(dest)==1:
                            edges.append((k,s,i,k+b,s+1,dest[0]))
    return dims,edges,set()


def draw(name, dims, edges, extra):
    sphere = name=="sphere"
    first,last,height = (40,55,8) if sphere else (0,10,3)
    scale = "5.75mm" if sphere else "11.1mm"
    yscale = "4.6mm" if sphere else "8.9mm"
    pos = {}
    out = [r"\begin{tikzpicture}[x="+scale+",y="+yscale+r",font=\scriptsize,"+
           r"every node/.style={inner sep=.65pt},line cap=round]"]
    w = out.append
    left,right = first-.5,last+.5
    bottom,top = -.5,height+.5
    for k in range(first,last+1):
        w(fr"\draw[black!18,line width=.27pt] ({k},{bottom})--({k},{top});")
        w(fr"\node[below=1.6pt] at ({k},{bottom}) {{$" + str(k if sphere else k+96) + "$};")
    for s in range(height+1):
        w(fr"\draw[black!18,line width=.27pt] ({left},{s})--({right},{s});")
        w(fr"\node[left=2.4pt] at ({left},{s}) {{$" + str(s) + "$};")
    w(fr"\draw[black!65,line width=.42pt] ({left},{bottom}) rectangle ({right},{top});")
    w(fr"\node[above=1pt] at ({left-.32},{top}) {{$s$}};")
    w(fr"\node[right=2pt] at ({right},{bottom-.29}) {{$t-s$}};")
    if sphere:
        w(r"\draw[black!49,densely dashed,line width=.46pt] (45.5,-.35) rectangle (55.35,3.5);")
    for (k,s),d in sorted(dims.items()):
        for i in range(d):
            x = k+(i-(d-1)/2)*(.32 if sphere else (.27 if d<4 else .163))
            pos[k,s,i] = f"({x:g},{s})"
    for k,s,i,t,r,j in edges:
        w(fr"\draw[line width=.5pt] {pos[k,s,i]}--{pos[t,r,j]};")
    for a,z in pos.items():
        w((r"\draw[fill=white,line width=.62pt] " if a in extra else r"\fill ")
          +z+" circle ("+("1.83" if a in extra else ("1.63" if sphere else "1.73"))+"pt);")
    if sphere:
        w(r"\node[below left=1.3pt,fill=white] at (45,3) {$h_4^3$};")
    else:
        w(r"\draw[diff,line width=.9pt,-{Stealth[length=4.6pt,width=4pt]},"
          r"preaction={draw=white,line width=2.3pt,-},shorten <=2.5pt,shorten >=2.4pt] "
          +pos[8,0,0]+"--"+pos[7,2,0]+";")
        w(r"\node[text=diff,fill=white] at (7.5,1.08) {$d_2$};")
        w(r"\node[above left=2.3pt,fill=white] at "+pos[7,2,0]+r" {$ah_2^2$};")
        w(r"\node[above=2pt,fill=white] at (4,1) {$ah_2$};")
        w(r"\node[above left=1pt,fill=white] at (1,0) {$a$};")
        w(r"\node[left=4pt,fill=white] at "+pos[8,0,0]+r" {$\xi$};")
        w(r"\node[right=4pt,fill=white] at "+pos[8,0,1]+r" {$\zeta$};")
    w(r"\end{tikzpicture}")
    (PAPER_DIR / f"{name}-chart.tex").write_bytes(("\n".join(out)+"\n").encode("ascii"))
    print(f"{name}: {len(pos)} classes, {len(edges)} product lines.")




def check_shifts():
    """Sufficient algebraic checks, not a homotopy minimality claim.
    For X=P^k(4) smash HP^2, n=2k+5, m=n+1, N=2n+8.
    L is W without its top cell, with the shift n removed.
    The skeleton in Lemma 2 has module W + Sigma L (with the shifts)
    because the Moore spectrum S/8 has trivial mod-two Steenrod action.
    """
    W0 = make_U()
    L = make_U()
    del L.cells["t1"], L.lower["t1"]
    L.check_adem()
    print("Moore dimension k, homotopy degree N, low E2 ranks for the skeleton,")
    print("and rank of (Q^(m+1) u) h2^2 in the reduced extended square.")
    good = []
    for k in range(2,22):
        n = 2*k+5
        m,N = n+1,2*n+8
        dims = tuple(a+b for a,b in zip(W0.dims(n+8),L.dims(n+7)))
        Z = square("D2U",make_reduced(),10,m)
        h = Z.rank(7,2,[{(("Q","o0",1),(3,3))}])
        print(f"{k:2}  {N:3}   {dims}   {h}")
        if not any(dims) and h:
            good.append(k)
    check(good==[21])
    print("First k passing these tests in 2..21: 21.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rank",type=Path,help="Baer's rank.csv")
    parser.add_argument("--products",type=Path,help="Baer's compositions.csv")
    parser.add_argument("--shifts",action="store_true",help="compare lower Moore dimensions")
    args = parser.parse_args()
    draw("sphere",*sphere_data(args),set())
    draw("square",*square_data())
    print("The Adams d2 is proved geometrically in the text.")
    if args.shifts:
        check_shifts()


if __name__=="__main__":
    main()

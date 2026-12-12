import Std

/-! Compact binary certificates for a short free resolution.
All numbers in the input tables are checked by reduction. The algorithm
uses blocks of 256 bits for the homogeneous Steenrod algebra. -/

namespace Barratt.Steen

def every : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k+1, f => f k && every k f

def addIf : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k+1, f => (f k) ^^^ addIf k f

def slice (w v i : Nat) := (v >>> (i*w)) % 2^w

/-- Apply a linear transformation to the selected columns in an interval
of length 2^n, skipping empty halves. -/
def applyBits : Nat → Nat → Nat → (Nat → Nat) → Nat
  | 0, b, v, f => if v = 0 then 0 else f b
  | k+1, b, v, f =>
    if v = 0 then 0 else
    let m := 2^k
    (applyBits k b (v % 2^m) f) ^^^ (applyBits k (b+m) (v >>> m) f)

def oddBin (n k : Nat) : Bool := (n &&& k) == k

structure Book where
  limits : Nat → Nat
  rows : Nat → Nat → Nat
  heads : Nat → Nat

namespace Book

def lim (b : Book) (d a : Nat) := slice 8 (b.limits d) a
def dim (b : Book) (d : Nat) := b.lim d d
def cut (b : Book) (d a : Nat) := b.lim d (min a d)
def col (b : Book) (d a i : Nat) :=
  if a = 0 then 2^i else slice 256 (b.rows d a) i
def decode (b : Book) (d i : Nat) := slice 16 (b.heads d) i
def verifyHeads (b : Book) (t : Nat) : Bool :=
  every t fun a₀ =>
    let a := a₀+1
    let d := t-a
    every (b.cut d (a/2)) fun j => b.decode t (b.lim t a₀ + j) == a + 64*j

def action (b : Book) (d a v : Nat) := applyBits 8 0 v (b.col d a)

def verifyDim (b : Book) (t : Nat) : Bool :=
  b.lim t 0 == (if t = 0 then 1 else 0) &&
  every t (fun j => b.lim t (j+1) == b.lim t j + b.cut (t-(j+1)) ((j+1)/2))

def reduction (b : Book) (a c m j : Nat) :=
  addIf (a/2+1) fun s =>
    if oddBin (c-1-s) (a-2*s) then
      b.action (m+s) (a+c-s) (b.col m s j)
    else 0

def test (b : Book) (a c m j : Nat) : Bool :=
  let d := m+c
  let i := b.lim d (c-1)+j
  let v := b.col d a i
  v < 2 ^ b.dim (d+a) &&
    v == (if a < 2*c then b.reduction a c m j else 2 ^ (b.lim (d+a) (a-1)+i))

def verifyOp (b : Book) (t : Nat) : Bool :=
  every t fun a₀ =>
    let a := a₀+1
    let d := t-a
    if d = 0 then b.col 0 a 0 == 2 ^ b.lim a (a-1)
    else every d fun c₀ =>
      let c := c₀+1
      let m := d-c
      every (b.cut m (c/2)) fun j => b.test a c m j

end Book

/-- Degrees of generators and their boundaries as vectors of bits. -/
abbrev Frame := List (Nat × Nat)

def width (b : Book) (t g : Nat) := if g ≤ t then b.dim (t-g) else 0

def size (b : Book) (t : Nat) : Frame → Nat
  | [] => 0
  | g::l => width b t g.1 + size b t l

def act (b : Book) (t a v : Nat) : Frame → Nat
  | [] => 0
  | g::l =>
    let w := width b t g.1
    let u := width b (t+a) g.1
    (b.action (t-g.1) a (v % 2^w)) ^^^ ((act b t a (v >>> w) l) <<< u)

structure Pivots where
  src : Frame
  gen : Frame
  step : Nat → Nat → Nat
  pivot : Nat → Nat → Nat

/-- Read a generator of specified degree. Invalid requests return zero. -/
def entry (l : Frame) (t i : Nat) :=
  let g := l[i]?.getD (0,0)
  if g.1 = t then g.2 else 0

def combine (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, v => (f (v%2048)) ^^^ combine f k (v >>> 11)

namespace Pivots

def seed (p : Pivots) (b : Book) (t a i : Nat) :=
  if a = 0 then entry p.gen t i
  else if a ≤ t && i < size b (t-a) p.src then act b (t-a) a (p.pivot (t-a) i) p.src
  else 0

def check (p : Pivots) (b : Book) (t i : Nat) : Bool :=
  let v := p.pivot t i
  let c := p.step t i
  let r := c >>> 25
  let n := (c >>> 17) % 256
  let g := p.seed b t (c%64) ((c >>> 6)%2048)
  v == 0 || (v >>> i == 1 &&
    every n (fun k => i < slice 11 r k && slice 11 r k < size b t p.src) &&
    v == (g ^^^ combine (p.pivot t) n r))

def count (p : Pivots) (t : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => count p t i + if p.pivot t i = 0 then 0 else 1

def rank (p : Pivots) (b : Book) (t : Nat) := p.count t (size b t p.src)
def verify (p : Pivots) (b : Book) (t : Nat) := every (size b t p.src) (p.check b t)

end Pivots

/-- Action of the i-th admissible word on the given generator. -/
def applyWord (b : Book) (l : Frame) (g v : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => v
  | k+1, d, i =>
    if d = 0 then v else
    let code := b.decode d i
    let a := code%64
    act b (g+(d-a)) a (applyWord b l g v k (d-a) (code/64)) l

def boundary (b : Book) (l : Frame) (t v : Nat) : Frame → Nat
  | [] => 0
  | g::gs =>
    let w := width b t g.1
    let d := t-g.1
    applyBits 8 0 (v % 2^w) (applyWord b l g.1 g.2 d d) ^^^
      boundary b l t (v >>> w) gs

def goodFrame (b : Book) (l : Frame) (t : Nat) (g : Nat × Nat) :=
  decide (g.1 ≤ t) && decide (g.2 < 2 ^ size b g.1 l)

def chain (b : Book) (l f : Frame) (g : Nat × Nat) :=
  boundary b l g.1 g.2 f == 0

end Barratt.Steen

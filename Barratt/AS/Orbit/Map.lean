import Barratt.Hit.Four
import Barratt.AS.Coordinate

/-! Three projective coordinates and the remaining factors of the
ordered test. There are exactly three candidate cells four degrees
above the bottom. Restricting every line to its bottom leaves no
cell in the preceding degree. -/
noncomputable section
namespace Barratt.AS.Orbit
open UpperSlot
attribute [local instance] Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2 circle_compact circle_t2
  four_compact four_t2 HP2_compact HP2_t2 Moore2_compact Moore2_t2 upper_compact upper_t2

abbrev First := (S1.susp 1).susp 18
abbrev Second := Moore2.susp 18
abbrev Last := (Moore2.smash U).susp 18
abbrev Rest := (First.smash Second).smash (First.smash Last)
abbrev Triple (D A B C : Based) := ((D.smash A).smash B).smash C
abbrev Space := Triple Rest HP2 HP2 HP2
abbrev Target := Space.susp 4
abbrev Face := (Rest.smash CellMap.S4).smash CellMap.S4
abbrev Axis := Face.smash HP2
abbrev CellsTop := Face.smash U

theorem rest_compact : CompactSpace Rest.carrier := inferInstance
theorem rest_t2 : T2Space Rest.carrier := inferInstance
attribute [local instance] rest_compact rest_t2
theorem space_compact : CompactSpace Space.carrier := inferInstance
theorem space_t2 : T2Space Space.carrier := inferInstance
attribute [local instance] space_compact space_t2

def remaining := ((circle_cells.susp 1).susp 18).smash (moore_cells.susp 18)
def remaining' := ((circle_cells.susp 1).susp 18).smash ((moore_cells.smash upper_cells).susp 18)
def restCells := remaining.smash remaining'

theorem size : Count Target 106 3 := by
  let c := (((restCells.smash plane_cells).smash plane_cells).smash plane_cells).susp 4
  exact c.sizes 106

theorem face_zero : Vanishes (Face.smash CellMap.S4).carrier F₂ 101 := by
  let c := ((restCells.smash line_cells).smash line_cells).smash line_cells
  exact (show Count (Face.smash CellMap.S4) 101 0 from c.sizes 101).vanishes

end Barratt.AS.Orbit

end

/-! The three upper-slot classes form a cyclic orbit over either
coefficient ring. The cyclic change affects only projective factors. -/
noncomputable section
namespace Barratt.AS.Orbit
open UpperSlot
attribute [local instance] Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2 circle_compact circle_t2 four_compact four_t2
  HP2_compact HP2_t2 Moore2_compact Moore2_t2 upper_compact upper_t2 rest_compact rest_t2
  space_compact space_t2 Y_compact Y_t2 top_compact top_t2 based_nonempty

open Based

structure Data (R : Type) [Ring R] where
  r : Red Rest R 86
  h : Red HP2 R 4
  z : Red U R 8

def rotate : Space.Map Space :=
  thenMap (tensorMap (turn Rest HP2 HP2) (copy HP2)) (turn (Rest.smash HP2) HP2 HP2)

def cycle : Target.Map Target := suspMap rotate 4

namespace Data
variable {R : Type} [CommRing R] (s : Data R)

def t := Red.pre p s.z

def word {n m k : ℕ} (a : Red HP2 R n) (b : Red HP2 R m) (c : Red HP2 R k) :=
  ((s.r.smash a).smash b).smash c

def triple {n m k : ℕ} (a : Red HP2 R n) (b : Red HP2 R m) (c : Red HP2 R k) :=
  (s.word a b c).susp 4

def low : Red Target R 102 := s.triple s.h s.h s.h
def left : Red Target R 106 := s.triple s.t s.h s.h
def middle : Red Target R 106 := s.triple s.h s.t s.h
def right : Red Target R 106 := s.triple s.h s.h s.t
def sum := s.left.co + (s.middle.co + s.right.co)

theorem rotates {n m k : ℕ} (a : Red HP2 R n) (b : Red HP2 R m) (c : Red HP2 R k)
    (e : n%2 = 0) (f : 0 < m) (g : 0 < k) :
    Carries cycle (s.triple a b c) (s.triple b c a) :=
  (((carries_turn s.r a b e f).smash (Carries.self c)).trans
    (carries_turn _ a c e g)).susp 4

theorem cycle_left : back cycle.f (value s.left.co) = value s.middle.co :=
  (s.rotates s.h s.t s.h rfl (by decide) (by decide)).back_eq

theorem cycle_middle : back cycle.f (value s.middle.co) = value s.right.co :=
  (s.rotates s.h s.h s.t rfl (by decide) (by decide)).back_eq

theorem cycle_right : back cycle.f (value s.right.co) = value s.left.co :=
  (s.rotates s.t s.h s.h rfl (by decide) (by decide)).back_eq

theorem cycle_sum : back cycle.f (value s.sum) = value s.sum := by
  simp only [sum,map_add,s.cycle_left,s.cycle_middle,s.cycle_right]; abel

end Data

def ofLetters {R : Type} [CommRing R] (l : Letters R) : Data R where
  r := ((l.i.sus.susp 18).smash (l.j.susp 18)).smash
    ((l.i.sus.susp 18).smash ((l.j.smash l.p).susp 18))
  h := l.h
  z := l.p

structure Good {R : Type} [CommRing R] (s : Data R) : Prop where
  rest : Strong s.r.co
  line : Strong (pull CellMap.low.f s.h.co)
  top : Strong s.z.co

theorem ofLetters_good {R : Type} [CommRing R] (l : Letters R) : Good (ofLetters l) := by
  have hi := l.i.sus.susp_strong (l.i.sus_strong l.loop) 18
  have hj : Strong l.j.co := Strong.of_pull l.loop bottom.f.continuous l.j.closed
  have hz : Strong l.p.co := Strong.of_pull l.high CellMap.high.f.continuous l.p.closed
  exact ⟨Red.smash_strong _ _ (Red.smash_strong _ _ hi (l.j.susp_strong hj 18))
    (Red.smash_strong _ _ hi (Red.susp_strong _ (Red.smash_strong _ _ hj hz) 18)),
    l.low,hz⟩

end Barratt.AS.Orbit

end

/-! The quotient of the ordered test that retains exactly the
letters occurring in the three terms of the edge. -/
noncomputable section
namespace Barratt.AS.Orbit
open UpperSlot
attribute [local instance] Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2 circle_compact circle_t2 four_compact four_t2
  HP2_compact HP2_t2 Moore2_compact Moore2_t2 upper_compact upper_t2 rest_compact rest_t2
  space_compact space_t2 Y_compact Y_t2 top_compact top_t2 based_nonempty

open Based Hit

abbrev LeftRest := First.smash Second
abbrev RightRest := First.smash Last

def frontMap : (TopA.smash Y).Map ((LeftRest.smash HP2).smash HP2) :=
  thenMap (tensorMap (Arrange.push S1.sus HP2 18).map (Arrange.push Moore2 HP2 18).map)
    (gather First HP2 Second HP2)

def lastMap : Y.Map Last := suspMap (tensorMap (copy Moore2) p) 18

def rearMap : (Y.smash Y).Map (RightRest.smash HP2) :=
  thenMap (tensorMap (thenMap q (Arrange.push S1.sus HP2 18).map) lastMap)
    (turn First HP2 Last)

def groupMap : Root.Map Space :=
  thenMap (tensorMap frontMap rearMap)
    (thenMap (gather (LeftRest.smash HP2) HP2 RightRest HP2)
      (tensorMap (tensorMap (turn LeftRest HP2 RightRest) (copy HP2)) (copy HP2)))

def organize : (Root.susp 4).Map Target := suspMap groupMap 4

variable {R : Type} [CommRing R] (l : Letters R)

def start := (l.i.sus.susp 18).smash (l.j.susp 18)
def finish := (l.i.sus.susp 18).smash ((l.j.smash l.p).susp 18)
def topLetter {n : ℕ} (a : Red HP2 R n) : Red TopA R (2+n+18) :=
  (l.i.sus.smash a).susp 18

theorem front_read {n m : ℕ} (a : Red HP2 R n) (b : Red HP2 R m) (e : n%2 = 0) :
    Carries frontMap ((topLetter l a).smash ((l.j.smash b).susp 18))
      (((start l).smash a).smash b) :=
  ((carries_push l.i.sus a 18).smash (carries_push l.j b 18)).trans
    (carries_gather _ a _ b e (by decide))

theorem rear_read {k : ℕ} (c : Red HP2 R k) (e : k%2 = 0) :
    Carries rearMap ((Red.pre q (topLetter l c)).smash l.c) ((finish l).smash c) := by
  have t : Carries lastMap l.c ((l.j.smash l.p).susp 18) :=
    ((Carries.self l.j).smash (Carries.pre p l.p)).susp 18
  exact (((Carries.pre q (topLetter l c)).trans (carries_push l.i.sus c 18)).smash t).trans
    (carries_turn _ c _ e (by decide))

theorem reads {n m k : ℕ} (a : Red HP2 R n) (b : Red HP2 R m) (c : Red HP2 R k)
    (e : n%2 = 0) (f : m%2 = 0) (g : k%2 = 0) :
    Carries organize ((((topLetter l a).smash ((l.j.smash b).susp 18)).smash
      ((Red.pre q (topLetter l c)).smash l.c)).susp 4) ((ofLetters l).triple a b c) := by
  have r := (front_read l a b e).smash (rear_read l c g)
  have h := carries_gather ((start l).smash a) b (finish l) c f (by decide)
  have v := ((carries_turn (start l) a (finish l) e (by decide)).smash
    (Carries.self b)).smash (Carries.self c)
  exact (r.trans (h.trans v)).susp 4

theorem read_left : Carries organize (l.cabd.susp 4) (ofLetters l).left :=
  reads l (ofLetters l).t l.h l.h rfl rfl rfl
theorem read_middle : Carries organize (l.ccbb.susp 4) (ofLetters l).middle :=
  reads l l.h (ofLetters l).t l.h rfl rfl rfl
theorem read_right : Carries organize (l.cadb.susp 4) (ofLetters l).right :=
  reads l l.h l.h (ofLetters l).t rfl rfl rfl

end Barratt.AS.Orbit

end

import Barratt.Sym.Cech.Test

/-! The suspension map on cochains of the pointed loop object and its lift to paths. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T : Obj} {x y : Op S} {n i : ℕ}

def flow (x : Op S) := rest (loopIn S) (trace x)
def rise (x : Op S) := rest (pathIn S) (insert x)

theorem flow_def (x : Op S) : flow x = rest (inside S) (rise x) := rfl
@[simp] theorem flow_zero : flow (0 : Op S) = 0 := by rw [flow,trace_zero,rest_zero]
theorem flow_add (x y : Op S) : flow (x+y) = flow x + flow y := by
  rw [flow,trace_add,rest_add]; rfl

theorem Degree.flow (h : Degree (n+1) x) : Degree n (Sym.flow x) := h.trace.rest _
theorem Reduced.flow (h : Reduced x) : Reduced (Sym.flow x) := h.trace.rest _
theorem Cycle.flow (h : Cycle (n+1) x) : Cycle n (Sym.flow x) := h.trace.rest _
theorem Reduced.flow_diff (h : Reduced x) : Sym.flow (Sym.diff x) = Sym.diff (Sym.flow x) := by
  rw [Sym.flow,h.trace_diff,rest_diff]; rfl

theorem flow_cup (h : Degree (n+1) x) (g : Reduced y) : flow (mult 0 x y) = 0 := by
  rw [flow,trace_cup h g,rest_zero]

theorem flow_square (h : Degree (n+1) x) (g : Reduced x) (i : ℕ) :
    flow (square (n+1) i x) = square n i (flow x) := by
  rw [flow,trace_square h g,rest_square]; rfl

theorem flow_mult (g : Reduced y) (i : ℕ) :
    flow (mult (i+1) x y) = mult i (flow y) (flow x) := by
  rw [flow,trace_mult g,rest_mult]; rfl

theorem flow_rest (f : Map T S) (x : Op S) :
    flow (rest f x) = rest (loopOver f) (flow x) := by
  apply op_ext
  intro X z
  simp only [flow,eval_rest,eval_trace]
  rfl

theorem Degree.rise (h : Degree (n+1) x) : Degree n (Sym.rise x) := h.insert.rest _
theorem Reduced.rise (h : Reduced x) : Reduced (Sym.rise x) := h.insert.rest _

theorem rise_add (x y : Op S) : rise (x+y) = rise x + rise y := by
  apply op_ext; intro X z
  simp only [rise,eval_rest,eval_insert,eval_add]
  rfl

@[simp] theorem rise_zero : rise (0 : Op S) = 0 := by rw [rise,insert_zero,rest_zero]

theorem homotopy_rise (x : Op S) : diff (rise x) + rise (diff x) = rest (endPt S) x := by
  rw [rise,rise,← rest_diff,← rest_add,diff_insert,rest_rest]; rfl

theorem diff_rise (h : diff x = 0) : diff (rise x) = rest (endPt S) x := by
  simpa only [h,rise_zero,add_zero] using homotopy_rise x

theorem rise_cup (h : Degree (n+1) x) (y : Op S) :
    rise (mult 0 x y) = mult 0 (rise x) (rest (endPt S) y) := by
  apply op_ext
  intro X z
  rw [rise,eval_rest,eval_insert,eval_mult,higher_zero,front_cup,
    h _ [none] (by simp),scale_zero,zero_add,pull_cup,eval_mult,higher_zero,
    rise,eval_rest,eval_insert,eval_rest]
  rw [← eval_res]; rfl

end Barratt.Sym

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section
namespace Worm.Square
open Real

/-- Weight of a selected fundamental loop, or one for its omission. -/
def wt (t : ℝ) (p : Bool) : ℝ := if p then t else 1

/-- The nonzero mod-two winding sectors are precisely the three nonempty choices. -/
theorem winding (x y : ℝ) :
    (∑ i : Bool × Bool, if i.1 || i.2 then wt x i.1 * wt y i.2 else 0) = x+y+x*y := by
  rw [Fintype.sum_prod_type]
  simp [wt]
  ring

def root : ℝ := √2 - 1
theorem root_pos : 0 < root := by
  unfold root
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg (2:ℝ)]

theorem equation {t : ℝ} (ht : 0 ≤ t) : 1 = 2*t+t^2 ↔ t = root := by
  have hr : root ^ 2 + 2 * root = 1 := by
    unfold root
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  constructor
  · intro h
    have := mul_eq_zero.mp (show (t-root)*(t+root+2) = 0 by nlinarith)
    rcases this with e|e
    · linarith
    · linarith [root_pos]
  · rintro rfl
    linarith

theorem calibration :
    (1-root)/(1+root) = root ∧
    1/root = 1+√2 ∧
    2*(1-root) = 4-2*√2 ∧
    -(Real.log root)/2 = Real.log (1+√2)/2 := by
  have h := root_pos
  have hs : (√(2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have he : 1/root = 1+√2 := by
    rw [div_eq_iff (ne_of_gt h)]
    unfold root
    nlinarith
  refine ⟨?_,he,?_,?_⟩
  · rw [div_eq_iff (by positivity : 1+root ≠ 0)]
    unfold root
    nlinarith
  · unfold root
    ring
  · rw [← he, one_div, Real.log_inv]

theorem quartic {a : ℝ} (ha : 0 < a) :
    a^4-2*a^2-1=0 ↔ a=√(1+√2) := by
  have hs : (√(2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  rw [eq_comm (a := a) (b := √(1+√2)), Real.sqrt_eq_iff_eq_sq (by positivity) ha.le]
  constructor
  · intro h
    have hh : 1 < √(2:ℝ) := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
    have hz : (a^2-1-√2)*(a^2-1+√2)=0 := by nlinarith
    rcases mul_eq_zero.mp hz with e|e
    · linarith
    · nlinarith
  · intro h
    rw [show a^4 = (a^2)^2 by ring, ← h]
    nlinarith

theorem quartic_of_activity {t a : ℝ} (ha : 0 < a)
    (ht : 1=2*t+t^2) (he : t=1/a^2) : a^4-2*a^2-1=0 := by
  subst t
  field_simp at ht
  nlinarith

theorem coupling :
    Real.exp (-2*(Real.log (1+√2)/2)) = root := by
  rw [show -2*(Real.log (1+√2)/2) = -Real.log (1+√2) by ring, Real.exp_neg,
      Real.exp_log (by positivity), ← calibration.2.1, one_div, inv_inv]

end Worm.Square

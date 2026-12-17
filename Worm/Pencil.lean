import Mathlib.Analysis.Normed.Operator.FredholmAlternative
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The real companion spectrum on a Banach space, including infinite dimension. -/
noncomputable section
namespace Worm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (D : E ≃L[ℝ] E) (A : E →L[ℝ] E) (z a : ℝ)

/-- z denotes coordination number, e.g. 6 or 4. -/
def pencil : E →L[ℝ] E :=
  a ^ 2 • D.toContinuousLinearMap - a • A +
    (z • ContinuousLinearMap.id ℝ E - D.toContinuousLinearMap)

def companion : (E × E) →L[ℝ] (E × E) :=
  let p := ContinuousLinearMap.fst ℝ E E
  let q := ContinuousLinearMap.snd ℝ E E
  q.prod (D.symm.toContinuousLinearMap.comp (A.comp q - (z • p -
    D.toContinuousLinearMap.comp p)))

def shift : (E × E) →L[ℝ] (E × E) :=
  algebraMap ℝ ((E × E) →L[ℝ] (E × E)) a - companion D A z

theorem shift_equation (x y u v : E) :
    shift D A z a (x,y) = (u,v) ↔
      y = a • x - u ∧ pencil D A z a x = D v + (a • D u - A u) := by
  change (a • x - y, a • y - D.symm (A y - (z • x - D x))) = (u,v) ↔ _
  have he : a • x - y = u ↔ y = a • x - u := by
    constructor
    · intro h; rw [← h]; abel
    · intro h; rw [h]; abel
  rw [Prod.mk.injEq, he]
  refine and_congr_right fun hy => ?_
  subst y
  rw [← D.injective.eq_iff, map_sub, D.apply_symm_apply]
  change _ ↔ a ^ 2 • D x - a • A x + (z • x - D x) = _
  simp only [map_smul, map_sub]
  rw [← sub_eq_iff_eq_add]
  constructor <;> intro H <;> rw [← H] <;> module

theorem shift_bijective :
    Function.Bijective (shift D A z a) ↔ Function.Bijective (pencil D A z a) := by
  constructor
  · rintro ⟨hi,hs⟩
    constructor
    · intro x y he
      have hh (t : E) : shift D A z a (t,a • t) = (0,D.symm (pencil D A z a t)) := by
        rw [shift_equation]
        simp
      have eq := hh x
      rw [he, ← hh y] at eq
      exact congrArg Prod.fst (hi eq)
    · intro v
      obtain ⟨⟨x,y⟩, h⟩ := hs (0,D.symm v)
      exact ⟨x, by simpa using ((shift_equation D A z a x y 0 (D.symm v)).mp h).2⟩
  · rintro ⟨hi,hs⟩
    constructor
    · rintro ⟨x,y⟩ ⟨w,t⟩ h
      obtain ⟨u,v,eq⟩ : ∃ u v, shift D A z a (w,t) = (u,v) :=
        ⟨_,_, Prod.mk.eta.symm⟩
      rw [eq, shift_equation] at h
      rw [shift_equation] at eq
      have hx := hi (h.2.trans eq.2.symm)
      subst w
      exact Prod.ext rfl (h.1.trans eq.1.symm)
    · rintro ⟨u,v⟩
      obtain ⟨x,hx⟩ := hs (D v + (a • D u - A u))
      exact ⟨(x,a • x-u), (shift_equation D A z a _ _ _ _).mpr ⟨rfl,hx⟩⟩

theorem real_spectrum [CompleteSpace E] :
    a ∈ spectrum ℝ (companion D A z) ↔ ¬Function.Bijective (pencil D A z a) := by
  rw [spectrum.mem_iff, ContinuousLinearMap.isUnit_iff_bijective]
  exact not_congr (shift_bijective D A z a)

theorem shift_kernel (x y : E) :
    shift D A z a (x,y) = 0 ↔ y = a • x ∧ pencil D A z a x = 0 := by
  simpa using shift_equation D A z a x y 0 0

def bx (a : ℝ) := (a^2-1)/(a^2+1)
def byCoord (a : ℝ) := 2*a/(a^2+1)

theorem circle : bx a ^ 2 + byCoord a ^ 2 = 1 := by
  unfold bx byCoord
  have ha : a^2 + 1 ≠ 0 := by nlinarith [sq_nonneg a]
  field_simp
  ring

theorem normalized_pencil (hz : z ≠ 0) (x : E) :
    pencil D A z a x =
      (z * (1+a^2)/2) • (x - bx a • (x - (2/z) • D x) - byCoord a • ((1/z) • A x)) := by
  change a^2 • D x - a • A x + (z • x - D x) = _
  have ha : a^2+1 ≠ 0 := by nlinarith [sq_nonneg a]
  have hx : (z * (1+a^2)/2) * (1-bx a) = z := by
    unfold bx
    field_simp
    ring
  have hd : (z * (1+a^2)/2) * (bx a * (2/z)) = a^2 - 1 := by
    unfold bx
    field_simp
    ring
  have hy : (z * (1+a^2)/2) * (byCoord a * (1/z)) = a := by
    unfold byCoord
    field_simp
    ring
  calc
    _ = z • x + (a^2-1) • D x - a • A x := by module
    _ = _ := by
      conv_lhs =>
        arg 1
        arg 1
        rw [← hx]
      conv_lhs =>
        arg 1
        arg 2
        rw [← hd]
      conv_lhs =>
        arg 2
        rw [← hy]
      module

theorem interval_test {t : ℝ} (ht : 0 < t) :
    |bx a| ≤ (1-t)/(1+t) ↔ t ≤ a^2 ∧ a^2 ≤ 1/t := by
  have hp : 0 < a^2 + 1 := by positivity
  have hq : 0 < 1+t := by positivity
  rw [abs_le, bx, ← neg_div, le_div_iff₀ hp, div_le_iff₀ hp, div_mul_eq_mul_div,
    div_mul_eq_mul_div, div_le_iff₀ hq, le_div_iff₀ hq, le_div_iff₀ ht]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> nlinarith



/-- The outstanding model input is exactly failure of bounded invertibility
in the directions of contact. The conclusion concerns the actual spectrum. -/
theorem spectral_intervals [CompleteSpace E] {t : ℝ} (ht : 0 < t)
    (arc : ∀ l : ℝ, (¬ Function.Bijective (pencil D A z l)) ↔ |bx l| ≤ (1-t)/(1+t)) :
    a ∈ spectrum ℝ (companion D A z) ↔ t ≤ a^2 ∧ a^2 ≤ 1/t := by
  rw [real_spectrum, arc, interval_test a ht]

end Worm

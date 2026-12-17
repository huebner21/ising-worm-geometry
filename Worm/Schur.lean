import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Block elimination and quadratic bounds on arbitrary real Hilbert spaces. -/
noncomputable section
namespace Worm.Schur
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
variable (L : E →L[ℝ] E) (B : F ≃L[ℝ] F) (C : F →L[ℝ] E) (R : E →L[ℝ] F)

def block : (E × F) →L[ℝ] (E × F) :=
  let p := ContinuousLinearMap.fst ℝ E F
  let q := ContinuousLinearMap.snd ℝ E F
  (L.comp p - C.comp q).prod (B.toContinuousLinearMap.comp q - R.comp p)

def reduced : E →L[ℝ] E := L - C.comp (B.symm.toContinuousLinearMap.comp R)

theorem solve (x u : E) (y v : F) :
    block L B C R (x,y) = (u,v) ↔
      y = B.symm (v+R x) ∧ reduced L B C R x = u + C (B.symm v) := by
  change (L x-C y,B y-R x) = (u,v) ↔ _ ∧ L x-C (B.symm (R x)) = _
  rw [Prod.mk.injEq, and_comm, sub_eq_iff_eq_add, ← B.eq_symm_apply]
  refine and_congr_right fun h => ?_
  subst y
  rw [map_add, map_add]
  rw [← sub_eq_iff_eq_add]
  constructor <;> intro k <;> rw [← k] <;> abel

theorem bijective_iff :
    Function.Bijective (block L B C R) ↔ Function.Bijective (reduced L B C R) := by
  constructor
  · rintro ⟨hi,hs⟩
    constructor
    · intro x y he
      have hh (t : E) : block L B C R (t,B.symm (R t)) = (reduced L B C R t,0) := by
        rw [solve]
        simp
      have eq := hh x
      rw [he, ← hh y] at eq
      exact congrArg Prod.fst (hi eq)
    · intro u
      obtain ⟨⟨x,y⟩,h⟩ := hs (u,0)
      rw [solve] at h
      exact ⟨x,by simpa using h.2⟩
  · rintro ⟨hi,hs⟩
    constructor
    · rintro ⟨x,y⟩ ⟨w,t⟩ h
      obtain ⟨u,v,eq⟩ : ∃ u v, block L B C R (w,t) = (u,v) :=
        ⟨_,_, Prod.mk.eta.symm⟩
      rw [eq, solve] at h
      rw [solve] at eq
      have hx := hi (h.2.trans eq.2.symm)
      subst w
      exact Prod.ext rfl (h.1.trans eq.1.symm)
    · rintro ⟨u,v⟩
      obtain ⟨x,hx⟩ := hs (u + C (B.symm v))
      exact ⟨(x,B.symm (v+R x)), (solve L B C R _ _ _ _).mpr ⟨rfl,hx⟩⟩

theorem invertible_iff [CompleteSpace E] [CompleteSpace F] :
    IsUnit (block L B C R) ↔ IsUnit (reduced L B C R) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective, ContinuousLinearMap.isUnit_iff_bijective,
    bijective_iff]

theorem complete_square (sa : ∀ a b, inner ℝ a (B b) = inner ℝ (B a) b)
    (adj : ∀ a b, inner ℝ a (C b) = inner ℝ (R a) b) (x : E) (y : F) :
    inner ℝ x (L x - C y) + inner ℝ y (B y - R x) =
    inner ℝ x (reduced L B C R x) +
      inner ℝ (y - B.symm (R x)) (B (y - B.symm (R x))) := by
  change _ = inner ℝ x (L x - C (B.symm (R x))) + _
  simp only [map_sub, B.apply_symm_apply, inner_sub_right, inner_sub_left, adj]
  rw [sa (B.symm (R x)) y, B.apply_symm_apply, real_inner_comm (B.symm (R x)) (R x)]
  ring

theorem joint_lower (x y b s q : ℝ)
    (disk : b*x-s*y ≥ -1) (deficit : 0 ≤ 1-b*x-s*y)
    (joint : q^2 ≤ 9*((1-b*x)^2-(s*y)^2)) :
    q^2/36 ≤ (1-b*x-s*y)/2 := by
  nlinarith [mul_nonneg deficit (show 0 ≤ 1+b*x-s*y by linarith)]

theorem first_variation (d r q h : ℝ)
    (joint : (r-q)^2 ≤ 18*d) :
    1-d+h*r ≤ 1+h*q+9*h^2/2 := by
  nlinarith [sq_nonneg (r-q-9*h)]

end Worm.Schur

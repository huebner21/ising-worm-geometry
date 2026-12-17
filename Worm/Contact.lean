import Worm.Pencil
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Spectral versus Rayleigh contact on an arbitrary real Hilbert space.
The sharp cut/escape input is deliberately visible in the final statement.
The dense-range step follows the argument also used in Mathlib's
ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map. -/
noncomputable section
namespace Worm
open scoped NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def touches (L : E →L[ℝ] E) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ x, inner ℝ (L x) x < ‖x‖^2 * c

theorem coercive_bijective (L : E →L[ℝ] E) (c : ℝ) (hc : 0 < c)
    (low : ∀ x, ‖x‖^2*c ≤ inner ℝ (L x) x) : Function.Bijective L := by
  let k : ℝ≥0 := ⟨c,hc.le⟩
  have ha : AntilipschitzWith k⁻¹ L := by
    refine L.antilipschitz_of_bound (K := k⁻¹) fun x => ?_
    rw [NNReal.coe_inv, inv_mul_eq_div]
    change ‖x‖ ≤ ‖L x‖ / c
    rw [le_div_iff₀ hc]
    by_cases h : x = 0
    · simp [h]
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
    calc
      _ = ‖x‖^2*c := by ring
      _ ≤ inner ℝ (L x) x := low x
      _ ≤ ‖L x‖ * ‖x‖ := real_inner_le_norm _ _
  rw [ContinuousLinearMap.bijective_iff_dense_range_and_antilipschitz]
  refine ⟨?_,⟨_,ha⟩⟩
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro x hx
  have h := low x
  rw [hx (L x) ⟨x,rfl⟩] at h
  by_contra hn
  exact (not_lt.mpr h) (mul_pos (pow_pos (norm_pos_iff.mpr hn) 2) hc)

theorem rayleigh_contact (L : E →L[ℝ] E)
    (sa : ∀ x y, inner ℝ (L x) y = inner ℝ x (L y))
    (pos : ∀ x, 0 ≤ inner ℝ (L x) x) :
    (¬Function.Bijective L) ↔ touches L := by
  constructor
  · intro hn c hc
    by_contra h
    push Not at h
    exact hn (coercive_bijective L c hc h)
  · intro h hb
    obtain ⟨U,hu⟩ := ContinuousLinearMap.isUnit_iff_bijective.mpr hb
    let V : E →L[ℝ] E := ↑(U⁻¹)
    have hV (x : E) : L (V x) = x := by
      change (L * (↑(U⁻¹) : E →L[ℝ] E)) x = x
      rw [← hu, Units.mul_inv]
      rfl
    let a := 1/(1+‖V‖)
    have ha : 0 < a := by unfold a; positivity
    obtain ⟨x,hx⟩ := h a ha
    have hm : a * ‖V‖ ≤ 1 := by
      unfold a
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      linarith
    have hy : a^2 * inner ℝ x (V x) ≤ a * ‖x‖^2 := by
      calc
        _ ≤ a^2 * (‖x‖ * (‖V‖*‖x‖)) :=
          mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (V.le_opNorm x) (norm_nonneg x))) (sq_nonneg _)
        _ = (a * ‖V‖) * (a * ‖x‖^2) := by ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) hm
    have hp := pos (x - a • V x)
    rw [map_sub, map_smul, hV, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, sa x (V x), hV, real_inner_self_eq_norm_sq] at hp
    nlinarith

theorem real_edge_from_contacts
    (D : E ≃L[ℝ] E) (A : E →L[ℝ] E) (z : ℝ) {t : ℝ} (ht : 0 < t)
    (sa : ∀ a x y, inner ℝ (pencil D A z a x) y = inner ℝ x (pencil D A z a y))
    (pos : ∀ a x, 0 ≤ inner ℝ (pencil D A z a x) x)
    (arc : ∀ a, touches (pencil D A z a) ↔ |bx a| ≤ (1-t)/(1+t)) (l : ℝ) :
    l ∈ spectrum ℝ (companion D A z) ↔ t ≤ l^2 ∧ l^2 ≤ 1/t := by
  rw [real_spectrum, rayleigh_contact _ (sa l) (pos l), arc, interval_test _ ht]

end Worm

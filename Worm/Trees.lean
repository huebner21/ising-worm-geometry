import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section

open scoped InnerProductSpace
open ContinuousLinearMap Real
namespace WormTrees

/-!
## A quantitative gap for the degree-one sector

The parent operator U copies values down the forest. The bound below works
on any complex Hilbert space. Its inputs are the one-level and four-level
operator norm estimates. The cubic and square corollaries specialize the
bound to the descendant counts in the manuscript.
-/

section Forest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem norm_scale {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (f : E) :
    ‖(r : ℂ)^n • f‖ = r^n * ‖f‖ := by
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

/-- Telescoping along n+1 levels of the parent shift. -/
theorem telescope (U : E →L[ℂ] E) {r : ℝ} (hr : 0 ≤ r) (hU : ‖U‖ ≤ r)
    (f : E) (n : ℕ) :
    ‖(r : ℂ)^(n+1) • f - (U^(n+1)) f‖ ≤
    ((n : ℝ) + 1) * r^n * ‖(r : ℂ) • f - U f‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    let g := (r : ℂ)^(n+1) • f
    have hu : ∀ x : E, ‖U x‖ ≤ r * ‖x‖ :=
      fun x => (U.le_opNorm x).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _))
    calc
      _ = ‖(r : ℂ)^(n+1) • ((r : ℂ) • f - U f) + U (g - (U^(n+1)) f)‖ := by
        unfold g
        rw [smul_sub, map_sub, map_smul, smul_smul, ← pow_succ, sub_add_sub_cancel,
          pow_succ' U (n+1), ContinuousLinearMap.mul_apply]
      _ ≤ ‖(r : ℂ)^(n+1) • ((r : ℂ) • f - U f)‖ + ‖U (g - (U^(n+1)) f)‖ :=
        norm_add_le _ _
      _ ≤ r^(n+1) * ‖(r : ℂ) • f - U f‖ +
          r * (((n : ℝ) + 1) * r^n * ‖(r : ℂ) • f - U f‖) := by
        rw [norm_scale hr]
        exact add_le_add le_rfl ((hu _).trans (mul_le_mul_of_nonneg_left ih hr))
      _ = _ := by
        push_cast
        ring

variable [CompleteSpace E]

/-- Real part of the adjacency quadratic form on a forest. -/
theorem adjacency_pair (U : E →L[ℂ] E) (f : E) :
    (⟪f, (U + adjoint U) f⟫_ℂ).re = 2 * (⟪f, U f⟫_ℂ).re := by
  rw [ContinuousLinearMap.add_apply, inner_add_right, adjoint_inner_right,
    ← inner_conj_symm (U f) f]
  rw [Complex.add_re, Complex.conj_re, two_mul]

theorem residual_sq (U : E →L[ℂ] E) {r : ℝ} (hr : 0 ≤ r) (hU : ‖U‖ ≤ r)
    (f : E) (hf : ‖f‖ = 1) :
    ‖(r : ℂ) • f - U f‖^2 ≤
    r * (2*r - (⟪f, (U + adjoint U) f⟫_ℂ).re) := by
  have hn : ‖U f‖ ≤ r := by
    simpa [hf] using (U.le_opNorm f).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg f))
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [adjacency_pair, norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hr, hf, inner_smul_left, Complex.conj_ofReal]
  change (r * 1)^2 - 2 * ((r : ℂ) * ⟪f, U f⟫_ℂ).re + ‖U f‖^2 ≤ _
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  linarith


omit [CompleteSpace E] in
/-- Lower bound on the fourth-power residual in terms of the one-step
residual, tested on a unit vector. -/
theorem four_steps (U : E →L[ℂ] E) {r q : ℝ} (hr : 0 ≤ r) (hU : ‖U‖ ≤ r)
    (h4 : ‖U^4‖ ≤ q) (f : E) (hf : ‖f‖ = 1) :
    r^4 - q ≤ 4 * r^3 * ‖(r : ℂ) • f - U f‖ := by
  have hn : ‖(U^4) f‖ ≤ q := by
    simpa [hf] using ((U^4).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right h4 (norm_nonneg f))
  calc
    _ ≤ ‖(r : ℂ)^4 • f‖ - ‖(U^4) f‖ := by rw [norm_scale hr, hf, mul_one]; linarith
    _ ≤ ‖(r : ℂ)^4 • f - (U^4) f‖ := norm_sub_norm_le _ _
    _ ≤ _ := by
      have h := telescope U hr hU f 3
      norm_num at h
      exact h

/-- Explicit coercivity of d I − U − U* for the one-spoke sector. -/
theorem degree_one_gap (U : E →L[ℂ] E) {r q d : ℝ} (hr : 0 < r)
    (hU : ‖U‖ ≤ r) (h4 : ‖U^4‖ ≤ q) (hq : q < r^4) (hd : 2*r ≤ d)
    (f : E) (hf : ‖f‖ = 1) :
    (r^4 - q)^2 / (16 * r^6 * r) ≤ d - (⟪f, (U + adjoint U) f⟫_ℂ).re := by
  have hs := pow_le_pow_left₀ (sub_nonneg.mpr hq.le) (four_steps U hr.le hU h4 f hf) 2
  have hp := residual_sq U hr.le hU f hf
  apply (div_le_iff₀ (by positivity : 0 < 16 * r^6 * r)).mpr
  calc
    _ ≤ 16 * r^6 * ‖(r : ℂ) • f - U f‖^2 := hs.trans_eq (by ring)
    _ ≤ 16 * r^6 * (r * (2*r - (⟪f, (U + adjoint U) f⟫_ℂ).re)) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ 16 * r^6 * (r * (d - (⟪f, (U + adjoint U) f⟫_ℂ).re)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sub_le_sub_right hd _) hr.le) (by positivity)
    _ = _ := by ring


/-- Specialization with branching bound b and at most c descendants at
depth four. The Ising pencil has diagonal λ + b / λ on this sector. -/
theorem branching_gap (U : E →L[ℂ] E) {b c a : ℝ} (hb : 0 < b) (ha : 0 < a)
    (hc : 0 ≤ c) (hcb : c < b^4) (hU : ‖U‖ ≤ √b) (h4 : ‖U^4‖ ≤ √c)
    (f : E) (hf : ‖f‖ = 1) :
    (b^2 - √c)^2 / (16 * b^3 * √b) ≤
      a + b/a - (⟪f, (U + adjoint U) f⟫_ℂ).re := by
  have hr : 0 < √b := Real.sqrt_pos.mpr hb
  have hr2 := Real.sq_sqrt hb.le
  have hr4 : (√b)^4 = b^2 := by rw [show 4 = 2*2 by rfl, pow_mul, hr2]
  have hr6 : (√b)^6 = b^3 := by rw [show 6 = 2*3 by rfl, pow_mul, hr2]
  have hq : √c < (√b)^4 := by
    rw [hr4]
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (sq_nonneg _)).mp
    rw [Real.sq_sqrt hc]
    exact hcb.trans_eq (by ring)
  have hd : 2*√b ≤ a + b/a := by
    rw [← sub_le_iff_le_add', le_div_iff₀ ha]
    nlinarith [sq_nonneg (a - √b)]
  simpa only [hr4, hr6] using degree_one_gap U hr hU h4 hq hd f hf

theorem cubic_gap (U : E →L[ℂ] E) {a : ℝ} (ha : 0 < a)
    (hU : ‖U‖ ≤ √5) (h4 : ‖U^4‖ ≤ √605) (f : E) (hf : ‖f‖ = 1) :
    (25 - √605)^2 / (16 * 5^3 * √5) ≤
      a + 5/a - (⟪f, (U + adjoint U) f⟫_ℂ).re := by
  have h := branching_gap U (b := 5) (c := 605) (by norm_num) ha
    (by norm_num) (by norm_num) hU h4 f hf
  rwa [show (5:ℝ)^2 = 25 by norm_num] at h

theorem square_gap (U : E →L[ℂ] E) {a : ℝ} (ha : 0 < a)
    (hU : ‖U‖ ≤ √3) (h4 : ‖U^4‖ ≤ √75) (f : E) (hf : ‖f‖ = 1) :
    (9 - √75)^2 / (16 * 3^3 * √3) ≤
      a + 3/a - (⟪f, (U + adjoint U) f⟫_ℂ).re := by
  have h := branching_gap U (b := 3) (c := 75) (by norm_num) ha
    (by norm_num) (by norm_num) hU h4 f hf
  rwa [show (3:ℝ)^2 = 9 by norm_num] at h

end Forest

section Higher
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- At parameter a ≥ 1 the diagonal j a + (2k − j)/a is increasing
in j, so the half-degree k gives a bound for the higher sector. -/
theorem diagonal_monotone {j k a : ℝ} (ha : 1 ≤ a) (hj : k ≤ j) :
    k * (a + 1/a) ≤ j*a + (2*k-j)/a := by
  have hp : 0 < a := by linarith
  have h : 0 ≤ (j-k) * (a^2-1) := by
    exact mul_nonneg (sub_nonneg.mpr hj) (by nlinarith)
  field_simp
  linarith

theorem higher_gap_pos {k a : ℝ} (hk : 0 < k) (ha : 1 < a) :
    0 < k * (a + 1/a - 2) := by
  have hp : 0 < a := by linarith
  apply mul_pos hk
  field_simp
  nlinarith [sq_pos_of_pos (sub_pos.mpr ha)]

/-- Rayleigh bound on the higher sector from its diagonal lower bound
and the norm bound on adjacency. Take k = 3 for cubic, k = 2 for square. -/
theorem higher_gap (D A : E →L[ℂ] E) {k a : ℝ}
    (hD : ∀ x : E, ‖x‖ = 1 → k * (a + 1/a) ≤ (⟪x, D x⟫_ℂ).re)
    (hA : ‖A‖ ≤ 2*k) (f : E) (hf : ‖f‖ = 1) :
    k * (a + 1/a - 2) ≤ (⟪f, (D - A) f⟫_ℂ).re := by
  have hu := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) f (A f))
  rw [hf, one_mul] at hu
  have hn := A.le_opNorm f
  rw [hf, mul_one] at hn
  rw [ContinuousLinearMap.sub_apply, inner_sub_right, Complex.sub_re]
  linarith [hD f hf]

end Higher


section Cavity

variable {V : Type*} (Γ : V → Finset V) (r z : ℝ)

/-- The input r is the square root of the maximal offspring number. -/
structure Admissible : Prop where
  pos : 0 < r
  diag : 2*r ≤ z
  count : ∀ x, ((Γ x).card : ℝ) ≤ r^2

/-- Site-dependent cavity messages in the nonnegative invariant interval. -/
def InCone (u : V → ℝ) : Prop := ∀ x, 0 ≤ u x ∧ u x ≤ 1/r

/-- One step of the real tree resolvent recursion. -/
def cavity (u : V → ℝ) (x : V) : ℝ := 1 / (z - ∑ y ∈ Γ x, u y)

/-- One message update preserves positivity of the denominator. -/
theorem cavity_den (H : Admissible Γ r z) {u : V → ℝ}
    (hu : InCone r u) (x : V) : r ≤ z - ∑ y ∈ Γ x, u y := by
  have hh : ∑ y ∈ Γ x, u y ≤ r := by
    calc
      _ ≤ ∑ _y ∈ Γ x, 1/r := Finset.sum_le_sum (fun y _ => (hu y).2)
      _ = ((Γ x).card : ℝ) * (1/r) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ r^2 * (1/r) := mul_le_mul_of_nonneg_right (H.count x)
        (div_nonneg zero_le_one H.pos.le)
      _ = r := by
        have hp := H.pos
        field_simp
  linarith [H.diag]

theorem cavity_cone (H : Admissible Γ r z) {u : V → ℝ} (hu : InCone r u) :
    InCone r (cavity Γ z u) := by
  intro x
  have h := cavity_den Γ r z H hu x
  exact ⟨div_nonneg zero_le_one (H.pos.le.trans h), one_div_le_one_div_of_le H.pos h⟩

theorem cavity_mono (H : Admissible Γ r z) {u v : V → ℝ}
    (hv : InCone r v) (huv : ∀ x, u x ≤ v x) (x : V) :
    cavity Γ z u x ≤ cavity Γ z v x := by
  apply one_div_le_one_div_of_le (H.pos.trans_le (cavity_den Γ r z H hv x))
  exact sub_le_sub_left (Finset.sum_le_sum (fun y _ => huv y)) _

/-- Local comparison that keeps the exact number of children per vertex. -/
theorem cavity_step (H : Admissible Γ r z) {u v : V → ℝ}
    (hu : InCone r u) (hv : InCone r v) (x : V) :
    r^2 * |cavity Γ z u x - cavity Γ z v x| ≤
      ∑ y ∈ Γ x, |u y - v y| := by
  let a := z - ∑ y ∈ Γ x, u y
  let b := z - ∑ y ∈ Γ x, v y
  have ha : r ≤ a := cavity_den Γ r z H hu x
  have hb : r ≤ b := cavity_den Γ r z H hv x
  have hap := H.pos.trans_le ha
  have hbp := H.pos.trans_le hb
  have hab : r^2 ≤ a*b := by
    rw [sq]
    exact mul_le_mul ha hb H.pos.le hap.le
  calc
    _ ≤ a*b * |1/a - 1/b| := mul_le_mul_of_nonneg_right hab (abs_nonneg _)
    _ = |b - a| := by
      rw [← abs_of_pos (mul_pos hap hbp), ← abs_mul]
      congr 1
      field_simp
    _ = |∑ y ∈ Γ x, (u y - v y)| := by
      unfold a b
      rw [Finset.sum_sub_distrib]
      congr 1
      ring
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _

/-- Number of directed descendant paths, including multiplicity. -/
def descendants : ℕ → V → ℝ
  | 0, _ => 1
  | n+1, x => ∑ y ∈ Γ x, descendants n y

def depth (u : V → ℝ) : ℕ → V → ℝ
  | 0 => u
  | n+1 => cavity Γ z (depth u n)

theorem depth_cone (H : Admissible Γ r z) {u : V → ℝ} (hu : InCone r u) (n : ℕ) :
    InCone r (depth Γ z u n) := by
  induction n with
  | zero => exact hu
  | succ n ih => exact cavity_cone Γ r z H ih

/-- At each depth, loss at a vertex is bounded by the descendant count
times the worst incoming message error, divided by the full branching power. -/
theorem depth_error (H : Admissible Γ r z) {u v : V → ℝ}
    (hu : InCone r u) (hv : InCone r v) {ε : ℝ} (hε : ∀ x, |u x - v x| ≤ ε)
    (n : ℕ) (x : V) :
    (r^2)^n * |depth Γ z u n x - depth Γ z v n x| ≤
      descendants Γ n x * ε := by
  induction n generalizing x with
  | zero => simpa [depth, descendants] using hε x
  | succ n ih =>
    rw [depth, depth, descendants, pow_succ, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (cavity_step Γ r z H
      (depth_cone Γ r z H hu n) (depth_cone Γ r z H hv n) x) (by positivity)).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum (fun y _ => ih y)


theorem four_level_contraction (H : Admissible Γ r z) {u v : V → ℝ}
    (hu : InCone r u) (hv : InCone r v) {ε c : ℝ} (he : 0 ≤ ε)
    (hε : ∀ x, |u x - v x| ≤ ε) (x : V) (hc : descendants Γ 4 x ≤ c) :
    |depth Γ z u 4 x - depth Γ z v 4 x| ≤ c / (r^2)^4 * ε := by
  have hr := H.pos
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < (r^2)^4), mul_comm]
  exact (depth_error Γ r z H hu hv hε 4 x).trans (mul_le_mul_of_nonneg_right hc he)

theorem zero_cone (hr : 0 < r) : InCone r (fun _ : V => 0) :=
  fun _ => ⟨le_rfl, (div_nonneg zero_le_one hr.le)⟩

theorem depth_mono (H : Admissible Γ r z) (n : ℕ) (x : V) :
    depth Γ z (fun _ => 0) n x ≤ depth Γ z (fun _ => 0) (n+1) x := by
  induction n generalizing x with
  | zero => exact (depth_cone Γ r z H (zero_cone r H.pos) 1 x).1
  | succ n ih =>
    exact cavity_mono Γ r z H (depth_cone Γ r z H (zero_cone r H.pos) (n+1)) ih x

def HasPath : ℕ → V → Prop
  | 0, _ => True
  | n+1, x => ∃ y ∈ Γ x, HasPath n y

theorem depth_strict (H : Admissible Γ r z) (n : ℕ) (x : V) (hx : HasPath Γ n x) :
    depth Γ z (fun _ => 0) n x < depth Γ z (fun _ => 0) (n+1) x := by
  induction n generalizing x with
  | zero =>
    exact one_div_pos.mpr (H.pos.trans_le (cavity_den Γ r z H (zero_cone r H.pos) x))
  | succ n ih =>
    obtain ⟨y, hy, hp⟩ := hx
    apply one_div_lt_one_div_of_lt (H.pos.trans_le (cavity_den Γ r z H
      (depth_cone Γ r z H (zero_cone r H.pos) (n+1)) x))
    exact sub_lt_sub_left (Finset.sum_lt_sum (fun w _ => depth_mono Γ r z H n w)
      ⟨y, hy, ih y hp⟩) _

/-- The diagonal reconstructed from finite-depth messages is strictly
larger than the true one wherever a path of sufficient length exists. -/
theorem truncated_diagonal (H : Admissible Γ r z) (n : ℕ) (x : V)
    (hx : HasPath Γ (n+1) x) :
    z < 1 / depth Γ z (fun _ => 0) (n+1) x +
      ∑ y ∈ Γ x, depth Γ z (fun _ => 0) (n+1) y := by
  obtain ⟨y, hy, hp⟩ := hx
  have hs : ∑ w ∈ Γ x, depth Γ z (fun _ => 0) n w <
      ∑ w ∈ Γ x, depth Γ z (fun _ => 0) (n+1) w :=
    Finset.sum_lt_sum (fun w _ => depth_mono Γ r z H n w)
      ⟨y, hy, depth_strict Γ r z H n y hp⟩
  have hv : 1 / depth Γ z (fun _ => 0) (n+1) x =
      z - ∑ w ∈ Γ x, depth Γ z (fun _ => 0) n w := by
    rw [depth, cavity, one_div, one_div, inv_inv]
  rw [hv]
  linarith

end Cavity
end WormTrees

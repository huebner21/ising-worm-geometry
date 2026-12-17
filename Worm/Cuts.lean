import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
open Finset Filter Topology
namespace WormCuts

/-!
## Passage from finite exchange estimates to the sharp cut formula

This file formalizes the real-variable and finite-flow parts of Theorem 1.
The Ising graph supplies the monotone rows, deletion identities, and exchanged
path families. The statements record these inputs explicitly. There is no
assumption that the increasing rows have a finite limit.
-/

/-- Minimal geometric information about the free susceptibility row on cubes.
The row includes the diagonal. -/
structure CubeRows (W : ℕ → ℝ) : Prop where
  mono : Monotone W
  lower : ∀ n, 1 ≤ W n
  upper : ∀ n, W n ≤ (2 * (n : ℝ) + 1)^3

variable {W : ℕ → ℝ}

theorem CubeRows.pos (h : CubeRows W) (n : ℕ) : 0 < W n :=
  lt_of_lt_of_le zero_lt_one (h.lower n)

/-- There must be arbitrarily late windows of any prescribed width with
multiplicative growth at most `r > 1`. Otherwise a geometric lower bound on
an arithmetic progression contradicts the cubic upper bound. -/
theorem CubeRows.slow_window (h : CubeRows W) (m N : ℕ) {r : ℝ} (hr : 1 < r) :
    ∃ n ≥ N, W (n + m) ≤ r * W n := by
  by_contra hf
  have grow (n : ℕ) (hn : N ≤ n) : r * W n < W (n + m) :=
    lt_of_not_ge (fun hh => hf ⟨n, hn, hh⟩)
  have rg : 0 < r := zero_lt_one.trans hr
  have gl (j : ℕ) : r^j ≤ W (N + j*m) := by
    induction j with
    | zero => simpa using h.lower N
    | succ j ih =>
      rw [pow_succ', Nat.succ_mul, ← Nat.add_assoc]
      exact (mul_le_mul_of_nonneg_left ih rg.le).trans (grow _ (Nat.le_add_right _ _)).le
  let c : ℝ := 2 * N + 2 * m + 1
  have lim : Tendsto (fun j : ℕ => c^3 * ((j : ℝ)^3 / r^j)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 3 hr).const_mul (c^3)
  obtain ⟨j, hj, hsmall⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (lim.eventually (gt_mem_nhds zero_lt_one))).exists
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have bound : 2 * ((N + j*m : ℕ) : ℝ) + 1 ≤ c * j := by
    push_cast
    dsimp [c]
    nlinarith [mul_le_mul_of_nonneg_left hj' (show (0:ℝ) ≤ N by positivity)]
  have hb : r^j ≤ (c * j)^3 :=
    (gl j).trans ((h.upper _).trans (pow_le_pow_left₀ (by positivity) bound 3))
  change c^3 * ((j : ℝ)^3 / r^j) < 1 at hsmall
  rw [← mul_div_assoc, ← mul_pow, div_lt_iff₀ (pow_pos rg j), one_mul] at hsmall
  exact (not_lt_of_ge hb) hsmall

/-- A single strictly increasing choice of inner radii controls every
translated row between the two boxes. The central box has radius `k i + m`. -/
theorem CubeRows.slow_subsequence (h : CubeRows W) (m : ℕ) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ F : ℕ → ℝ, (∀ n, W n ≤ F n ∧ F n ≤ W (n + m + m)) →
        Tendsto (fun i => F (k i) / W (k i + m)) atTop (𝓝 1) := by
  let r (i : ℕ) := 1 + 1 / ((i : ℝ) + 1)
  have hr (i : ℕ) : 1 < r i := lt_add_of_pos_right _ (by positivity)
  have hr' (i : ℕ) : 0 < r i := zero_lt_one.trans (hr i)
  have lim : Tendsto r atTop (𝓝 1) := by
    simpa [r] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  have lim' : Tendsto (fun i => (r i)⁻¹) atTop (𝓝 1) := by
    simpa using lim.inv₀ one_ne_zero
  choose a ha hu using fun i => h.slow_window (m+m) i (hr i)
  have ha' : Tendsto a atTop atTop := tendsto_atTop_mono ha tendsto_id
  obtain ⟨s, hs, hs'⟩ := strictMono_subseq_of_tendsto_atTop ha'
  refine ⟨a ∘ s, hs', ?_⟩
  intro F hF
  have aux (i : ℕ) : W (a i + m + m) ≤ r i * W (a i) := by
    rw [Nat.add_assoc]
    exact hu i
  have t : Tendsto (fun i => F (a i) / W (a i + m)) atTop (𝓝 1) := by
    refine lim'.squeeze lim ?_ ?_
    · intro i
      rw [le_div_iff₀ (h.pos _), inv_mul_le_iff₀ (hr' i)]
      exact (h.mono (Nat.le_add_right _ _)).trans
        ((aux i).trans (mul_le_mul_of_nonneg_left (hF _).1 (hr' i).le))
    · intro i
      rw [div_le_iff₀ (h.pos _)]
      exact (hF _).2.trans ((aux i).trans
        (mul_le_mul_of_nonneg_left (h.mono (Nat.le_add_right _ _)) (hr' i).le))
  exact t.comp hs.tendsto_atTop

/-- Inverse susceptibility defined by finite rows. -/
def inverseRow (W : ℕ → ℝ) : ℝ := ⨅ n, (W n)⁻¹

theorem CubeRows.inverse_limit (h : CubeRows W) :
    Tendsto (fun n => (W n)⁻¹) atTop (𝓝 (inverseRow W)) := by
  refine tendsto_atTop_ciInf ?_ ?_
  · intro j k hjk
    simpa only [one_div] using one_div_le_one_div_of_le (h.pos _) (h.mono hjk)
  · refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (inv_pos.mpr (h.pos n)).le

theorem CubeRows.inverse_finite (h : CubeRows W) {χ : ℝ} (hχ : Tendsto W atTop (𝓝 χ)) :
    inverseRow W = χ⁻¹ := by
  have hm : 1 ≤ χ := ge_of_tendsto' hχ h.lower
  exact tendsto_nhds_unique h.inverse_limit (hχ.inv₀ (zero_lt_one.trans_le hm).ne')

theorem CubeRows.inverse_infinite (h : CubeRows W) (hχ : Tendsto W atTop atTop) :
    inverseRow W = 0 :=
  tendsto_nhds_unique h.inverse_limit (tendsto_inv_atTop_zero.comp hχ)


/-- Edge deletion and the two normalized endpoint rows force the exact
factor `1/(1+t)` in the capacity, rather than a bound on the whole row. -/
theorem deleted_row_limit {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    {Y Z L M B : ℕ → ℝ} (hy : Tendsto (fun n => Y n / B n) atTop (𝓝 1))
    (hz : Tendsto (fun n => Z n / B n) atTop (𝓝 1))
    (ey : ∀ n, Y n = L n + t * M n)
    (ez : ∀ n, Z n = M n + t * L n) :
    Tendsto (fun n => L n / B n) atTop (𝓝 (1 / (1 + t))) := by
  have hp : 0 < 1 - t^2 := by nlinarith
  have hd : (1 - t * 1) / (1 - t^2) = 1 / (1 + t) := by
    rw [div_eq_div_iff hp.ne' (by positivity)]
    ring
  have htend := (hy.sub (hz.const_mul t)).div_const (1 - t^2)
  rw [hd] at htend
  refine htend.congr' (Eventually.of_forall ?_)
  intro n
  rw [ey n, ez n, div_eq_iff hp.ne']
  ring

/-- All input data for one fixed finite cut, indexed by the inner cube radius.
The finite type `E` indexes the crossing edges, each counted once.
The endpoint `Y` is on the side where the crossed bond is occupied. Both
directions of a crossing are therefore charged to the same deleted row `L`.
The parameter `a e` is the occupied-side weight, before dividing by `1+t`. -/
structure Exchange {E : Type*} [Fintype E] (W : ℕ → ℝ) (m : ℕ)
    (t source mass : ℝ) (a : E → ℝ) where
  Y : E → ℕ → ℝ
  Z : E → ℕ → ℝ
  L : E → ℕ → ℝ
  M : E → ℕ → ℝ
  forward : E → ℕ → ℝ
  backward : E → ℕ → ℝ
  boundsY : ∀ e n, W n ≤ Y e n ∧ Y e n ≤ W (n+m+m)
  boundsZ : ∀ e n, W n ≤ Z e n ∧ Z e n ≤ W (n+m+m)
  toggleY : ∀ e n, Y e n = L e n + t * M e n
  toggleZ : ∀ e n, Z e n = M e n + t * L e n
  divergence : ∀ n, source - mass / W (n+m) = ∑ e, (forward e n - backward e n)
  forward_bound : ∀ e n, 0 ≤ forward e n ∧ forward e n ≤ a e * (L e n / W (n+m))
  backward_bound : ∀ e n, 0 ≤ backward e n ∧ backward e n ≤ a e * (L e n / W (n+m))

variable {E : Type*} [Fintype E] {m : ℕ} {t source mass : ℝ} {a : E → ℝ}

/-- The two inequalities per edge give a single capacity charge per cut edge. -/
theorem Exchange.cut_finite (flow : Exchange W m t source mass a) (n : ℕ) :
    |source - mass / W (n+m)| ≤ ∑ e, a e * (flow.L e n / W (n+m)) := by
  rw [flow.divergence]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  obtain ⟨hf, hf'⟩ := flow.forward_bound e n
  obtain ⟨hb, hb'⟩ := flow.backward_bound e n
  exact abs_le.mpr (by constructor <;> linarith)

/-- Infinite-volume discrepancy at arbitrary fixed finite cuts, including
the case of a divergent bulk susceptibility. The two sides of the directed
flows need not converge, and no diagonal subsequence of flows is assumed. -/
theorem Exchange.cut_limit (flow : Exchange W m t source mass a)
    (h : CubeRows W) (ht : 0 ≤ t) (ht' : t < 1) :
    |source - inverseRow W * mass| ≤ ∑ e, a e / (1+t) := by
  obtain ⟨k, hk, hr⟩ := h.slow_subsequence m
  have lim (e : E) :
      Tendsto (fun i => a e * (flow.L e (k i) / W (k i + m))) atTop (𝓝 (a e / (1+t))) := by
    have hl := deleted_row_limit (L := flow.L e ∘ k) (M := flow.M e ∘ k)
      (B := fun i => W (k i + m)) (Y := flow.Y e ∘ k) (Z := flow.Z e ∘ k) ht ht'
      (hr _ (flow.boundsY e)) (hr _ (flow.boundsZ e))
      (fun i => flow.toggleY _ _) (fun i => flow.toggleZ _ _)
    simpa only [Function.comp_apply, mul_one_div] using hl.const_mul (a e)
  have rhs := tendsto_finset_sum univ (fun e _ => lim e)
  have idx : Tendsto (fun i => k i + m) atTop atTop :=
    (tendsto_add_atTop_nat m).comp hk.tendsto_atTop
  have lhs : Tendsto (fun i => |source - mass / W (k i + m)|) atTop
      (𝓝 |source - inverseRow W * mass|) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_comm mass] using
      (((h.inverse_limit.comp idx).mul_const mass).const_sub source).abs
  exact le_of_tendsto_of_tendsto' lhs rhs (fun i => flow.cut_finite (k i))

/-- Extend a discrepancy estimate to an endpoint by continuity of a fixed
finite test. In the application, `t` approaches one from below and the
inverse susceptibility is already zero on a neighbourhood. -/
theorem cut_endpoint {p c s : ℕ → ℝ} {u : ℕ → ℝ} {q C : ℝ}
    (hp : Tendsto p atTop (𝓝 mass)) (hc : Tendsto c atTop (𝓝 C))
    (hs : Tendsto s atTop (𝓝 source)) (hu : Tendsto u atTop (𝓝 q))
    (bound : ∀ n, |s n - u n * p n| ≤ c n) :
    |source - q * mass| ≤ C :=
  le_of_tendsto_of_tendsto' (hs.sub (hu.mul hp)).abs hc bound


section Sharpness
variable {ι : Type*} {P R C : ι → ℝ} {q : ℝ}

/-- The two inequalities from a discrepancy, with the normalization by
nonzero mass done only after taking the signed bounds. -/
theorem normalized_bounds (hP : ∀ i, 0 < P i)
    (cut : ∀ i, |R i - q * P i| ≤ C i) (i : ι) :
    (R i - C i) / P i ≤ q ∧ q ≤ (R i + C i) / P i := by
  obtain ⟨hl, hu⟩ := abs_le.mp (cut i)
  rw [div_le_iff₀ (hP i), le_div_iff₀ (hP i)]
  constructor <;> linarith

/-- Sharpness from a single sequence with vanishing relative cut and the
correct normalized source mass. The index type can be all finite nonempty
test sets, without assuming the existence of an optimizer. -/
theorem extremal_quotients (hP : ∀ i, 0 < P i)
    (cut : ∀ i, |R i - q * P i| ≤ C i) (s : ℕ → ι)
    (hR : Tendsto (fun n => R (s n) / P (s n)) atTop (𝓝 q))
    (hC : Tendsto (fun n => C (s n) / P (s n)) atTop (𝓝 0)) :
    (⨅ i, (R i + C i) / P i) = q ∧ (⨆ i, (R i - C i) / P i) = q := by
  let upper := fun i => (R i + C i) / P i
  let lower := fun i => (R i - C i) / P i
  have up : Tendsto (upper ∘ s) atTop (𝓝 q) := by
    simpa only [Function.comp_def, upper, add_div, add_zero] using hR.add hC
  have low : Tendsto (lower ∘ s) atTop (𝓝 q) := by
    simpa only [Function.comp_def, lower, sub_div, sub_zero] using hR.sub hC
  have bounds := normalized_bounds hP cut
  have inf : IsGLB (Set.range upper) q := by
    constructor
    · rintro _ ⟨i, rfl⟩
      exact (bounds i).2
    · intro b hb
      exact ge_of_tendsto' up (fun n => hb ⟨s n, rfl⟩)
  have sup : IsLUB (Set.range lower) q := by
    constructor
    · rintro _ ⟨i, rfl⟩
      exact (bounds i).1
    · intro b hb
      exact le_of_tendsto' low (fun n => hb ⟨s n, rfl⟩)
  exact ⟨inf.csInf_eq ⟨_, s 0, rfl⟩, sup.csSup_eq ⟨_, s 0, rfl⟩⟩

/-- The box comparison in Theorem 1. The input bound on the boundary follows
from the exit multiplicity and monotonicity of the free correlations. In
three dimensions one may take `K = 6*t/(1+t)`. -/
theorem CubeRows.sharp_cut_formula (h : CubeRows W) (hP : ∀ i, 0 < P i)
    (cut : ∀ i, |R i - inverseRow W * P i| ≤ C i) (s : ℕ → ι)
    (hR : ∀ n, 0 < R (s n))
    (hbox : ∀ n, P (s n) = R (s n) * W (n+1)) (K : ℝ)
    (exit : ∀ n, C (s n) ≤ K * R (s n) * (W (n+1) - W n)) :
    (⨅ i, (R i + C i) / P i) = inverseRow W ∧
      (⨆ i, (R i - C i) / P i) = inverseRow W := by
  obtain ⟨k, hk, hr⟩ := h.slow_subsequence 1
  have row : Tendsto (fun i => W (k i) / W (k i + 1)) atTop (𝓝 1) :=
    hr W (fun n => ⟨le_rfl, h.mono (by omega)⟩)
  have idx : Tendsto (fun i => k i + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hk.tendsto_atTop
  refine extremal_quotients hP cut (s ∘ k) ?_ ?_
  · refine (h.inverse_limit.comp idx).congr' (Eventually.of_forall ?_)
    intro i
    change (W (k i + 1))⁻¹ = R (s (k i)) / P (s (k i))
    rw [hbox]
    have hn := (hR (k i)).ne'
    have hw := (h.pos (k i + 1)).ne'
    field_simp
  · have top : Tendsto (fun i => K * (1 - W (k i) / W (k i + 1))) atTop (𝓝 0) := by
      simpa using (row.const_sub 1).const_mul K
    refine tendsto_const_nhds.squeeze top ?_ ?_
    · intro i
      exact div_nonneg ((abs_nonneg _).trans (cut _)) (hP _).le
    · intro i
      change C (s (k i)) / P (s (k i)) ≤ K * (1 - W (k i) / W (k i + 1))
      rw [div_le_iff₀ (hP _), hbox]
      apply (exit (k i)).trans
      have hw := (h.pos (k i + 1)).ne'
      apply le_of_eq
      field_simp

end Sharpness


section Paths

/-- Uniformly pad the finite paths to a common length `k`. If their
individual weighted cut changes are accounted for at each step, the
resulting edge flows have the exact divergence used by `Exchange`. -/
theorem path_divergence {I : Type*} [Fintype I] (k : ℕ) (w : I → ℝ)
    (inside : I → ℕ → ℝ) (p n : E → I → ℕ → ℝ)
    (step : ∀ i j, j < k →
      w i * (inside i j - inside i (j+1)) = ∑ e, (p e i j - n e i j)) :
    (∑ i, w i * inside i 0) - (∑ i, w i * inside i k) =
      ∑ e, ((∑ i, ∑ j ∈ range k, p e i j) - (∑ i, ∑ j ∈ range k, n e i j)) := by
  simp_rw [← sum_sub_distrib]
  calc
    _ = ∑ i, ∑ j ∈ range k, ∑ e, (p e i j - n e i j) := by
      apply sum_congr rfl
      intro i _
      rw [← mul_sub, ← sum_range_sub' (inside i) k, mul_sum]
      exact sum_congr rfl (fun j hj => step i j (mem_range.mp hj))
    _ = _ := by
      rw [sum_comm (s := (univ : Finset E))]
      exact sum_congr rfl (fun _ _ => sum_comm)

/-- Injectivity of a crossing code into a larger family of admissible
second graphs gives a capacity bound even if the image is not exhaustive. -/
theorem charge_by_injection {I J : Type*} {S : Finset I} {T : Finset J}
    (code : I → J) (w : I → ℝ) (v : J → ℝ) (K : ℝ)
    (target : ∀ i ∈ S, code i ∈ T) (inj : Set.InjOn code (S : Set I))
    (charge : ∀ i ∈ S, w i ≤ K * v (code i)) (hK : 0 ≤ K) (hv : ∀ j ∈ T, 0 ≤ v j) :
    ∑ i ∈ S, w i ≤ K * ∑ j ∈ T, v j := by
  classical
  calc
    _ ≤ ∑ i ∈ S, K * v (code i) := sum_le_sum charge
    _ = K * ∑ j ∈ S.image code, v j := by rw [sum_image inj, mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hK
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun j hj _ => hv j hj)
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      exact target i hi

end Paths
end WormCuts

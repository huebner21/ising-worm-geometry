import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section

open Finset
namespace WormEnergy

/-!
Finite-support portion of the cut and contact argument.

`V` can contain the support of a vector together with a layer of external
neighbours. `E` contains the tested edges, indexed once and directed from a
smaller to a larger configuration. `D` is the allowed support. No vertex or
edge indexing order is required. The Ising path construction and the
infinite-volume limit supplying the cut estimate are separate questions.
-/

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Real indicator. -/
def mark (S : Finset V) (x : V) : ℝ := if x ∈ S then 1 else 0

/-- Finite cut bound with a signed source and one conductance per edge. -/
def CutBound (D : Finset V) (l h : E → V) (c : E → ℝ) (a : V → ℝ) : Prop :=
  ∀ S ⊆ D, |∑ x, a x * mark S x| ≤ ∑ e, c e * |mark S (l e) - mark S (h e)|

/-- A directed flow certificate gives the unsigned cut estimate. Both directions
can use the capacity independently, since only their difference matters. -/
theorem cut_of_flow (D : Finset V) (l h : E → V) (c : E → ℝ) (a : V → ℝ)
    (p n : E → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ c e)
    (hn : ∀ e, 0 ≤ n e ∧ n e ≤ c e)
    (divg : ∀ x ∈ D, a x =
      ∑ e, (p e - n e) * (mark {l e} x - mark {h e} x)) :
    CutBound D l h c a := by
  intro S hS
  have heq : ∑ x, a x * mark S x =
      ∑ e, (p e - n e) * (mark S (l e) - mark S (h e)) := by
    calc
      _ = ∑ x, ∑ e, (p e - n e) * (mark {l e} x - mark {h e} x) * mark S x := by
        apply sum_congr rfl
        intro x _
        rw [← sum_mul]
        by_cases hx : x ∈ S
        · rw [divg x (hS hx)]
        · simp [mark, hx]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro e _
        simp_rw [mul_assoc, ← mul_sum, sub_mul, sum_sub_distrib]
        simp [mark]
  rw [heq]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [abs_mul]
  have hb : |p e - n e| ≤ c e := abs_le.mpr (by
    obtain ⟨hp0, hp1⟩ := hp e
    obtain ⟨hn0, hn1⟩ := hn e
    constructor <;> linarith)
  exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)

omit [Fintype V] in
private lemma split_jump (S : Finset V) (u : V → ℝ) {k : ℝ} (hk : 0 ≤ k)
    (hi : ∀ x ∈ S, k ≤ u x) (ho : ∀ x ∉ S, u x = 0) (x y : V) :
    |u x - u y| =
    |(u x - k * mark S x) - (u y - k * mark S y)| + k * |mark S x - mark S y| := by
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · simp [mark, hx, hy]
  · have hn := hi x hx
    simp [mark, hx, hy, ho y hy, abs_of_nonneg (hk.trans hn),
      abs_of_nonneg (sub_nonneg.mpr hn)]
  · have hn := hi y hy
    simp [mark, hx, hy, ho x hx, abs_of_nonneg (hk.trans hn),
      abs_of_nonpos (sub_nonpos.mpr hn)]
  · simp [mark, hx, hy]

/-- Layer-cake inequality for arbitrary nonnegative functions vanishing off
the domain. The proof removes the least positive layer in each step. -/
theorem coarea (D : Finset V) (l h : E → V) (c : E → ℝ) (a : V → ℝ)
    (cuts : CutBound D l h c a) (u : V → ℝ) (hu : ∀ x, 0 ≤ u x)
    (hD : ∀ x ∉ D, u x = 0) :
    |∑ x, a x * u x| ≤ ∑ e, c e * |u (l e) - u (h e)| := by
  generalize heq : (univ.filter (fun x => 0 < u x)).card = N
  induction N using Nat.strong_induction_on generalizing u with
  | h N ih =>
    let S := univ.filter (fun x => 0 < u x)
    have mem : ∀ x, x ∈ S ↔ 0 < u x := by simp [S]
    have off : ∀ x ∉ S, u x = 0 := by
      intro x hx
      exact le_antisymm (le_of_not_gt (fun h => hx ((mem x).mpr h))) (hu x)
    have hS : S ⊆ D := by
      intro x hx
      by_contra hn
      exact (ne_of_gt ((mem x).mp hx)) (hD x hn)
    by_cases hne : S.Nonempty
    · obtain ⟨z, hz, hmin⟩ := exists_min_image S u hne
      let k := u z
      have hk : 0 ≤ k := hu z
      let v := fun x => u x - k * mark S x
      have hv : ∀ x, 0 ≤ v x := by
        intro x
        by_cases hx : x ∈ S
        · simpa [v, mark, hx, k] using (sub_nonneg.mpr (hmin x hx))
        · simpa [v, mark, hx] using hu x
      have vout : ∀ x ∉ S, v x = 0 := by
        intro x hx
        simp [v, mark, hx, off x hx]
      have hDv : ∀ x ∉ D, v x = 0 := fun x hx => vout x (fun h => hx (hS h))
      have hlt : (univ.filter (fun x => 0 < v x)).card < N := by
        rw [← heq]
        apply card_lt_card
        have hsub : univ.filter (fun x => 0 < v x) ⊆ S := by
          intro x hx
          by_contra hn
          exact (ne_of_gt (mem_filter.mp hx).2) (vout x hn)
        apply (ssubset_iff_of_subset hsub).mpr
        exact ⟨z,hz, by simp [v, mark, hz, k]⟩
      have smaller := ih _ hlt v hv hDv rfl
      have heqsum : (∑ x, a x * u x) =
          (∑ x, a x * v x) + k * ∑ x, a x * mark S x := by
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        dsimp [v]
        ring
      rw [heqsum]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_of_nonneg hk]
      refine (add_le_add smaller (mul_le_mul_of_nonneg_left (cuts S hS) hk)).trans_eq ?_
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      rw [split_jump S u hk hmin off]
      dsimp [v]
      ring
    · have hzero : ∀ x, u x = 0 := fun x => off x (fun h => hne ⟨x,h⟩)
      simp [hzero]


/-- Weighted Cauchy–Schwarz for the edge variation of a square. -/
theorem cauchy_edges (c x y : E → ℝ) (hc : ∀ i, 0 ≤ c i) :
    (∑ i, c i * |(x i)^2 - (y i)^2|)^2 ≤
    (∑ i, c i * ((x i)^2 + (y i)^2))^2 -
    (∑ i, 2 * c i * x i * y i)^2 := by
  let a := fun i => Real.sqrt (c i) * |x i - y i|
  let b := fun i => Real.sqrt (c i) * |x i + y i|
  have hab : ∀ i, a i * b i = c i * |(x i)^2 - (y i)^2| := by
    intro i
    dsimp [a, b]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hc i), ← abs_mul, sub_mul, mul_add, mul_add]
    congr 2
    ring
  have ha : ∀ i, a i ^ 2 = c i * ((x i)^2 + (y i)^2) - 2 * c i * x i * y i := by
    intro i
    dsimp [a]
    rw [mul_pow, Real.sq_sqrt (hc i), sq_abs]
    ring
  have hb : ∀ i, b i ^ 2 = c i * ((x i)^2 + (y i)^2) + 2 * c i * x i * y i := by
    intro i
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt (hc i), sq_abs]
    ring
  have h := sum_mul_sq_le_sq_mul_sq univ a b
  simp_rw [hab, ha, hb, sum_sub_distrib, sum_add_distrib] at h
  exact h.trans_eq (by ring)

/-- From cuts over subsets to the quadratic discrepancy bound. -/
theorem cut_to_square (D : Finset V) (l h : E → V) (c : E → ℝ) (a : V → ℝ)
    (hc : ∀ i, 0 ≤ c i) (cuts : CutBound D l h c a) (g : V → ℝ)
    (hD : ∀ x ∉ D, g x = 0) :
    (∑ x, a x * (g x)^2)^2 ≤
    (∑ i, c i * (g (l i)^2 + g (h i)^2))^2 -
    (∑ i, 2 * c i * g (l i) * g (h i))^2 := by
  have ht := coarea D l h c a cuts (fun x => (g x)^2) (fun _ => sq_nonneg _)
      (by intro x hx; simp [hD x hx])
  have hs := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hs
  exact hs.trans (cauchy_edges c (fun i => g (l i)) (fun i => g (h i)) hc)

section Energy
omit [Fintype V] [DecidableEq V]

open scoped ComplexConjugate

/-- Sums over each once-counted orientation, in counting measure. -/
def incidence (e : E → V) (f : V → ℂ) : ℝ := ∑ i, ‖f (e i)‖^2

def crossTerm (l h : E → V) (f : V → ℂ) : ℝ :=
  ∑ i, ((f (h i)) * conj (f (l i))).re

def modulusTerm (l h : E → V) (f : V → ℂ) : ℝ :=
  ∑ i, ‖f (l i)‖ * ‖f (h i)‖

theorem cross_le_modulus (l h : E → V) (f : V → ℂ) :
    |crossTerm l h f| ≤ modulusTerm l h f := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [norm_mul, Complex.norm_conj, mul_comm]

/-- The squared numerator of the numerical range is bounded by the squared
half-degree for a unit vector on a regular domain. -/
theorem incidence_disk (l h : E → V) (f : V → ℂ) :
    ((incidence l f - incidence h f) / 2)^2 + (crossTerm l h f)^2 ≤
    ((incidence l f + incidence h f) / 2)^2 := by
  have hm := cross_le_modulus l h f
  have hs := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs] at hs
  have hc : (modulusTerm l h f)^2 ≤ incidence l f * incidence h f :=
    sum_mul_sq_le_sq_mul_sq univ (fun i => ‖f (l i)‖) (fun i => ‖f (h i)‖)
  linarith

private theorem edge_square (x y : ℂ) (z : ℝ) :
    ‖y - (z : ℂ) * x‖^2 =
    ‖y‖^2 + z^2 * ‖x‖^2 - 2 * z * (y * conj x).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Equation (4) before division by the mass of the unit vector and the
half-degree. The parameter `z` is the positive square root of the activity. -/
theorem energy_identity (l h : E → V) (f : V → ℂ) (z : ℝ) :
    (∑ i, ‖f (h i) - (z : ℂ) * f (l i)‖^2) =
    incidence h f + z^2 * incidence l f - 2 * z * crossTerm l h f := by
  simp only [incidence, crossTerm, edge_square, sum_sub_distrib, sum_add_distrib,
    ← mul_sum]


end Energy

def countEnd (e : E → V) (x : V) : ℝ := ∑ i, mark {e i} x

theorem incidence_count (e : E → V) (f : V → ℂ) :
    incidence e f = ∑ x, countEnd e x * ‖f x‖^2 := by
  simp_rw [countEnd, sum_mul]
  rw [sum_comm]
  unfold incidence
  apply sum_congr rfl
  intro i _
  simp [mark]

/-- Every included vertex in the domain has `2*d` incident edges. No such
restriction is imposed off the support. -/
def Regular (D : Finset V) (l h : E → V) (d : ℝ) : Prop :=
  ∀ x ∈ D, countEnd l x + countEnd h x = 2*d

def UnitOn (D : Finset V) (f : V → ℂ) : Prop :=
  (∑ x, ‖f x‖^2) = 1 ∧ ∀ x ∉ D, f x = 0

theorem incidence_regular (D : Finset V) (l h : E → V) (d : ℝ)
    (reg : Regular D l h d) (f : V → ℂ) (uf : UnitOn D f) :
    incidence l f + incidence h f = 2*d := by
  rw [incidence_count, incidence_count, ← sum_add_distrib]
  calc
    _ = ∑ x, 2*d * ‖f x‖^2 := by
      apply sum_congr rfl
      intro x _
      by_cases hx : x ∈ D
      · rw [← add_mul, reg x hx]
      · simp [uf.2 x hx]
    _ = _ := by rw [← mul_sum, uf.1, mul_one]

/-- The diagonal expectation and the real adjacency expectation. -/
def X (d : ℝ) (h : E → V) (f : V → ℂ) := 1 - incidence h f / d
def Y (d : ℝ) (l h : E → V) (f : V → ℂ) := crossTerm l h f / d

theorem regular_disk (D : Finset V) (l h : E → V) (d : ℝ) (hd : 0 < d)
    (reg : Regular D l h d) (f : V → ℂ) (uf : UnitOn D f) :
    X d h f ^ 2 + Y d l h f ^ 2 ≤ 1 := by
  have he := incidence_regular D l h d reg f uf
  have ht := incidence_disk l h f
  rw [he, show (incidence l f - incidence h f) / 2 = d - incidence h f by linarith] at ht
  unfold X Y
  field_simp
  linarith

def b (z : ℝ) := (1-z^2)/(1+z^2)
def s (z : ℝ) := (2*z)/(1+z^2)

theorem circular (z : ℝ) : b z ^ 2 + s z ^ 2 = 1 := by
  unfold b s
  field_simp
  ring

private theorem diagonal_regular (D : Finset V) (l h : E → V) (d : ℝ) (hd : 0 < d)
    (reg : Regular D l h d) (f : V → ℂ) (uf : UnitOn D f) (z : ℝ) :
    (incidence h f + z^2 * incidence l f) / (1 + z^2) =
    d * (1 - b z * X d h f) := by
  have he := incidence_regular D l h d reg f uf
  rw [show incidence l f = 2*d - incidence h f by linarith]
  unfold b X
  field_simp
  ring

/-- Equality (4) for arbitrary complex unit vectors on a regular domain. -/
theorem regular_energy (D : Finset V) (l h : E → V) (d : ℝ) (hd : 0 < d)
    (reg : Regular D l h d) (f : V → ℂ) (uf : UnitOn D f) (z : ℝ) :
    (∑ i, ‖f (h i) - (z : ℂ) * f (l i)‖^2) =
    d * (1 + z^2) * (1 - b z * X d h f - s z * Y d l h f) := by
  rw [energy_identity]
  have he := incidence_regular D l h d reg f uf
  rw [show incidence l f = 2*d - incidence h f by linarith]
  unfold b s X Y
  field_simp
  ring

/-- Here `m x` is the square root of the unnormalised vertex mass. -/
def conductance (h : E → V) (m : V → ℝ) (z : ℝ) (i : E) :=
  (m (h i))^2 / (1 + z^2)

def signedMass (m R : V → ℝ) (q : ℝ) (x : V) := m x ^ 2 * (R x - q)

def returnMass (R : V → ℝ) (f : V → ℂ) := ∑ x, R x * ‖f x‖^2

private theorem mass_square (a b k z : ℝ) (ha : 0 < a) (hb : 0 < b)
    (x y : ℝ) (hk : k = b^2 / (1 + z^2)) (h : b = z * a) :
    k * ((x/a)^2 + (y/b)^2) = (y^2 + z^2*x^2)/(1+z^2) ∧
    2*k*(x/a)*(y/b) = s z * (x*y) := by
  rw [hk]
  unfold s
  constructor <;> field_simp <;> rw [h] <;> ring

/-- The weighted form of (3) after pulling the vertex masses into the
vector. There is no regularity assumption on the graph yet. -/
theorem weighted_discrepancy (D : Finset V) (l h : E → V) (m R : V → ℝ)
    (z q : ℝ) (hm : ∀ x, 0 < m x) (step : ∀ i, m (h i) = z * m (l i))
    (cuts : CutBound D l h (conductance h m z) (signedMass m R q))
    (f : V → ℂ) (uf : UnitOn D f) :
    (returnMass R f - q)^2 ≤
    ((incidence h f + z^2 * incidence l f)/(1+z^2))^2 -
    (s z * crossTerm l h f)^2 := by
  let g := fun x => ‖f x‖ / m x
  have hc : ∀ i, 0 ≤ conductance h m z i := by
    intro i
    unfold conductance
    positivity
  have hg : ∀ x ∉ D, g x = 0 := by
    intro x hx
    simp [g, uf.2 x hx]
  have hm' : (∑ x, signedMass m R q x * g x ^ 2) = returnMass R f - q := by
    calc
      _ = ∑ x, (R x * ‖f x‖^2 - q * ‖f x‖^2) := by
        apply sum_congr rfl
        intro x _
        have hh := hm x
        dsimp [signedMass, g]
        field_simp
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, uf.1, mul_one]; rfl
  have hEdge := fun i =>
    mass_square _ _ (conductance h m z i) z (hm (l i)) (hm (h i))
      ‖f (l i)‖ ‖f (h i)‖ rfl (step i)
  have he := cut_to_square D l h _ _ hc cuts g hg
  rw [hm'] at he
  have hdiag : (∑ i, conductance h m z i * (g (l i)^2 + g (h i)^2)) =
      (incidence h f + z^2 * incidence l f)/(1+z^2) := by
    unfold incidence
    rw [mul_sum, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [← div_eq_mul_inv]
    exact (hEdge i).1
  have hoff : (∑ i, 2*conductance h m z i * g (l i) * g (h i)) =
      s z * modulusTerm l h f := by
    unfold modulusTerm
    rw [mul_sum]
    exact sum_congr rfl (fun i _ => (hEdge i).2)
  rw [hdiag, hoff] at he
  refine he.trans (sub_le_sub_left ?_ _)
  rw [mul_pow, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hmz := pow_le_pow_left₀ (abs_nonneg _) (cross_le_modulus l h f) 2
  rwa [sq_abs] at hmz


/-- The squared estimate (3) for complex unit vectors on a regular domain.
Take `d = 3` for the cubic lattice and `d = 2` for its square control. -/
theorem joint_square (D : Finset V) (l h : E → V) (d : ℝ) (hd : 0 < d)
    (reg : Regular D l h d) (m R : V → ℝ)
    (z q : ℝ) (hm : ∀ x, 0 < m x) (step : ∀ i, m (h i) = z * m (l i))
    (cuts : CutBound D l h (conductance h m z) (signedMass m R q))
    (f : V → ℂ) (uf : UnitOn D f) :
    (returnMass R f - q)^2 ≤
    d^2 * ((1 - b z * X d h f)^2 - (1 - b z ^ 2) * Y d l h f ^ 2) := by
  have he := weighted_discrepancy D l h m R z q hm step cuts f uf
  rw [diagonal_regular D l h d hd reg f uf z] at he
  refine he.trans_eq ?_
  rw [show 1 - b z ^ 2 = s z ^ 2 by linarith [circular z]]
  unfold Y
  field_simp

theorem joint_bound (D : Finset V) (l h : E → V) (d : ℝ) (hd : 0 < d)
    (reg : Regular D l h d) (m R : V → ℝ)
    (z q : ℝ) (hm : ∀ x, 0 < m x) (step : ∀ i, m (h i) = z * m (l i))
    (cuts : CutBound D l h (conductance h m z) (signedMass m R q))
    (f : V → ℂ) (uf : UnitOn D f) :
    |returnMass R f - q| ≤
    d * Real.sqrt ((1 - b z * X d h f)^2 - (1 - b z ^ 2) * Y d l h f ^ 2) := by
  rw [mul_comm d, ← div_le_iff₀ hd]
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, sq_abs, div_le_iff₀ (by positivity), mul_comm _ (d^2)]
  exact joint_square D l h d hd reg m R z q hm step cuts f uf


section Closure

open Filter Topology

/-- Scalar inequalities obeyed by the three coordinates. -/
def Joint (d a q u v r : ℝ) : Prop :=
  u^2 + v^2 ≤ 1 ∧
  (r - q)^2 ≤ d^2 * ((1 - a * u)^2 - (1 - a^2) * v^2)

theorem joint_finite (D : Finset V) (l h : E → V) (d : ℝ) (hd : 0 < d)
    (reg : Regular D l h d) (m R : V → ℝ)
    (z q : ℝ) (hm : ∀ x, 0 < m x) (step : ∀ i, m (h i) = z * m (l i))
    (cuts : CutBound D l h (conductance h m z) (signedMass m R q))
    (f : V → ℂ) (uf : UnitOn D f) :
    Joint d (b z) q (X d h f) (Y d l h f) (returnMass R f) :=
  ⟨regular_disk D l h d hd reg f uf, joint_square D l h d hd reg m R z q hm step cuts f uf⟩

/-- The two inequalities survive taking limits of triples. The finite
test space may change along a sequence as only coordinates are used. -/
theorem joint_limit {d a q u v r : ℝ} {U Y R : ℕ → ℝ}
    (hu : Tendsto U atTop (𝓝 u)) (hv : Tendsto Y atTop (𝓝 v))
    (hr : Tendsto R atTop (𝓝 r)) (hj : ∀ n, Joint d a q (U n) (Y n) (R n)) :
    Joint d a q u v r := by
  constructor
  · exact le_of_tendsto_of_tendsto' ((hu.pow 2).add (hv.pow 2)) tendsto_const_nhds
      (fun n => (hj n).1)
  · exact le_of_tendsto_of_tendsto' ((hr.sub_const q).pow 2)
      ((((hu.const_mul a).const_sub 1).pow 2).sub
        ((hv.pow 2).const_mul (1 - a^2)) |>.const_mul (d^2))
      (fun n => (hj n).2)

/-- Contact in any direction compares the third coordinate directly to
the return parameter in the test direction. -/
theorem contact_estimate {d a q u v r : ℝ} (hd : 0 < d) (hj : Joint d a q u v r)
    (hcircle : u^2 + v^2 = 1) : |r-q| ≤ d * |u-a| := by
  have ht := hj.2
  rw [show v^2 = 1 - u^2 by linarith] at ht
  have hsq : (r-q)^2 ≤ (d * |u-a|)^2 := by
    rw [mul_pow, sq_abs]
    exact ht.trans_eq (by ring)
  simpa only [abs_of_nonneg (show 0 ≤ d * |u-a| by positivity)] using sq_le_sq.mp hsq

theorem unique_return {d a q v r : ℝ} (hd : 0 < d) (hj : Joint d a q a v r)
    (hcircle : a^2 + v^2 = 1) : r = q := by
  have h := contact_estimate hd hj hcircle
  simpa [sub_eq_zero] using h

/-- The support line can touch the closed disk at only one point. -/
theorem support_contact {a s u v : ℝ} (hs : a^2 + s^2 = 1)
    (hD : u^2 + v^2 ≤ 1) (he : a*u + s*v = 1) : u = a ∧ v = s := by
  constructor
  · nlinarith [sq_nonneg (v-s), sq_nonneg (u-a)]
  · nlinarith [sq_nonneg (v-s), sq_nonneg (u-a)]

/-- A saturating sequence has a unique limiting return coordinate. -/
theorem limit_unique_return {d a s q u v r : ℝ} {U Y R : ℕ → ℝ}
    (hd : 0 < d) (hs : a^2 + s^2 = 1)
    (hu : Tendsto U atTop (𝓝 u)) (hv : Tendsto Y atTop (𝓝 v))
    (hr : Tendsto R atTop (𝓝 r)) (hj : ∀ n, Joint d a q (U n) (Y n) (R n))
    (he : Tendsto (fun n => a * U n + s * Y n) atTop (𝓝 1)) :
    r = q := by
  have hl := joint_limit hu hv hr hj
  have ht := tendsto_nhds_unique ((hu.const_mul a).add (hv.const_mul s)) he
  obtain ⟨rfl,rfl⟩ := support_contact hs hl.1 ht
  exact unique_return hd hl hs

/-- Lipschitz bound from the existence of comparison triples for each
parameter. Existence for the Ising model is a separate input. -/
theorem return_lipschitz {d : ℝ} (hd : 0 < d) (q : ℝ → ℝ)
    (lift : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∃ v, a^2 + v^2 = 1 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, Joint d t (q t) a v (q a))
    {a t : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |q a - q t| ≤ d * |a-t| := by
  obtain ⟨v,hv,hj⟩ := lift a ha
  exact contact_estimate hd (hj t ht) hv

/-- Pointwise squared loss against the supporting line. -/
theorem loss_sq {d a s q u v r : ℝ} (hj : Joint d a q u v r)
    (hs : a^2 + s^2 = 1) :
    (r-q)^2 ≤ 2*d^2*(1-a*u-s*v) := by
  have hD := hj.1
  have ha : 0 ≤ 1-a*u-s*v := by nlinarith [sq_nonneg (u-a), sq_nonneg (v-s)]
  have hb : 1-a*u+s*v ≤ 2 := by nlinarith [sq_nonneg (u+a), sq_nonneg (v-s)]
  refine hj.2.trans ?_
  rw [show 1-a^2 = s^2 by linarith]
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb ha) (sq_nonneg d)
  linarith

/-- Lower bound for every trial vector with zero return, yielding the
pointwise constant `1/(4*d^2)` in (7). -/
theorem killed_gap {d a s q u v : ℝ} (hd : 0 < d) (hj : Joint d a q u v 0)
    (hs : a^2 + s^2 = 1) :
    q^2/(4*d^2) ≤ 1 - (1+a*u+s*v)/2 := by
  have ht := loss_sq hj hs
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Upper bound on the supporting affine functional with a return field.
A contact triple realizes the matching first-order lower bound. -/
theorem field_upper {d a s q u v r : ℝ} (hd : 0 < d) (hj : Joint d a q u v r)
    (hs : a^2 + s^2 = 1) (t : ℝ) :
    a*u+s*v+t*r ≤ 1+t*q+(d^2*t^2)/2 := by
  have ht := loss_sq hj hs
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  linarith [sq_nonneg (r-q-d^2*t)]


/-- Saturation forces return convergence even with no a priori convergence
of the individual coordinates. -/
theorem return_convergence {d a s q : ℝ} {U Y R : ℕ → ℝ}
    (hs : a^2 + s^2 = 1) (hj : ∀ n, Joint d a q (U n) (Y n) (R n))
    (he : Tendsto (fun n => a * U n + s * Y n) atTop (𝓝 1)) :
    Tendsto R atTop (𝓝 q) := by
  have hh : Tendsto (fun n => 2*d^2*(1 - (a*U n+s*Y n))) atTop (𝓝 0) := by
    simpa using (he.const_sub 1).const_mul (2*d^2)
  have ht : Tendsto (fun n => (R n - q)^2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun n => sq_nonneg _) ?_
    intro n
    simpa only [← sub_sub] using loss_sq (hj n) hs
  have ht' : Tendsto (fun n => |R n - q|) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using ht.sqrt
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.dist_eq] using ht'

end Closure

/-- Weighted indicator trial. The local energy counts exactly the crossing
edges. `k` can be chosen to normalize the vector. -/
def trial (S : Finset V) (m : V → ℝ) (k : ℝ) (x : V) : ℂ :=
  ((k * m x * mark S x : ℝ) : ℂ)

omit [Fintype V] in
theorem indicator_energy (S : Finset V) (l h : E → V) (m : V → ℝ)
    (z k : ℝ) (step : ∀ i, m (h i) = z * m (l i)) :
    (∑ i, ‖trial S m k (h i) - (z : ℂ) * trial S m k (l i)‖^2) =
    (1+z^2)*k^2 * ∑ i, conductance h m z i * |mark S (l i) - mark S (h i)| := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  unfold trial conductance
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  by_cases hl : l i ∈ S <;> by_cases hh : h i ∈ S <;>
    simp [mark, hl, hh, step i]
  all_goals field_simp
  all_goals ring

end WormEnergy

namespace WormEnergy

/-- Sharpness from the empty-graph singleton. Here `q` uses activity `t`,
and `bond` is the one-bond lower estimate for susceptibility in reciprocal
form. The parameter `k` is the coordination number. -/
theorem singleton_sharp {k : ℝ} (hk : 0 < k) {q : ℝ → ℝ}
    (bond : ∀ t : ℝ, 0 < t → t < 1 → q t ≤ 1 / (1 + k*t))
    {c : ℝ} (cut : ∀ t : ℝ, 0 < t → t < 1 → 1 - q t ≤ c * (k*t / (1+t))) :
    1 ≤ c := by
  by_contra! hc
  let t := min ((1-c)/k) (1/2)
  have ht : 0 < t := lt_min (div_pos (sub_pos.mpr hc) hk) (by norm_num)
  have hu : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hs : t * k ≤ 1-c := (le_div_iff₀ hk).mp (min_le_left _ _)
  have h : k*t / (1+k*t) ≤ c * (k*t / (1+t)) := by
    refine le_trans ?_ (cut t ht hu)
    rw [show k*t / (1+k*t) = 1 - 1 / (1+k*t) by field_simp; ring]
    exact sub_le_sub_left (bond t ht hu) 1
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)] at h
  have ht' : 1 + t ≤ c * (1+k*t) := by
    apply le_of_mul_le_mul_left _ (mul_pos hk ht)
    linarith
  nlinarith [mul_lt_mul_of_pos_right hc (mul_pos hk ht)]

/-- A uniform cut coefficient in the cubic model must be at least one. -/
theorem cubic_cut_sharp {q : ℝ → ℝ}
    (bond : ∀ t : ℝ, 0 < t → t < 1 → q t ≤ 1 / (1 + 6*t))
    {c : ℝ} (cut : ∀ t : ℝ, 0 < t → t < 1 → 1 - q t ≤ c * (6*t / (1+t))) :
    1 ≤ c := singleton_sharp (by norm_num : (0 : ℝ) < 6) bond cut

/-- Already the one-sided estimate relative to `b=1` forces the cubic
Lipschitz constant to be at least three. -/
theorem cubic_lipschitz_sharp {q : ℝ → ℝ}
    (bond : ∀ t : ℝ, 0 < t → t < 1 → q t ≤ 1 / (1 + 6*t))
    {L : ℝ} (lip : ∀ t : ℝ, 0 < t → t < 1 → 1 - q t ≤ L * (1 - (1-t)/(1+t))) :
    3 ≤ L := by
  suffices 1 ≤ L / 3 by linarith
  apply cubic_cut_sharp bond
  intro t ht hu
  refine (lip t ht hu).trans_eq ?_
  field_simp
  ring

end WormEnergy

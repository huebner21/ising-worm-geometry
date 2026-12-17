import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

/-! Finite two-colour exchange for arbitrary finite sets of edges.
The prefix selector at a fixed oriented step depends only on the XOR of
the two inputs. The path algorithm and its parity hypotheses are external. -/
namespace Worm.Exchange
open scoped symmDiff
open Finset
variable {E V : Type*} [DecidableEq E] [DecidableEq V]

def swap (p : Finset E → Finset E) (x : Finset E × Finset E) :=
  let J := p (x.1 ∆ x.2)
  (x.1 ∆ J, x.2 ∆ J)

theorem invariant (F H J : Finset E) :
    (F ∆ J) ∆ (H ∆ J) = F ∆ H := by
  ext e
  simp only [mem_symmDiff]
  tauto

theorem involution (p : Finset E → Finset E) : Function.Involutive (swap p) := by
  rintro ⟨F,H⟩
  have twice (X J : Finset E) : X ∆ J ∆ J = X := by
    ext e
    simp only [mem_symmDiff]
    tauto
  simp only [swap, invariant, twice]

theorem total_edges {F H J : Finset E} (h : J ⊆ F ∆ H) :
    (F ∆ J).card + (H ∆ J).card = F.card + H.card := by
  have hu : (F ∆ J) ∪ (H ∆ J) = F ∪ H := by
    ext e
    have hh := @h e
    simp only [mem_union, mem_symmDiff] at hh ⊢
    tauto
  have hi : (F ∆ J) ∩ (H ∆ J) = F ∩ H := by
    ext e
    have hh := @h e
    simp only [mem_inter, mem_symmDiff] at hh ⊢
    tauto
  rw [← card_union_add_card_inter, hu, hi, card_union_add_card_inter]

theorem mass (t : ℝ) (p : Finset E → Finset E) (x : Finset E × Finset E)
    (hp : p (x.1 ∆ x.2) ⊆ x.1 ∆ x.2) :
    t^(swap p x).1.card * t^(swap p x).2.card = t^x.1.card * t^x.2.card := by
  simp only [swap, ← pow_add, total_edges hp]

theorem boundary_swap (d : Finset E → Finset V)
    (xorLaw : ∀ F H, d (F ∆ H) = d F ∆ d H)
    (F H J : Finset E) (path : d J = d (F ∆ H)) :
    d (F ∆ J) = d H ∧ d (H ∆ J) = d F := by
  rw [xorLaw F J, xorLaw H J, path, xorLaw F H]
  constructor <;> ext v <;> simp only [mem_symmDiff] <;> tauto

/-- At fixed first colour the second colour recovers the input, without
a multiplicity constant. The sets are finite but E need not be finite. -/
theorem charge (p : Finset E → Finset E)
    (s : Finset (Finset E × Finset E)) (F : Finset E) (T : Finset (Finset E))
    (hf : ∀ x ∈ s, (swap p x).1 = F)
    (hs : ∀ x ∈ s, (swap p x).2 ∈ T)
    (hp : ∀ x ∈ s, p (x.1 ∆ x.2) ⊆ x.1 ∆ x.2)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ x ∈ s, (t^x.1.card * t^x.2.card) ≤ t^F.card * ∑ H ∈ T, t^H.card := by
  let g := fun x => (swap p x).2
  have hi : Set.InjOn g s := by
    intro x hx y hy he
    apply (involution p).injective
    exact Prod.ext ((hf x hx).trans (hf y hy).symm) he
  have hsub : s.image g ⊆ T := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact hs x hx
  calc
    _ = t^F.card * ∑ H ∈ s.image g, t^H.card := by
      rw [sum_image hi, mul_sum]
      apply sum_congr rfl
      intro x hx
      rw [← mass t p x (hp x hx), hf x hx]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)) (by positivity)

theorem occupied_charge (e : E) (H : Finset E) (he : e ∈ H) (t : ℝ) :
    t^H.card = t * t^(H.erase e).card := by
  rw [← card_erase_add_one he, pow_succ, mul_comm]

end Worm.Exchange

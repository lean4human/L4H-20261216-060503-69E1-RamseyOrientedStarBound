import FiniteAllocation

namespace OrientedStar
open Finset
open scoped Classical

variable {n m : ℕ} (center : Fin n) (src dst : Fin m → Fin n)

abbrev Leaf := {x : Fin n // x ≠ center}

def leafOfArc (a : Fin m) : Fin n := if src a = center then dst a else src a

theorem leafOfArc_ne (_hc : ∀ a, src a = center ∨ dst a = center)
    (hlt : ∀ a, src a < dst a) (a : Fin m) : leafOfArc center src dst a ≠ center := by
  unfold leafOfArc
  split_ifs with h
  · intro hf
    have hlt := hlt a
    rw [h,hf] at hlt
    exact (lt_irrefl _ hlt)
  · exact h

def leafIndex (hc : ∀ a, src a = center ∨ dst a = center)
    (hlt : ∀ a, src a < dst a) (a : Fin m) : Leaf center :=
  ⟨leafOfArc center src dst a, leafOfArc_ne center src dst hc hlt a⟩

theorem arc_endpoints (hc : ∀ a, src a = center ∨ dst a = center)
    (hlt : ∀ a, src a < dst a) (a : Fin m) :
    (src a = center ∧ dst a = (leafIndex center src dst hc hlt a).val ∧
      center < (leafIndex center src dst hc hlt a).val) ∨
    (dst a = center ∧ src a = (leafIndex center src dst hc hlt a).val ∧
      (leafIndex center src dst hc hlt a).val < center) := by
  by_cases h : src a = center
  · left
    refine ⟨h,?_,?_⟩
    · simp [leafIndex,leafOfArc,h]
    · simpa [leafIndex,leafOfArc,h] using h ▸ hlt a
  · have hd := (hc a).resolve_left h
    right
    refine ⟨hd,?_,?_⟩
    · simp [leafIndex,leafOfArc,h]
    · simpa [leafIndex,leafOfArc,h] using hd ▸ hlt a

theorem sum_leaf_fibers {n m : ℕ} {center : Fin n} (l : Fin m → Leaf center)
    (internal : Fin m → ℕ) :
    ∑ x : Leaf center, ∑ a ∈ univ.filter (fun a => l a = x), internal a = ∑ a, internal a := by
  classical
  simpa using (sum_fiberwise_eq_sum_filter (univ : Finset (Fin m))
    (univ : Finset (Leaf center)) l internal)

theorem two_budgets {n m : ℕ} (center : Fin n) (l : Fin m → Leaf center)
    (internal : Fin m → ℕ) :
    let size := fun x : Leaf center => 2*(∑ a ∈ univ.filter (fun a => l a = x), internal a)+1
    (∑ x : Leaf center, if x.val < center then size x else 0) +
      (∑ x : Leaf center, if x.val < center then 0 else size x) <
      2*(n+∑ a, internal a) := by
  classical
  dsimp only
  rw [← sum_add_distrib]
  have he (x : Leaf center) :
      ((if x.val < center then 2*(∑ a ∈ univ.filter (fun a => l a = x), internal a)+1 else 0) +
      (if x.val < center then 0 else 2*(∑ a ∈ univ.filter (fun a => l a = x), internal a)+1)) =
      2*(∑ a ∈ univ.filter (fun a => l a = x), internal a)+1 := by
    split_ifs <;> simp
  simp only [he,sum_add_distrib,← mul_sum,sum_leaf_fibers,sum_const,card_univ,nsmul_eq_mul,mul_one]
  have hc : Fintype.card (Leaf center) ≤ n := by
    simpa using (Fintype.card_le_of_injective (fun x : Leaf center => x.val) Subtype.val_injective)
  change 2 * (∑ a, internal a) + Fintype.card (Leaf center) < 2 * (n + ∑ a, internal a)
  have hn := center.isLt
  omega

end OrientedStar

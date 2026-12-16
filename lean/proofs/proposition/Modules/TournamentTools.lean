import Target
import Mathlib.Tactic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod

namespace OrientedStar

open Finset
open scoped Classical

theorem tournament_directed {N : ℕ} {r : Fin N → Fin N → Prop}
    (h : ramseyIsTournament r) {x y : Fin N} (hxy : x ≠ y) : r x y ∨ r y x := by
  by_cases h' : r y x
  · exact Or.inr h'
  · exact Or.inl ((h.2 x y hxy).mpr h')

theorem indegrees_sum {N : ℕ} (r : Fin N → Fin N → Prop)
    (hr : ramseyIsTournament r) (S : Finset (Fin N)) :
    2 * ∑ v ∈ S, (S.filter fun u => r u v).card = S.card * (S.card-1) := by
  classical
  have swap : (∑ v ∈ S, (S.filter fun u => r v u).card) =
      ∑ v ∈ S, (S.filter fun u => r u v).card := by
    simp only [card_filter]
    exact sum_comm
  have pair (v : Fin N) (hv : v ∈ S) :
      (S.filter fun u => r u v).card + (S.filter fun u => r v u).card = S.card-1 := by
    have hd : Disjoint (S.filter fun u => r u v) (S.filter fun u => r v u) := by
      apply disjoint_left.mpr
      intro u h₁ h₂
      have hu := (mem_filter.mp h₁).2
      have hu' := (mem_filter.mp h₂).2
      have hne : u ≠ v := fun he => hr.1 _ (he ▸ hu)
      exact (hr.2 u v hne).mp hu hu'
    have he : (S.filter fun u => r u v) ∪ (S.filter fun u => r v u) = S.erase v := by
      ext u
      simp only [mem_union, mem_filter, mem_erase]
      constructor
      · rintro (⟨hu,h'⟩ | ⟨hu,h'⟩)
        · exact ⟨fun he => hr.1 _ (he ▸ h'),hu⟩
        · exact ⟨fun he => hr.1 _ (he ▸ h'),hu⟩
      · rintro ⟨hne,hu⟩
        exact (tournament_directed hr hne).imp (fun hh => ⟨hu,hh⟩) (fun hh => ⟨hu,hh⟩)
    rw [← card_union_of_disjoint hd, he, card_erase_of_mem hv]
  rw [two_mul]
  have hh := sum_congr (s₁ := S) (s₂ := S) rfl pair
  rwa [sum_add_distrib, swap, sum_const, smul_eq_mul] at hh

theorem reversed_tournament {N : ℕ} {r : Fin N → Fin N → Prop}
    (h : ramseyIsTournament r) : ramseyIsTournament (fun x y => r y x) := by
  exact ⟨h.1, fun _ _ hne => h.2 _ _ hne.symm⟩

theorem low_indegree_card {N k : ℕ} {r : Fin N → Fin N → Prop}
    (hr : ramseyIsTournament r) (S : Finset (Fin N))
    (hS : ∀ v ∈ S, ((univ : Finset (Fin N)).filter fun u => r u v).card < k) :
    S.card ≤ 2*k := by
  classical
  by_contra! hn
  have hk : 0 < k := by
    obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < S.card)
    have := hS v hv
    omega
  have hsum : (∑ v ∈ S, (S.filter fun u => r u v).card) ≤ S.card*(k-1) := by
    rw [← show (∑ _v ∈ S, (k-1)) = S.card*(k-1) by simp]
    apply sum_le_sum
    intro v hv
    have hb := (card_le_card (s := S.filter fun u => r u v) (t := univ.filter fun u => r u v)
      (filter_subset_filter _ (subset_univ S))).trans_lt (hS v hv)
    omega
  have he := indegrees_sum r hr S
  have hlt := Nat.mul_lt_mul_of_pos_left (show 2*(k-1) < S.card-1 by omega)
    (show 0 < S.card by omega)
  nlinarith only [he,hsum,hlt]

theorem exists_sink_with_enough {N k : ℕ} {r : Fin N → Fin N → Prop}
    (hr : ramseyIsTournament r) (S : Finset (Fin N)) (hS : 2*k+1 ≤ S.card) :
    ∃ v ∈ S, k ≤ (S.filter fun u => r u v).card := by
  classical
  by_contra! hn
  have hsum : ∑ v ∈ S, (S.filter fun u => r u v).card ≤ S.card*(k-1) := by
    rw [← show (∑ _v ∈ S, (k-1)) = S.card*(k-1) by simp]
    exact sum_le_sum fun v hv => by have := hn v hv; omega
  have hk : 0 < k := by
    obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < S.card)
    have := hn v hv
    omega
  have he := indegrees_sum r hr S
  have hlt := Nat.mul_lt_mul_of_pos_left (show 2*(k-1) < S.card-1 by omega)
    (show 0 < S.card by omega)
  nlinarith only [he,hsum,hlt]

theorem center_degree {N I O : ℕ} {r : Fin N → Fin N → Prop}
    (hr : ramseyIsTournament r) (h : 2*I+2*O < N) :
    ∃ c : Fin N, I ≤ ((univ : Finset (Fin N)).filter fun x => r x c).card ∧
      O ≤ ((univ : Finset (Fin N)).filter fun x => r c x).card := by
  classical
  let Sin := (univ : Finset (Fin N)).filter
    fun v => ((univ : Finset (Fin N)).filter fun u => r u v).card < I
  let Sout := (univ : Finset (Fin N)).filter
    fun v => ((univ : Finset (Fin N)).filter fun u => r v u).card < O
  have hI : Sin.card ≤ 2*I := low_indegree_card hr Sin fun v hv => (mem_filter.mp hv).2
  have hO : Sout.card ≤ 2*O := low_indegree_card (reversed_tournament hr) Sout
    fun v hv => (mem_filter.mp hv).2
  by_contra! hn
  have hU : univ ⊆ Sin ∪ Sout := by
    intro v hv
    simp only [Sin, Sout, mem_union, mem_filter, mem_univ, true_and]
    by_cases hh : ((univ : Finset (Fin N)).filter fun u => r u v).card < I
    · exact Or.inl hh
    · exact Or.inr (hn v (by omega))
  have hb := (card_le_card hU).trans (card_union_le Sin Sout)
  simp only [card_univ, Fintype.card_fin] at hb
  omega

end OrientedStar

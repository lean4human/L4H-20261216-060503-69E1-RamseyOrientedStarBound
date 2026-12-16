import TournamentPath

namespace OrientedStar
open Finset

theorem allocate_subsets {I V : Type*} [DecidableEq I] [DecidableEq V] (indices : Finset I)
    (S : Finset V) (size : I → ℕ) (hs : ∑ i ∈ indices, size i ≤ S.card) :
    ∃ blocks : I → Finset V,
      (∀ i ∈ indices, blocks i ⊆ S ∧ (blocks i).card = size i) ∧
      ∀ i ∈ indices, ∀ j ∈ indices, i ≠ j → Disjoint (blocks i) (blocks j) := by
  induction indices using Finset.induction_on generalizing S with
  | empty => exact ⟨fun _ => ∅,by simp,by simp⟩
  | insert i indices hi ih =>
    rw [sum_insert hi] at hs
    obtain ⟨Bi,hBi,hci⟩ := exists_subset_card_eq (show size i ≤ S.card by omega)
    have hb := card_sdiff_add_card_eq_card hBi
    obtain ⟨block,hblock,hdisj⟩ := ih (S \ Bi) (by omega)
    let B := Function.update block i Bi
    refine ⟨B, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa [B] using And.intro hBi hci
      · have hji : j ≠ i := fun h => hi (h ▸ hj)
        simpa [B, Function.update_of_ne hji] using
          And.intro ((hblock j hj).1.trans sdiff_subset) (hblock j hj).2
    · intro j hj k hk hne
      rcases mem_insert.mp hj with hji | hj'
      · subst j
        have hk' : k ∈ indices := (mem_insert.mp hk).resolve_left hne.symm
        have h : Disjoint Bi (block k) :=
          disjoint_left.mpr (fun _ hm hn => (mem_sdiff.mp ((hblock k hk').1 hn)).2 hm)
        simpa [B,Function.update_of_ne hne.symm] using h
      · rcases mem_insert.mp hk with hki | hk'
        · subst k
          have h : Disjoint (block j) Bi :=
            disjoint_left.mpr (fun _ hm hn => (mem_sdiff.mp ((hblock j hj').1 hm)).2 hn)
          simpa [B,Function.update_of_ne hne] using h
        · have hji : j ≠ i := fun h => hi (h ▸ hj')
          have hki : k ≠ i := fun h => hi (h ▸ hk')
          simpa [B,Function.update_of_ne hji,Function.update_of_ne hki] using hdisj j hj' k hk' hne

theorem weighted_allocations {I : Type*} [Fintype I] [DecidableEq I] {V : Type*}
    [DecidableEq V] (S : Finset V) (size : I → ℕ) (hs : ∑ i, size i ≤ S.card) :
    ∃ blocks : I → Finset V,
      (∀ i, blocks i ⊆ S ∧ (blocks i).card = size i) ∧
      (∀ i j, i ≠ j → Disjoint (blocks i) (blocks j)) := by
  obtain ⟨B,hB,hdisj⟩ := allocate_subsets univ S size hs
  exact ⟨B, fun i => hB i (mem_univ _), fun i j => hdisj i (mem_univ _) j (mem_univ _)⟩

end OrientedStar

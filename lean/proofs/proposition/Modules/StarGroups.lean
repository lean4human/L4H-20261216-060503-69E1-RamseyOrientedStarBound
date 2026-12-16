import StarData

namespace OrientedStar
open Finset
open scoped Classical

theorem allocate_sides {N : ℕ} {r : Fin N → Fin N → Prop}
    (hr : ramseyIsTournament r) {I : Type*} [Fintype I] [DecidableEq I]
    (toward : I → Prop) [DecidablePred toward] (size : I → ℕ)
    (h : 2*(∑ i, if toward i then size i else 0)+2*(∑ i, if toward i then 0 else size i)<N) :
    ∃ z : Fin N, ∃ S : I → Finset (Fin N),
      (∀ i, (S i).card = size i) ∧
      (∀ i v, v ∈ S i → v ≠ z ∧ if toward i then r v z else r z v) ∧
      ∀ i j, i ≠ j → Disjoint (S i) (S j) := by
  classical
  obtain ⟨z,hin,hout⟩ := center_degree hr h
  obtain ⟨A,hA,hdisA⟩ := weighted_allocations _ (fun i => if toward i then size i else 0) hin
  obtain ⟨B,hB,hdisB⟩ := weighted_allocations _ (fun i => if toward i then 0 else size i) hout
  let S (i : I) := if toward i then A i else B i
  have hdisjoint (i j : I) : Disjoint (A i) (B j) := by
    apply disjoint_left.mpr
    intro v hv hw
    have ha := (mem_filter.mp ((hA i).1 hv)).2
    have hb := (mem_filter.mp ((hB j).1 hw)).2
    have hne : v ≠ z := fun he => hr.1 _ (he ▸ ha)
    exact (hr.2 _ _ hne).mp ha hb
  refine ⟨z,S,?_,?_,?_⟩
  · intro i
    by_cases hi : toward i
    · simpa only [S,ite_eq_left hi] using (hA i).2
    · simpa only [S,ite_eq_right hi] using (hB i).2
  · intro i v hv
    by_cases hi : toward i
    · have he := (mem_filter.mp ((hA i).1 (by simpa [S,hi] using hv))).2
      simpa only [ite_eq_left hi] using (And.intro (fun heq : v = z => hr.1 _ (heq ▸ he)) he)
    · have he := (mem_filter.mp ((hB i).1 (by simpa [S,hi] using hv))).2
      simpa only [ite_eq_right hi] using (And.intro (fun heq : v = z => hr.1 _ (heq ▸ he)) he)
  · intro i j hij
    by_cases hi : toward i <;> by_cases hj : toward j
    · simpa [S,hi,hj] using hdisA i j hij
    · simpa [S,hi,hj] using hdisjoint i j
    · simpa [S,hi,hj] using (hdisjoint j i).symm
    · simpa [S,hi,hj] using hdisB i j hij

theorem leaf_paths {N : ℕ} {r : Fin N → Fin N → Prop} (hr : ramseyIsTournament r)
    {I : Type*} [Fintype I] [DecidableEq I] (size : I → ℕ)
    (S : Finset (Fin N)) (hS : 2*(∑ i, size i)+1 ≤ S.card) (toward : Bool) :
    ∃ v ∈ S, ∃ path : ∀ a : I, Fin (size a) ↪ Fin N,
      (∀ a j, path a j ∈ S ∧ path a j ≠ v ∧ if toward then r v (path a j) else r (path a j) v) ∧
      (∀ a b, a ≠ b → ∀ i j, path a i ≠ path b j) ∧
      ∀ a j (hj : j+1 < size a), r (path a ⟨j,by omega⟩) (path a ⟨j+1,hj⟩) := by
  classical
  let t (a b : Fin N) := if toward then r b a else r a b
  have ht : ramseyIsTournament t := by
    cases toward
    · exact hr
    · exact reversed_tournament hr
  obtain ⟨v,hv,hd⟩ := exists_sink_with_enough ht S hS
  let A := S.filter (fun u => t u v)
  have hd' : ∑ i, size i ≤ A.card := by
    unfold A
    convert hd using 2 <;> congr
  obtain ⟨B,hB,hdis⟩ := weighted_allocations A size hd'
  choose E hE hw using fun a => enumerate_path hr (B a) (hB a).2
  refine ⟨v,hv,E,?_,?_,hw⟩
  · intro a i
    have hi : E a i ∈ A := (hB a).1 (hE a i)
    have hmem := mem_filter.mp hi
    refine ⟨hmem.1, ?_, hmem.2⟩
    intro he
    exact ht.1 _ (he ▸ hmem.2)
  · intro a b hne i j he
    exact (disjoint_left.mp (hdis a b hne)) (hE a i) (he.symm ▸ hE b j)

end OrientedStar

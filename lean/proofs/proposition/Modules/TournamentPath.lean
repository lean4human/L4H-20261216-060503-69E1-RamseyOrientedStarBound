import TournamentTools
import Mathlib.Data.List.Chain
import Mathlib.Data.List.NodupEquivFin

namespace OrientedStar
open Finset

theorem insert_in_path {N : ℕ} {r : Fin N → Fin N → Prop}
    (hr : ramseyIsTournament r) (v : Fin N) (l : List (Fin N))
    (hv : v ∉ l) (hp : l.IsChain r) :
    ∃ l' : List (Fin N), l'.Perm (v :: l) ∧ l'.IsChain r ∧
      (l'.head? = l.head? ∨ l'.head? = some v) := by
  induction l with
  | nil =>
    exact ⟨[v],List.Perm.refl _,List.IsChain.singleton _,Or.inr rfl⟩
  | cons a l ih =>
    by_cases hva : r v a
    · exact ⟨v :: a :: l,List.Perm.refl _,List.isChain_cons_cons.mpr ⟨hva,hp⟩,Or.inr rfl⟩
    have hav : r a v := (hr.2 a v (by
      intro h
      apply hv
      rw [← h]
      simp)).mpr hva
    obtain ⟨l',hl',hc,hh⟩ := ih (fun h => hv (List.mem_cons_of_mem _ h)) hp.tail
    refine ⟨a :: l', (hl'.cons a).trans (List.Perm.swap _ _ _), ?_, Or.inl rfl⟩
    apply List.IsChain.cons hc
    intro y hy
    rcases hh with he | he
    · rw [he] at hy
      exact (List.isChain_cons.mp hp).1 y hy
    · rw [he] at hy
      have hy' : v = y := by simpa using hy
      exact hy' ▸ hav

theorem tournament_path {N : ℕ} {r : Fin N → Fin N → Prop} (hr : ramseyIsTournament r)
    (S : Finset (Fin N)) :
    ∃ l : List (Fin N), l.Nodup ∧ l.toFinset = S ∧ l.IsChain r := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp,List.IsChain.nil⟩
  | insert v S hv ih =>
    obtain ⟨l,hn,he,hc⟩ := ih
    have hl : v ∉ l := by
      intro h
      exact hv (he ▸ List.mem_toFinset.mpr h)
    obtain ⟨l',hp,hc',_⟩ := insert_in_path hr v l hl hc
    refine ⟨l',hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨hl,hn⟩),?_,hc'⟩
    ext w
    simpa [he, List.mem_cons, ← List.mem_toFinset] using (hp.mem_iff (a := w))

theorem enumerate_path {N k : ℕ} {r : Fin N → Fin N → Prop} (hr : ramseyIsTournament r)
    (S : Finset (Fin N)) (hS : S.card = k) :
    ∃ e : Fin k ↪ Fin N, (∀ i, e i ∈ S) ∧
      ∀ j (hj : j+1 < k), r (e ⟨j,by omega⟩) (e ⟨j+1,hj⟩) := by
  obtain ⟨l,hn,he,hc⟩ := tournament_path hr S
  have hlen : l.length = k := by
    simpa only [← he, List.toFinset_card_of_nodup hn] using hS
  rw [← hlen]
  refine ⟨⟨l.get, (List.nodup_iff_injective_get).mp hn⟩,fun i => he ▸ List.mem_toFinset.mpr
    (List.get_mem l i),?_⟩
  intro j hj
  exact (List.isChain_iff_getElem.mp hc) j hj

end OrientedStar

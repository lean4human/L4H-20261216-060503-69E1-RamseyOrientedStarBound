import StarGroups

namespace OrientedStar
open Finset
open scoped Classical

theorem assemble_star {n m N : ℕ} (internal : Fin m → ℕ) (src dst : Fin m → Fin n)
    (hcpos : ∀ a, 1 ≤ internal a) (horder : ∀ a, src a < dst a) (center : Fin n)
    (hstar : ∀ a, src a = center ∨ dst a = center)
    {r : Fin N → Fin N → Prop} (hc : Fin N)
    (leaf : Leaf center → Fin N) (path : ∀ a, Fin (internal a) ↪ Fin N)
    (hleaf : Function.Injective leaf) (hlc : ∀ x, leaf x ≠ hc)
    (hpc : ∀ a j, path a j ≠ hc)
    (hpl : ∀ a j x, path a j ≠ leaf x)
    (hpp : ∀ a b, a ≠ b → ∀ i j, path a i ≠ path b j)
    (hchain : ∀ a j (hj : j+1 < internal a), r (path a ⟨j,by omega⟩) (path a ⟨j+1,hj⟩))
    (hfirst : ∀ a, let x := leafIndex center src dst hstar horder a
      let y := path a ⟨0,by have := hcpos a; omega⟩
      if x.val < center then r (leaf x) y else r hc y)
    (hlast : ∀ a, let x := leafIndex center src dst hstar horder a
      let y := path a ⟨internal a-1,by have := hcpos a; omega⟩
      if x.val < center then r y hc else r y (leaf x)) :
    ramseyContainsSubdivision internal src dst r := by
  let root (i : Fin n) := if h : i = center then hc else leaf ⟨i,h⟩
  have root_center : root center = hc := dite_eq_left rfl
  have root_leaf (x : Leaf center) : root x.val = leaf x := dite_eq_right x.2
  have root_inj : Function.Injective root := by
    intro a b he
    by_cases ha : a = center
    · subst a
      by_contra hb'
      have hb : b ≠ center := Ne.symm hb'
      rw [root_center, root_leaf ⟨b,hb⟩] at he
      exact hlc ⟨b,hb⟩ he.symm
    · by_cases hb : b = center
      · subst b
        rw [root_leaf ⟨a,ha⟩, root_center] at he
        exact False.elim (hlc ⟨a,ha⟩ he)
      · rw [root_leaf ⟨a,ha⟩, root_leaf ⟨b,hb⟩] at he
        exact congrArg Subtype.val (hleaf he)
  let e : ramseySubdivisionVertex n m internal → Fin N := Sum.elim root (fun p => path p.1 p.2)
  have hne (a : Fin m) (i : Fin (internal a)) (j : Fin n) : path a i ≠ root j := by
    by_cases hj : j = center
    · subst j
      rw [root_center]
      exact hpc a i
    · rw [root_leaf ⟨j,hj⟩]
      exact hpl a i ⟨j,hj⟩
  have he : Function.Injective e := by
    rintro (a | ⟨a,i⟩) (b | ⟨b,j⟩) h
    · exact congrArg Sum.inl (root_inj h)
    · exact False.elim (hne b j a h.symm)
    · exact False.elim (hne a i b h)
    · by_cases hab : a = b
      · subst b
        exact congrArg (fun t => Sum.inr (Sigma.mk a t)) ((path a).injective h)
      · exact False.elim (hpp a b hab i j h)
  refine ⟨⟨e,he⟩,?_⟩
  intro a j hj
  let x := leafIndex center src dst hstar horder a
  have hlen := hcpos a
  have h₀ : r (root (src a)) (path a ⟨0,by omega⟩) := by
    rcases arc_endpoints center src dst hstar horder a with ⟨ha,hb,hd⟩ | ⟨ha,hb,hd⟩
    · rw [ha,root_center]
      have h := hfirst a
      dsimp only at h
      rwa [ite_eq_right (not_lt_of_ge hd.le)] at h
    · have h := hfirst a
      dsimp only at h
      rw [hb, root_leaf x]
      rwa [ite_eq_left hd] at h
  have h₁ : r (path a ⟨internal a-1,by omega⟩) (root (dst a)) := by
    rcases arc_endpoints center src dst hstar horder a with ⟨ha,hb,hd⟩ | ⟨ha,hb,hd⟩
    · rw [hb,root_leaf x]
      have h := hlast a
      dsimp only at h
      rwa [ite_eq_right (not_lt_of_ge hd.le)] at h
    · have h := hlast a
      dsimp only at h
      rw [ha, root_center]
      rwa [ite_eq_left hd] at h
  change r (e (ramseySubdivisionWalkVertex src dst a j))
    (e (ramseySubdivisionWalkVertex src dst a (j+1)))
  rcases Nat.eq_zero_or_pos j with rfl | hj₀
  · simpa [ramseySubdivisionWalkVertex,e,show 0 < internal a by omega] using h₀
  have hprev : j-1 < internal a := by omega
  by_cases hmid : j < internal a
  · have h' := hchain a (j-1) (by omega)
    have hj' : j-1+1 = j := by omega
    simpa [ramseySubdivisionWalkVertex,e,show j ≠ 0 by omega, hprev,hmid,hj'] using h'
  · have hlast' : j = internal a := by omega
    have hpos : 0 < internal a := by omega
    simpa [ramseySubdivisionWalkVertex,e,hlast',hpos.ne',hpos,
      show internal a - 1 < internal a by omega] using h₁

end OrientedStar

import StarEmbedding

namespace OrientedStar
open Finset
open scoped Classical

theorem star_bound : ramseyOrientedStarBound := by
  intro n m internal src dst hlen horder hshape
  dsimp only
  intro r hr
  obtain ⟨center,hstar,_⟩ := hshape
  let l := leafIndex center src dst hstar horder
  let Arcs (x : Leaf center) := {a : Fin m // l a = x}
  let size (x : Leaf center) : ℕ := 2*(∑ a : Arcs x, internal a.val)+1
  let toward (x : Leaf center) : Prop := x.val < center
  have size_eq (x : Leaf center) :
      size x = 2*(∑ a ∈ univ.filter (fun a => l a = x), internal a)+1 := by
    have h : (∑ a : Arcs x, internal a.val) =
        ∑ a ∈ univ.filter (fun a => l a = x), internal a := by
      exact (sum_subtype _ (fun a => by simp) _).symm
    dsimp only [size]
    rw [h]
  have budgets : 2*(∑ x, if toward x then size x else 0) +
      2*(∑ x, if toward x then 0 else size x) < 4*(n+∑ a, internal a) := by
    have h := two_budgets center l internal
    dsimp only at h
    simp only [toward,size_eq]
    omega
  obtain ⟨z,S,hS,hdir,hdis⟩ := allocate_sides hr toward size budgets
  have leaves (x : Leaf center) := leaf_paths hr (fun a : Arcs x => internal a.val)
    (S x) (le_of_eq (hS x).symm) (decide (toward x))
  choose land hland P hP hsep hchain using leaves
  let E (a : Fin m) : Fin (internal a) ↪ _ := P (l a) ⟨a,rfl⟩
  have hEmem (a : Fin m) (i : Fin (internal a)) : E a i ∈ S (l a) := (hP _ _ _).1
  have sep {x y : Leaf center} (hxy : x ≠ y) {u v}
      (hu : u ∈ S x) (hv : v ∈ S y) : u ≠ v :=
    fun he => (disjoint_left.mp (hdis x y hxy)) hu (he.symm ▸ hv)
  apply assemble_star internal src dst hlen horder center hstar z land E
  · intro x y he
    by_contra hne
    exact sep hne (hland x) (hland y) he
  · exact fun x => (hdir x _ (hland x)).1
  · exact fun a i => (hdir _ _ (hEmem a i)).1
  · intro a i x
    by_cases h : l a = x
    · subst x
      exact (hP (l a) ⟨a,rfl⟩ i).2.1
    · exact sep h (hEmem a i) (hland x)
  · intro a b hab i j
    by_cases h : l a = l b
    · let b' : Arcs (l a) := ⟨b,h.symm⟩
      have hne : (⟨a,rfl⟩ : Arcs (l a)) ≠ b' := fun he => hab (congrArg Subtype.val he)
      have transport (x : Leaf center) (hx : l b = x) :
          E b j = P x ⟨b,hx⟩ j := by
        subst x
        rfl
      have he : E b j = P (l a) b' j := transport (l a) h.symm
      rw [he]
      exact hsep (l a) _ _ hne i j
    · exact sep h (hEmem a i) (hEmem b j)
  · exact fun a j hj => hchain (l a) ⟨a,rfl⟩ j hj
  · intro a
    dsimp only
    let j : Fin (internal a) := ⟨0, by have := hlen a; omega⟩
    have hp := (hP (l a) (⟨a,rfl⟩ : Arcs (l a)) j).2.2
    have hz := (hdir (l a) _ (hEmem a ⟨0, by have := hlen a; omega⟩)).2
    change (if toward (l a) then _ else _)
    by_cases ha : toward (l a)
    · simpa only [ha, decide_true, ite_true, E] using hp
    · simpa only [ha, ite_false] using hz
  · intro a
    dsimp only
    let j : Fin (internal a) := ⟨internal a-1, by have := hlen a; omega⟩
    have hp := (hP (l a) (⟨a,rfl⟩ : Arcs (l a)) j).2.2
    have hz := (hdir (l a) _ (hEmem a ⟨internal a - 1, by have := hlen a; omega⟩)).2
    change (if toward (l a) then _ else _)
    by_cases ha : toward (l a)
    · simpa only [ha, ite_true] using hz
    · simpa only [ha, decide_false, Bool.false_eq_true, ite_false, E] using hp

end OrientedStar

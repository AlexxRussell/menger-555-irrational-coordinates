module

public import IrrationalCoordinates.Menger.Layers

@[expose] public section

/-! # From small open refinements to partitions -/

noncomputable section
open Set
namespace Menger.Cover
variable {X : Type*} [MetricSpace X] {n : ℕ}

theorem partitions (hd : CoverLE X n) : DimLE X n := by
  classical
  intro A B h
  let T := Fin (n+1) → Bool
  let U (a : T) : Set X := ⋂ i, if a i then (B i)ᶜ else (A i)ᶜ
  have ho (a : T) : IsOpen (U a) := by
    apply isOpen_iInter_of_finite
    intro i
    split
    · exact (h i).2.1.isOpen_compl
    · exact (h i).1.isOpen_compl
  have hc (x : X) : ∃ a, x ∈ U a := by
    let a : T := fun i => decide (x ∈ A i)
    refine ⟨a, mem_iInter.mpr fun i => ?_⟩
    by_cases hx : x ∈ A i
    · simpa [a,hx] using (disjoint_left.mp (h i).2.2 hx)
    · simp [a,hx]
  obtain ⟨ι, fi, V, hv, hvc, hsub, horder⟩ := hd T U ho hc
  obtain ⟨κ, fk, K, c, hk, hkc, hsub', hd'⟩ := coloured V hv hvc horder
  choose j hj using hsub'
  choose t ht using hsub
  let tag (a : κ) := t (j a) (c a)
  let part (i : Fin (n+1)) (b : Bool) : Set X := ⋃ a, if c a = i ∧ tag a = b then K a else ∅
  have cl (i) (b) : IsClosed (part i b) := by
    apply isClosed_iUnion_of_finite
    intro a
    split
    · exact hk a
    · exact isClosed_empty
  have spec {x : X} {i : Fin (n+1)} {b : Bool} :
      x ∈ part i b ↔ ∃ a, c a = i ∧ tag a = b ∧ x ∈ K a := by
    simp [part, and_assoc]
  have ok {a : κ} {x : X} (hx : x ∈ K a) :
      x ∈ (if tag a then (B (c a))ᶜ else (A (c a))ᶜ) :=
    mem_iInter.mp (ht (j a) (hj a hx)) _
  have pair (i : Fin (n+1)) :
      Disjoint (A i ∪ part i true) (B i ∪ part i false) := by
    refine disjoint_left.mpr ?_
    rintro x (ha | ha) (hb | hb)
    · exact disjoint_left.mp (h i).2.2 ha hb
    · obtain ⟨b, hbi, hbt, hxb⟩ := spec.mp hb
      have hxb' := ok hxb
      rw [hbi, hbt] at hxb'
      exact (show x ∉ A i from hxb') ha
    · obtain ⟨a, hai, hat, hxa⟩ := spec.mp ha
      have hxa' := ok hxa
      rw [hai,hat] at hxa'
      exact (show x ∉ B i from hxa') hb
    · obtain ⟨a, hai, hat, hxa⟩ := spec.mp ha
      obtain ⟨b, hbi, hbt, hxb⟩ := spec.mp hb
      have heq := hd' a b (hai.trans hbi.symm) x hxa hxb
      rw [heq, hbt] at hat
      contradiction
  have sep (i : Fin (n+1)) : ∃ P Q : Set X, IsOpen P ∧ IsOpen Q ∧
      A i ∪ part i true ⊆ P ∧ B i ∪ part i false ⊆ Q ∧ Disjoint P Q :=
    normal_separation ((h i).1.union (cl i true)) ((h i).2.1.union (cl i false)) (pair i)
  choose P Q hPQ using sep
  refine ⟨P, Q, ?_, ?_⟩
  · intro i
    obtain ⟨hP,hQ,hA,hB,hdis⟩ := hPQ i
    exact ⟨hP,hQ,hdis,subset_union_left.trans hA,subset_union_left.trans hB⟩
  · intro x
    obtain ⟨a,ha⟩ := hkc x
    refine ⟨c a, ?_⟩
    cases hb : tag a with
    | true => exact .inl ((hPQ _).2.2.1 (.inr (spec.mpr ⟨a,rfl,hb,ha⟩)))
    | false => exact .inr ((hPQ _).2.2.2.1 (.inr (spec.mpr ⟨a,rfl,hb,ha⟩)))

end Menger.Cover

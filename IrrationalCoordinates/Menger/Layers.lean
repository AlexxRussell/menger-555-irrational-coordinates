module

public import IrrationalCoordinates.Menger.Cover

@[expose] public section

/-! # Separating levels of a cover by cardinality

At a point, put the members of a finite open cover in order by the
distance from their complements. Each strict drop singles out a set
of indices. Two distinct sets of the same size cannot both occur. -/

noncomputable section
open Set
namespace Menger.Cover
variable {X : Type*} [MetricSpace X] {n : ℕ}

private theorem weights {V : Set X} (ho : IsOpen V) :
    ∃ w : X → ℝ, Continuous w ∧ (∀ x ∈ V, 0 < w x) ∧ ∀ x ∉ V, w x = 0 := by
  by_cases h : Vᶜ.Nonempty
  · exact ⟨fun x => Metric.infDist x Vᶜ, Metric.continuous_infDist_pt _,
      fun x hx => (ho.isClosed_compl.notMem_iff_infDist_pos h).mp (fun h' => h' hx),
      fun _ hx => Metric.infDist_zero_of_mem hx⟩
  · exact ⟨fun _ => 1, continuous_const, fun _ _ => one_pos,
      fun x hx => (h ⟨x, hx⟩).elim⟩

/-- A finite closed refinement with n+1 colours. -/
theorem coloured {ι : Type} [Finite ι] (V : ι → Set X)
    (ho : ∀ i, IsOpen (V i)) (hc : ∀ x, ∃ i, x ∈ V i)
    (hb : ∀ x (s : Finset ι), (∀ i ∈ s, x ∈ V i) → s.card ≤ n+1) :
    ∃ (κ : Type) (_ : Finite κ) (K : κ → Set X) (c : κ → Fin (n+1)),
      (∀ a, IsClosed (K a)) ∧ (∀ x, ∃ a, x ∈ K a) ∧
      (∀ a, ∃ i, K a ⊆ V i) ∧
      ∀ a b, c a = c b → ∀ x ∈ K a, x ∈ K b → a = b := by
  classical
  let inst := Fintype.ofFinite ι
  choose w hw using fun i => weights (ho i)
  let κ := {s : Finset ι // s.Nonempty ∧ s.card ≤ n+1}
  let c : κ → Fin (n+1) := fun a => ⟨a.val.card - 1, by
    have := Finset.card_pos.mpr a.property.1
    have := a.property.2
    omega⟩
  let O (a : κ) : Set X := ⋂ i ∈ a.val,
    (V i ∩ ⋂ j ∈ a.valᶜ, {x | w j x < w i x})
  have hO (a : κ) : IsOpen (O a) :=
    isOpen_biInter_finset fun i _ => (ho i).inter
      (isOpen_biInter_finset fun j _ => isOpen_lt (hw j).1 (hw i).1)
  have hcv (x : X) : ∃ a, x ∈ O a := by
    let s := Finset.univ.filter fun i => x ∈ V i
    have hs (i) : i ∈ s ↔ x ∈ V i := by simp [s]
    obtain ⟨i,hi⟩ := hc x
    let a : κ := ⟨s, ⟨i, (hs _).mpr hi⟩, hb x s (fun j hj => (hs j).mp hj)⟩
    refine ⟨a, mem_iInter₂.mpr fun l hl => ?_⟩
    have hx := (hs l).mp hl
    refine ⟨hx, mem_iInter₂.mpr fun j hj => ?_⟩
    have hne : x ∉ V j := fun h => Finset.mem_compl.mp hj ((hs _).mpr h)
    exact ((hw j).2.2 _ hne).trans_lt ((hw l).2.1 _ hx)
  obtain ⟨K,hcl,hsub,hcov⟩ := shrink hO hcv
  refine ⟨κ, inferInstance, K, c, hcl, hcov, ?_, ?_⟩
  · intro a
    obtain ⟨i, hi⟩ := a.property.1
    exact ⟨i, fun _ hx => (mem_iInter₂.mp (hsub a hx) i hi).1⟩
  · intro a b he x ha hb'
    have hc' : a.val.card = b.val.card := by
      have h : a.val.card - 1 = b.val.card - 1 := congrArg Fin.val he
      have ha' := Finset.card_pos.mpr a.property.1
      have hb'' := Finset.card_pos.mpr b.property.1
      omega
    apply Subtype.ext
    by_contra hne
    have hab : ¬ a.val ⊆ b.val := fun h =>
      hne (Finset.eq_of_subset_of_card_le h hc'.ge)
    have hba : ¬ b.val ⊆ a.val := fun h =>
      hne (Finset.eq_of_subset_of_card_le h hc'.le).symm
    obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp hab
    obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp hba
    have hji : w j x < w i x := mem_iInter₂.mp (mem_iInter₂.mp (hsub a ha) i hi).2
      j (Finset.mem_compl.mpr hj')
    have hij : w i x < w j x := mem_iInter₂.mp (mem_iInter₂.mp (hsub b hb') j hj).2
      i (Finset.mem_compl.mpr hi')
    exact hij.not_ge hji.le

end Menger.Cover

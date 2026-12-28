module

public import IrrationalCoordinates.Menger.Statement
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Fin.Basic

@[expose] public section

/-! # Lebesgue covering dimension

We also check the result using the open-cover definition directly.
The refining family can have any finite index type. -/

noncomputable section
open Set
namespace Menger

/-- Every finite open cover has a finite open refinement such that each
point belongs to at most n + 1 members of that refinement. -/
def CoverLE (X : Type*) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ (ι : Type) [Finite ι] (U : ι → Set X),
    (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
    ∃ (κ : Type) (_ : Finite κ) (V : κ → Set X),
      (∀ j, IsOpen (V j)) ∧ (∀ x, ∃ j, x ∈ V j) ∧
      (∀ j, ∃ i, V j ⊆ U i) ∧
      ∀ (x : X) (s : Finset κ), (∀ j ∈ s, x ∈ V j) → s.card ≤ n+1

namespace Cover
variable {X : Type*} [TopologicalSpace X] [NormalSpace X]

theorem shrink {ι : Type} [Finite ι] {U : ι → Set X} (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ F : ι → Set X, (∀ i, IsClosed (F i)) ∧ (∀ i, F i ⊆ U i) ∧ ∀ x, ∃ i, x ∈ F i := by
  have he : (⋃ i, U i) = univ := eq_univ_of_forall fun x => mem_iUnion.mpr (hc x)
  obtain ⟨F, hF, hcl, hsub⟩ := exists_iUnion_eq_closed_subset ho (fun _ => toFinite _) he
  exact ⟨F, hcl, hsub, fun x => mem_iUnion.mp (hF ▸ mem_univ x)⟩

end Cover
end Menger

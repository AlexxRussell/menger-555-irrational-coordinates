module

public import IrrationalCoordinates

@[expose] public section

namespace Menger

theorem covering_dimension : ∀ k : ℕ, 0 < k →
    let X := {x : lp (fun _ : ℕ => ℝ) 2 //
      ∃ s : Finset ℕ, s.card = k ∧ ∀ i, Irrational (x i) ↔ i ∈ s}
    let good := fun d : ℕ =>
      ∀ (ι : Type) [Finite ι] (U : ι → Set X),
        (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
        ∃ (κ : Type) (_ : Finite κ) (V : κ → Set X),
          (∀ j, IsOpen (V j)) ∧ (∀ x, ∃ j, x ∈ V j) ∧
          (∀ j, ∃ i, V j ⊆ U i) ∧
          ∀ (x : X) (s : Finset κ), (∀ j ∈ s, x ∈ V j) → s.card ≤ d+1
    good (k+1) ∧ ¬ good k := by
  exact dimension_exact

end Menger

#print axioms Menger.covering_dimension

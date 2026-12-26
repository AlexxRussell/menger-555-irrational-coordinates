import MengerDimension

/-! Check the result without using the candidate's local names for
the Hilbert space, its stratum, or covering dimension. -/

theorem frozen_cover_statement : ∀ k : ℕ, 0 < k →
    let X := {x : lp (fun _ : ℕ => ℝ) 2 //
      ∃ s : Finset ℕ, s.card = k ∧ ∀ i, Irrational (x i) ↔ i ∈ s}
    let good := fun d : ℕ =>
      ∀ (ι : Type) [Finite ι] (U : ι → Set X),
        (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
        ∃ (κ : Type) (_ : Finite κ) (V : κ → Set X),
          (∀ j, IsOpen (V j)) ∧ (∀ x, ∃ j, x ∈ V j) ∧
          (∀ j, ∃ i, V j ⊆ U i) ∧
          ∀ (x : X) (s : Finset κ), (∀ j ∈ s, x ∈ V j) → s.card ≤ d+1
    good (k+1) ∧ ¬ good k :=
  Menger.dimension_exact

#print axioms frozen_cover_statement
#print axioms Menger.miranda
#print axioms Menger.dimension_equivalence
#print axioms Menger.new_scottish_book_555
#print axioms Menger.dimension_exact

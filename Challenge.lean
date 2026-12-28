module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Instances.Irrational

@[expose] public section

/-!
# Menger's Problem 555 in the New Scottish Book

Give real square-summable sequences the norm topology. The finite set s
records the irrational positions of a given sequence and can vary from
one sequence to the next. The predicate good d says every finite open
cover admits a finite open refinement of multiplicity at most d + 1.
-/

namespace Menger

/-- For every positive k, the subspace with exactly k irrational entries
has Lebesgue covering dimension k + 1. Both inequalities use open covers
of the subspace itself. -/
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
  sorry

end Menger

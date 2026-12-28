module

public import IrrationalCoordinates.Menger.Upper
public import IrrationalCoordinates.Menger.Lower

@[expose] public section

/-! # Solution to Menger's New Scottish Book problem 555 -/

namespace Menger

/-- In the real Hilbert space of square-summable sequences, the subspace
with exactly k irrational entries has topological dimension k + 1. -/
theorem new_scottish_book_555 : ∀ k : ℕ, 0 < k → Menger.DimLE (Menger.stratum k) (k+1) ∧ ¬ Menger.DimLE (Menger.stratum k) k :=
  fun k hk => ⟨upper k, lower hk⟩

end Menger

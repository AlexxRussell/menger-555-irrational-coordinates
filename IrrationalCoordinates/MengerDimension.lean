module

public import IrrationalCoordinates.Menger
public import IrrationalCoordinates.Menger.Refine
public import IrrationalCoordinates.Menger.Partitions

@[expose] public section

/-! # The covering dimension of the kth irrational-coordinate stratum

Both directions of the equivalence between the partition and finite
open cover definitions are included. -/

namespace Menger

theorem dimension_equivalence (X : Type*) [MetricSpace X] (n : ℕ) :
    CoverLE X n ↔ DimLE X n :=
  ⟨Cover.partitions, Cover.refine_cover⟩

/-- Menger, New Scottish Book 555 (2 June 1961).
The real Hilbert subspace with exactly k irrational entries has
Lebesgue covering dimension k + 1, for every positive k. -/
theorem dimension_exact : ∀ k : ℕ, 0 < k → Menger.CoverLE (Menger.stratum k) (k+1) ∧ ¬ Menger.CoverLE (Menger.stratum k) k := by
  intro k hk
  obtain ⟨hu, hl⟩ := new_scottish_book_555 k hk
  exact ⟨Cover.refine_cover hu, fun h => hl (Cover.partitions h)⟩

end Menger

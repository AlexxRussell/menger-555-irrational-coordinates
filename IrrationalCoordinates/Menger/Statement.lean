module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Instances.Irrational
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Karl Menger's problem 555 in the New Scottish Book

The real Hilbert space has the norm topology. We use the partition
characterization of topological dimension for separable metric spaces.
A partition between A and B is the complement of the union of two
disjoint open sets containing A and B respectively. -/

noncomputable section
open Set
namespace Menger

abbrev H := lp (fun _ : ℕ => ℝ) 2

/-- The subspace of sequences having exactly k irrational coordinates. -/
def stratum (k : ℕ) : Set H :=
  {x | ∃ s : Finset ℕ, s.card = k ∧ ∀ j, Irrational (x j) ↔ j ∈ s}

/-- Dimension at most n. Every family of n + 1 disjoint closed pairs
admits partitions with empty common intersection. -/
def DimLE (X : Type*) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ A B : Fin (n+1) → Set X,
    (∀ i, IsClosed (A i) ∧ IsClosed (B i) ∧ Disjoint (A i) (B i)) →
    ∃ U V : Fin (n+1) → Set X,
      (∀ i, IsOpen (U i) ∧ IsOpen (V i) ∧ Disjoint (U i) (V i) ∧ A i ⊆ U i ∧ B i ⊆ V i) ∧
      ∀ x : X, ∃ i, x ∈ U i ∪ V i

end Menger

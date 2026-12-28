module

public import IrrationalCoordinates.Menger.Boxes

@[expose] public section

/-! # Separating a pair off a prescribed set of coordinate cuts

Open boxes that stay away from the opposite closed set compete in a
countable order. Removing the closures of earlier competitors leaves
open disjoint sides. At a point on no cut the first box always wins. -/

noncomputable section
open Set Filter Topology
namespace Menger.Boxes
variable {X : Type} [TopologicalSpace X]

private def side (W Z : ℕ → Set X) (d : ℕ) :=
  ⋃ n, W n \ ⋃ m ∈ Finset.range (n+d), closure (Z m)

private theorem side_op (W Z : ℕ → Set X) (d : ℕ) (ho : ∀ n, IsOpen (W n)) :
    IsOpen (side W Z d) :=
  isOpen_iUnion fun n => (ho n).sdiff (isClosed_biUnion_finset fun _ _ => isClosed_closure)

private theorem side_disjoint (W Z : ℕ → Set X) : Disjoint (side W Z 0) (side Z W 1) := by
  refine disjoint_left.mpr fun x hw hz => ?_
  obtain ⟨i, hi, hi'⟩ := mem_iUnion.mp hw
  obtain ⟨j, hj, hj'⟩ := mem_iUnion.mp hz
  rcases lt_or_ge j i with h|h
  · exact hi' (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr h, subset_closure hj⟩)
  · exact hj' (mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le h),
      subset_closure hi⟩)

private theorem side_subset (W Z : ℕ → Set X) (d : ℕ) {A : Set X}
    (hg : ∀ x ∈ A, ∃ i, x ∈ W i) (hd : ∀ m, Disjoint (closure (Z m)) A) : A ⊆ side W Z d := by
  intro x hx
  obtain ⟨i, hi⟩ := hg x hx
  refine mem_iUnion.mpr ⟨i, hi, fun h => ?_⟩
  obtain ⟨j, -, hj⟩ := mem_iUnion₂.mp h
  exact disjoint_left.mp (hd j) hj hx

private theorem side_cover (W Z : ℕ → Set X) {x : X} (he : ∃ n, x ∈ W n ∨ x ∈ Z n)
    (hw : ∀ n, x ∈ closure (W n) → x ∈ W n) (hz : ∀ n, x ∈ closure (Z n) → x ∈ Z n) :
    x ∈ side W Z 0 ∪ side Z W 1 := by
  classical
  let n := Nat.find he
  by_cases h : x ∈ W n
  · left
    refine mem_iUnion.mpr ⟨n, h, fun hn => ?_⟩
    obtain ⟨m, hm, hm'⟩ := mem_iUnion₂.mp hn
    exact Nat.find_min he (Finset.mem_range.mp hm) (.inr (hz m hm'))
  · right
    refine mem_iUnion.mpr ⟨n, (Nat.find_spec he).resolve_left h, fun hn => ?_⟩
    obtain ⟨m, hm, hm'⟩ := mem_iUnion₂.mp hn
    rcases (Nat.le_of_lt_succ (Finset.mem_range.mp hm)).eq_or_lt with rfl|hl
    · exact h (hw _ hm')
    exact Nat.find_min he hl (.inl (hw _ hm'))

theorem separate (f : Option ℕ → X → ℝ) (b : ℝ)
    (hf : ∀ i, Continuous (f i))
    (hd : ∀ u : ℕ → X, ∀ x, (∀ i, Tendsto (fun n => f i (u n)) atTop (𝓝 (f i x))) →
      Tendsto u atTop (𝓝 x))
    (A B : Set X) (ha : IsClosed A) (hb : IsClosed B) (hab : Disjoint A B) :
    ∃ U V : Set X, (IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ A ⊆ U ∧ B ⊆ V) ∧
      ∀ x : X, (∀ i (q : ℚ), f i x ≠ b + (q : ℝ)) → x ∈ U ∪ V := by
  classical
  obtain ⟨t, ht⟩ := exists_surjective_nat (Finset Cut)
  let F (C : Set X) (n : ℕ) := if Disjoint (closure (box f b (t n))) C then box f b (t n) else ∅
  have fo (C : Set X) (n : ℕ) : IsOpen (F C n) := by
    unfold F
    split
    · exact box_open f b hf _
    · exact isOpen_empty
  have fc (C : Set X) (n : ℕ) : Disjoint (closure (F C n)) C := by
    unfold F
    split
    · assumption
    · simp
  have fh {C : Set X} (hc : IsClosed C) (x : X) (hx : x ∉ C) : ∃ n, x ∈ F C n := by
    obtain ⟨s, hs, hsc⟩ := neighbourhood f b hf hd x hc hx
    obtain ⟨n, rfl⟩ := ht s
    exact ⟨n, by simpa [F, hsc] using hs⟩
  refine ⟨side (F B) (F A) 0, side (F A) (F B) 1,
    ⟨side_op _ _ _ (fo _), side_op _ _ _ (fo _), side_disjoint _ _,
      side_subset _ _ _ (fun x hx => fh hb x (disjoint_left.mp hab hx)) (fc _),
      side_subset _ _ _ (fun x hx => fh ha x (disjoint_left.mp hab.symm hx)) (fc _)⟩, ?_⟩
  intro x hx
  have hcl (C : Set X) (n : ℕ) : x ∈ closure (F C n) → x ∈ F C n := by
    unfold F
    split
    · exact clean f b hf hx _
    · simp
  refine side_cover _ _ ?_ (hcl B) (hcl A)
  by_cases h : x ∈ A
  · obtain ⟨n, hn⟩ := fh hb x (disjoint_left.mp hab h)
    exact ⟨n, .inl hn⟩
  · obtain ⟨n, hn⟩ := fh ha x h
    exact ⟨n, .inr hn⟩

end Menger.Boxes

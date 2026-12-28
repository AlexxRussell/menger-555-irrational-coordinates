module

public import IrrationalCoordinates.Menger.Separate

@[expose] public section

/-! # Upper bound by k + 2 families of disjoint cuts -/

noncomputable section
open Set Filter Topology
namespace Menger
variable {k : ℕ}

private def offset (i : ℕ) := ((i+1 : ℕ) : ℝ) * Real.sqrt 2

private theorem cut_irr (i : ℕ) (q : ℚ) : Irrational (offset i + (q : ℝ)) :=
  irrational_add_ratCast_iff.mpr
    (irrational_natCast_mul_iff.mpr ⟨Nat.succ_ne_zero _, irrational_sqrt_two⟩)

private theorem disjoint_cuts {i j : ℕ} {q r : ℚ}
    (h : offset i + (q : ℝ) = offset j + (r : ℝ)) : i = j := by
  by_contra hn
  have hne : ((i+1 : ℕ) : ℚ) - ((j+1 : ℕ) : ℚ) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (show i+1 ≠ j+1 by omega)
  have hir := irrational_ratCast_mul_iff.mpr ⟨hne, irrational_sqrt_two⟩
  apply hir.ne_rat (r-q)
  unfold offset at h
  rw [Rat.cast_sub, Rat.cast_sub, Rat.cast_natCast, Rat.cast_natCast, sub_mul]
  linarith

private theorem free_cut (x : stratum k) :
    ∃ i : Fin (k+1+1), ∀ j (q : ℚ), readout j x.val ≠ offset i.val + (q : ℝ) := by
  classical
  obtain ⟨s, hs, he⟩ := x.property
  by_contra! hn
  choose j q hq using hn
  have inj : Function.Injective j := by
    intro i l h
    have h' := hq i
    rw [h, hq l] at h'
    exact Fin.ext (disjoint_cuts h'.symm)
  have sub : Finset.univ.image j ⊆ insert none (s.image some) := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    have hir : Irrational (readout (j i) x.val) := (hq i).symm ▸ cut_irr i.val (q i)
    cases hj : j i with
    | none => exact Finset.mem_insert_self ..
    | some n =>
      rw [hj] at hir
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some ((he n).mp hir))
  have hle := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] at hle
  have hsc : (s.image some).card ≤ k := Finset.card_image_le.trans hs.le
  omega

theorem upper (k : ℕ) : DimLE (stratum k) (k+1) := by
  intro A B h
  let f := fun (i : Option ℕ) (x : stratum k) => readout i x.val
  have hf : ∀ i, Continuous (f i) := fun i => (continuous_readout i).comp continuous_subtypeVal
  have hd (u : ℕ → stratum k) (x : stratum k)
      (hc : ∀ i, Tendsto (fun n => f i (u n)) atTop (𝓝 (f i x))) :
      Tendsto u atTop (𝓝 x) :=
    tendsto_subtype_rng.mpr (coord_and_norm (fun j => hc (some j)) (hc none))
  choose U V hUV using fun i : Fin (k+1+1) =>
    Boxes.separate f (offset i.val) hf hd (A i) (B i) (h i).1 (h i).2.1 (h i).2.2
  refine ⟨U, V, fun i => (hUV i).1, fun x => ?_⟩
  obtain ⟨i, hi⟩ := free_cut x
  exact ⟨i, (hUV i).2 x hi⟩

end Menger

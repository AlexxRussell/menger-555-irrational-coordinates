module

public import IrrationalCoordinates.Menger.Grid
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Poincaré–Miranda on the compact unit cube

Opposite strict signs imply a common zero. Otherwise the sign regions
have a positive Lebesgue number, contradicting the mixed-cell theorem. -/

noncomputable section
open Set Filter Topology
namespace Menger.Grid

private def scale (n j : ℕ) : unitInterval :=
  ⟨min ((j : ℝ) / (n+1 : ℝ)) 1, le_min (by positivity) zero_le_one, min_le_right ..⟩

private theorem scale_one (n : ℕ) : scale n (n+1) = 1 := by
  apply Subtype.ext
  have h : (n : ℝ) + 1 ≠ 0 := by positivity
  simp [scale, h]

private theorem scale_step (n j : ℕ) :
    dist (scale n (j+1)) (scale n j) ≤ 1 / (n+1 : ℝ) := by
  rw [Subtype.dist_eq, Real.dist_eq]
  simp only [scale, Nat.cast_add, Nat.cast_one, add_div]
  have he : (0 : ℝ) < 1 / ((n : ℝ)+1) := by positivity
  rw [abs_sub_le_iff]
  simp only [min_def]
  split_ifs <;> constructor <;> linarith

end Menger.Grid

namespace Menger
open Grid

theorem miranda {ι : Type} [Fintype ι] (f : ι → (ι → unitInterval) → ℝ)
    (hf : ∀ i, Continuous (f i))
    (lo : ∀ i x, x i = 0 → f i x < 0)
    (hi : ∀ i x, x i = 1 → 0 < f i x) :
    ∃ x, ∀ i, f i x = 0 := by
  classical
  by_contra hn
  let c : ι × Bool → Set (ι → unitInterval) :=
    fun a => if a.2 then {x | 0 < f a.1 x} else {x | f a.1 x < 0}
  have co (a : ι × Bool) : IsOpen (c a) := by
    unfold c
    split
    · exact isOpen_lt continuous_const (hf _)
    · exact isOpen_lt (hf _) continuous_const
  have cv : univ ⊆ ⋃ a, c a := by
    intro x _
    have h : ¬∀ i, f i x = 0 := fun hx => hn ⟨x, hx⟩
    obtain ⟨i, hi'⟩ := not_forall.mp h
    apply mem_iUnion.mpr
    rcases lt_or_gt_of_ne hi' with hl | hr
    · exact ⟨(i, false), hl⟩
    · exact ⟨(i, true), hr⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ co cv
  obtain ⟨n, hn'⟩ :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)).exists
  let embed := fun x : Point ι => fun i => scale n (x i)
  let g := fun (i : ι) (x : Point ι) => if 0 < f i (embed x) then (1 : Bit) else 0
  have low (i : ι) (x : Point ι) (hx : x i = 0) : g i x = 0 := by
    have hh : embed x i = 0 := by
      apply Subtype.ext
      simp [embed, hx, scale]
    exact ite_eq_right (lo i (embed x) hh).not_gt
  have high (i : ι) (x : Point ι) (hx : x i = n+1) : g i x = 1 := by
    have hh : embed x i = 1 := by simp [embed, hx, scale_one]
    exact ite_eq_left (hi i (embed x) hh)
  obtain ⟨x, hmix⟩ := mixed (n+1) g low high
  obtain ⟨⟨i, b⟩, hb⟩ := hball (embed x) trivial
  have mem (y : Point ι) (hy : vertex Finset.univ x y) : embed y ∈ c (i, b) := by
    refine hb (Metric.mem_ball.mpr ((dist_pi_lt_iff hδ).mpr fun j => ?_))
    change dist (scale n (y j)) (scale n (x j)) < δ
    rcases hy j with hj|⟨_,hj⟩
    · rwa [hj, dist_self]
    rw [hj]
    exact lt_of_le_of_lt (scale_step n (x j)) hn'
  cases b with
  | false =>
    apply hmix i 0
    exact fun y hy => ite_eq_right (show f i (embed y) < 0 from mem y hy).not_gt
  | true =>
    apply hmix i 1
    exact fun y hy => ite_eq_left (show 0 < f i (embed y) from mem y hy)

end Menger

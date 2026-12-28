module

public import IrrationalCoordinates.Menger.Matching

@[expose] public section

/-! # Placing the k-cube in the first k coordinates -/

noncomputable section
open Set
namespace Menger
variable {k : ℕ}

def plane (t : Cube k) : H :=
  ∑ i : Fin k, axis i.val (4 * (t i : ℝ) - 2)

theorem plane_cont : Continuous (plane (k := k)) := by
  unfold plane
  refine continuous_finsetSum _ fun i _ => (axis_cont i.val).comp ?_
  exact (continuous_const.mul (continuous_subtypeVal.comp (continuous_apply i))).sub
    continuous_const

theorem plane_at (t : Cube k) (i : Fin k) :
    plane t i.val = 4 * (t i : ℝ) - 2 := by
  unfold plane
  rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · exact axis_same ..
  · intro j _ hji
    exact axis_other (fun hij => hji (Fin.ext hij.symm)) _
  · simp

theorem plane_after (t : Cube k) {n : ℕ} (hn : k ≤ n) : plane t n = 0 := by
  unfold plane
  rw [FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => axis_other (by omega : n ≠ i.val) _

theorem plane_bound (t : Cube k) : ‖plane t‖ ≤ 2 * (k : ℝ) := by
  unfold plane
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ i : Fin k, ‖axis i.val (4 * (t i : ℝ) - 2)‖ ≤ (2 : ℝ) := by
    intro i
    rw [norm_axis, abs_le]
    obtain ⟨h0,h1⟩ := (t i).property
    constructor <;> linarith
  calc
    _ ≤ ∑ _ : Fin k, (2 : ℝ) := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp [mul_comm]

private theorem affine_irr (x : ℝ) : Irrational (4 * x - 2) ↔ Irrational x := by
  simpa using (irrational_sub_natCast_iff (x := ((4 : ℕ) : ℝ) * x) (n := 2)).trans
    (irrational_natCast_mul_iff (n := 4) (x := x))

theorem count_plane {y : H} {t : Cube k} (h0 : ∀ i < k, y i = 0)
    {s : Finset ℕ} {I : Finset (Fin k)} (hs : ∀ i ∈ s, k ≤ i)
    (hy : ∀ i, Irrational (y i) ↔ i ∈ s)
    (ht : ∀ i, Irrational (t i : ℝ) ↔ i ∈ I) (hc : s.card + I.card = k) :
    plane t + y ∈ stratum k := by
  have hdis : Disjoint s (I.image Fin.val) := by
    refine Finset.disjoint_left.mpr fun j hj hm => ?_
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hm
    exact i.isLt.not_ge (hs _ hj)
  refine ⟨s ∪ I.image Fin.val, ?_, fun n => ?_⟩
  · rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ Fin.val_injective, hc]
  rw [FunLike.coe_add, Pi.add_apply, Finset.mem_union]
  rcases lt_or_ge n k with hn|hn
  · let i : Fin k := ⟨n,hn⟩
    have hsn : n ∉ s := fun hm => hn.not_ge (hs n hm)
    have him : n ∈ I.image Fin.val ↔ i ∈ I := by
      constructor
      · intro h
        obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp h
        exact (show j = i from Fin.ext hji) ▸ hj
      exact fun h => Finset.mem_image_of_mem Fin.val h
    have hp : plane t n = 4 * (t i : ℝ) - 2 := plane_at t i
    rw [h0 n hn, add_zero, hp, affine_irr, ht, him, or_iff_right hsn]
  · have him : n ∉ I.image Fin.val := by
      intro hm
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hm
      exact i.isLt.not_ge hn
    rw [plane_after t hn, zero_add, hy, or_iff_left him]

end Menger

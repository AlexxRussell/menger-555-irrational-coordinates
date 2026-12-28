module

public import IrrationalCoordinates.Menger.Statement

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Menger

/-- A single-coordinate vector. -/
def axis (i : ℕ) (a : ℝ) : H := lp.single 2 i a

@[simp] theorem axis_same (i : ℕ) (a : ℝ) : axis i a i = a := by
  simp [axis, lp.single_apply]

@[simp] theorem axis_other {i j : ℕ} (h : j ≠ i) (a : ℝ) : axis i a j = 0 := by
  simp [axis, lp.single_apply, Pi.single_eq_of_ne h]

@[simp] theorem axis_zero (i : ℕ) : axis i 0 = 0 := lp.single_zero ..

theorem axis_cont (i : ℕ) : Continuous (axis i) :=
  (lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 2 i).continuous

theorem coord_cont (i : ℕ) : Continuous (fun x : H => x i) :=
  (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 i).continuous

@[simp] theorem norm_axis (i : ℕ) (a : ℝ) : ‖axis i a‖ = |a| := by
  rw [axis, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Real.norm_eq_abs]

def trunc (n : ℕ) (x : H) := ∑ i ∈ Finset.range n, axis i (x i)
def energy (n : ℕ) (x : H) := ∑ i ∈ Finset.range n, (x i)^2

theorem trunc_cont (n : ℕ) : Continuous (trunc n) :=
  continuous_finsetSum _ fun i _ => (axis_cont i).comp (coord_cont i)

theorem energy_cont (n : ℕ) : Continuous (energy n) :=
  continuous_finsetSum _ fun i _ => (coord_cont i).pow 2

theorem trunc_tendsto (x : H) : Tendsto (fun n => trunc n x) atTop (𝓝 x) :=
  (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x).tendsto_sum_nat

theorem energy_tendsto (x : H) : Tendsto (fun n => energy n x) atTop (𝓝 (‖x‖^2)) := by
  simpa [energy, Real.norm_eq_abs] using
    (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x).tendsto_sum_nat

theorem tail_sq (n : ℕ) (x : H) : ‖x - trunc n x‖^2 = ‖x‖^2 - energy n x := by
  simpa [trunc, axis, energy, Real.norm_eq_abs] using
    lp.norm_compl_sum_single (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x (Finset.range n)

/-- Vary one real entry without changing any of the others. -/
def change (x : H) (j : ℕ) (a : ℝ) := x + axis j (a - x j)

theorem change_cont (x : H) (j : ℕ) : Continuous (change x j) :=
  continuous_const.add ((axis_cont j).comp (continuous_id.sub continuous_const))

@[simp] theorem change_self (x : H) (j : ℕ) : change x j (x j) = x := by
  simp [change]

@[simp] theorem change_at (x : H) (j : ℕ) (a : ℝ) : change x j a j = a := by
  simp [change]

@[simp] theorem change_other {i j : ℕ} (h : i ≠ j) (x : H) (a : ℝ) :
    change x j a i = x i := by
  simp [change, axis_other h]

end Menger

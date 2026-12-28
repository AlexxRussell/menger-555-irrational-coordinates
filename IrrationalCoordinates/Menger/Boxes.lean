module

public import IrrationalCoordinates.Menger.Hilbert

@[expose] public section

/-! # A countable family of coordinates for the norm topology -/

noncomputable section
open Set Filter Topology
namespace Menger

theorem coord_and_norm {u : ℕ → H} {x : H}
    (hc : ∀ j, Tendsto (fun n => u n j) atTop (𝓝 (x j)))
    (hn : Tendsto (fun n => ‖u n‖) atTop (𝓝 ‖x‖)) :
    Tendsto u atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hp : 0 < ε/3 := by linarith
  obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.mp (trunc_tendsto x) _ hp).exists
  have ht : Tendsto (fun n => trunc m (u n)) atTop (𝓝 (trunc m x)) := by
    unfold trunc
    exact tendsto_finsetSum _ fun j _ => ((axis_cont j).tendsto _).comp (hc j)
  have hE : Tendsto (fun n => energy m (u n)) atTop (𝓝 (energy m x)) := by
    unfold energy
    exact tendsto_finsetSum _ fun j _ => (hc j).pow 2
  have ht' : ‖x‖^2 - energy m x < (ε / 3)^2 := by
    rw [← tail_sq, ← dist_eq_norm, dist_comm]
    exact pow_lt_pow_left₀ hm dist_nonneg (by decide)
  have he' := ((hn.pow 2).sub hE).eventually (gt_mem_nhds ht')
  filter_upwards [he', Metric.tendsto_nhds.mp ht _ hp] with n h hn'
  change ‖u n‖ ^ 2 - energy m (u n) < (ε / 3)^2 at h
  rw [← tail_sq, ← dist_eq_norm] at h
  have hlt : dist (u n) (trunc m (u n)) < ε/3 := by nlinarith
  linarith [dist_triangle4 (u n) (trunc m (u n)) (trunc m x) x]

/-- Besides the scalar entries record the one extra observation, the norm. -/
def readout : Option ℕ → H → ℝ
  | none => fun x => ‖x‖
  | some j => fun x => x j

theorem continuous_readout (i : Option ℕ) : Continuous (readout i) := by
  cases i with
  | none => exact continuous_norm
  | some j => exact coord_cont j

namespace Boxes
variable {X : Type} [TopologicalSpace X] (f : Option ℕ → X → ℝ) (b : ℝ)

abbrev Cut := Option ℕ × ℚ × Bool

def ray (a : Cut) : Set X :=
  if a.2.2 then {x | b + (a.2.1 : ℝ) < f a.1 x}
  else {x | f a.1 x < b + (a.2.1 : ℝ)}

def box (s : Finset Cut) : Set X := ⋂ a ∈ s, ray f b a

theorem box_open (hf : ∀ i, Continuous (f i)) (s : Finset Cut) :
    IsOpen (box f b s) := by
  apply isOpen_biInter_finset
  intro a _
  unfold ray
  split
  · exact isOpen_lt continuous_const (hf _)
  · exact isOpen_lt (hf _) continuous_const

theorem clean (hf : ∀ i, Continuous (f i))
    {x : X} (h : ∀ i (q : ℚ), f i x ≠ b + (q : ℝ)) (s : Finset Cut)
    (hc : x ∈ closure (box f b s)) : x ∈ box f b s := by
  apply mem_iInter₂.mpr
  rintro ⟨j,q,u⟩ hj
  have hx : x ∈ closure (ray f b (j,q,u)) :=
    closure_mono (fun _ ha => mem_iInter₂.mp ha _ hj) hc
  cases u with
  | false =>
    have hs : ray f b (j,q,false) ⊆ {w | f j w ≤ b + q} := by
      intro w hw
      simp [ray] at hw ⊢
      exact hw.le
    exact lt_of_le_of_ne (closure_minimal hs (isClosed_le (hf j) continuous_const) hx) (h j q)
  | true =>
    have hs : ray f b (j,q,true) ⊆ {w | b + q ≤ f j w} := by
      intro w hw
      simp [ray] at hw ⊢
      exact hw.le
    exact lt_of_le_of_ne (closure_minimal hs (isClosed_le continuous_const (hf j)) hx) (h j q).symm

theorem neighbourhood (hf : ∀ i, Continuous (f i))
    (hd : ∀ u : ℕ → X, ∀ x, (∀ i, Tendsto (fun n => f i (u n)) atTop (𝓝 (f i x))) →
      Tendsto u atTop (𝓝 x))
    (x : X) {A : Set X} (ha : IsClosed A) (hx : x ∉ A) :
    ∃ s, x ∈ box f b s ∧ Disjoint (closure (box f b s)) A := by
  classical
  obtain ⟨t, ht⟩ := exists_surjective_nat Cut
  let S := fun n : ℕ => ((Finset.range n).image t).filter fun a => x ∈ ray f b a
  have hS (n) : x ∈ box f b (S n) := mem_iInter₂.mpr fun a h => (Finset.mem_filter.mp h).2
  by_contra hn
  have hhit (n) : ∃ y ∈ closure (box f b (S n)), y ∈ A := by
    by_contra h
    exact hn ⟨S n, hS n, disjoint_left.mpr (fun y hy hy' => h ⟨y, hy, hy'⟩)⟩
  choose u hu huA using hhit
  have hev (a) (h : x ∈ ray f b a) : ∀ᶠ n in atTop, u n ∈ closure (ray f b a) := by
    obtain ⟨m, rfl⟩ := ht a
    filter_upwards [eventually_gt_atTop m] with n hm
    have ht' : t m ∈ S n := Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem t (Finset.mem_range.mpr hm), h⟩
    exact closure_mono (fun _ hw => mem_iInter₂.mp hw _ ht') (hu n)
  apply hx
  apply ha.mem_of_tendsto (hd u x ?_) (Eventually.of_forall huA)
  intro i
  refine tendsto_order.mpr ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨q, hl, hr⟩ := exists_rat_btwn (show z - b < f i x - b by linarith)
    have h : x ∈ ray f b (i,q,true) := show b + q < f i x by linarith
    have hs : ray f b (i,q,true) ⊆ {w | b + q ≤ f i w} := by
      intro w hw
      simp [ray] at hw ⊢
      exact hw.le
    filter_upwards [hev _ h] with n hn'
    exact lt_of_lt_of_le (show z < b + q by linarith)
      (closure_minimal hs (isClosed_le continuous_const (hf i)) hn')
  · obtain ⟨q, hl, hr⟩ := exists_rat_btwn (show f i x - b < z - b by linarith)
    have h : x ∈ ray f b (i,q,false) := show f i x < b + q by linarith
    have hs : ray f b (i,q,false) ⊆ {w | f i w ≤ b + q} := by
      intro w hw
      simp [ray] at hw ⊢
      exact hw.le
    filter_upwards [hev _ h] with n hn'
    exact lt_of_le_of_lt (closure_minimal hs (isClosed_le (hf i) continuous_const) hn')
      (show b + q < z by linarith)

end Boxes
end Menger

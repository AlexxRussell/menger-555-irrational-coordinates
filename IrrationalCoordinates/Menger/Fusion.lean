module

public import IrrationalCoordinates.Menger.Prefix

@[expose] public section

/-! # Fusion on rational continuations

Meeting a closed condition can be imposed using just countably many
open tests. A countable cover of the resulting boundary points therefore
contains one member that can itself be imposed on a longer prefix. -/

noncomputable section
open Set Filter Topology
namespace Menger.Node
variable {U : Set H} (p : Node U)

/-- The prefix agrees with y, and all later entries of y are rational. -/
def Branch (y : H) : Prop :=
  (∀ j < p.n, y j = p.x j) ∧ ∀ j, p.n ≤ j → ∃ r : ℚ, y j = (r : ℝ)

def near (C : Set H) (e : ℚ) := {x : H | ∃ w ∈ C, dist x w < (e : ℝ)}

theorem near_open (C : Set H) (e : ℚ) : IsOpen (near C e) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨w, hw, h⟩
  exact mem_of_superset ((isOpen_ball_or_lt w e).mem_nhds h)
    (fun _ hy => ⟨w, hw, hy⟩)
where
  isOpen_ball_or_lt (w : H) (e : ℚ) : IsOpen {z : H | dist z w < (e : ℝ)} :=
    isOpen_lt (continuous_id.dist continuous_const) continuous_const

/-- Every feasible rational extension admits points arbitrarily close to C. -/
def Holds (C : Set H) : Prop :=
  ∀ q : Node U, p.Ext q → ∀ e : ℚ, 0 < e → (q.cell ∩ near C e).Nonempty

theorem holds_univ : p.Holds univ := by
  intro q _ e he
  exact ⟨q.x, q.here, q.x, trivial, by simpa using he⟩

private def stepSize (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem step_pos (n : ℕ) : 0 < stepSize n := by unfold stepSize; positivity

private theorem small_step {ε : ℝ} (h : 0 < ε) : ∃ n, stepSize n < ε :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds h)).exists

/-- Produce a boundary point with rational tail, meeting C and omitting
any sequence of sets each of which can still be avoided. -/
theorem fusion (hu : IsOpen U) {M : ℝ} (hb : ∀ x ∈ U, ‖x‖ ≤ M)
    {C : Set H} (hc : IsClosed C) (h : p.Holds C)
    (D : ℕ → Set H) (ha : ∀ i (q : Node U), p.Ext q → ¬q.Holds (D i)) :
    ∃ y, y ∈ frontier U ∧ p.Branch y ∧ y ∈ C ∧ ∀ i, y ∉ D i := by
  classical
  have step (i : ℕ) (q : {q : Node U // p.Ext q}) :
      ∃ r : {q : Node U // p.Ext q}, q.val.Ext r.val ∧ q.val.n < r.val.n ∧
        (∀ a ∈ r.val.cell, ∀ b ∈ r.val.cell, dist a b < stepSize i) ∧
        ∃ e : ℚ, 0 < e ∧ ¬ (r.val.cell ∩ near (D i) e).Nonempty := by
    have hbad := ha i q.val q.property
    unfold Holds at hbad
    push Not at hbad
    obtain ⟨s, hs, e, he, hem⟩ := hbad
    obtain ⟨r, hsr, hl, hd⟩ := s.shrink hu hb _ (step_pos i)
    refine ⟨⟨r, q.property.trans (hs.trans hsr)⟩, hs.trans hsr, hs.le.trans_lt hl,
      hd, e, he, ?_⟩
    rintro ⟨x, hx, hw⟩
    have hx' : x ∈ s.cell ∩ near (D i) e := ⟨hsr.sub hx, hw⟩
    rw [hem] at hx'
    exact hx'
  choose next hn using step
  let seq : ℕ → {q : Node U // p.Ext q} :=
    Nat.rec ⟨p, p.refl⟩ (fun i q => next i q)
  let Q := fun i => (seq i).val
  have hs (i : ℕ) : (Q i).Ext (Q (i+1)) := (hn i (seq i)).1
  have grow (i : ℕ) : i ≤ (Q i).n := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i hi => exact hi.trans_lt (hn i (seq i)).2.1
  have mon {i j : ℕ} (hij : i ≤ j) : (Q i).Ext (Q j) := by
    induction j, hij using Nat.le_induction with
    | base => exact (Q _).refl
    | succ j _ hj => exact hj.trans (hs j)
  have small (i : ℕ) :
      ∀ a ∈ (Q (i+1)).cell, ∀ b ∈ (Q (i+1)).cell, dist a b < stepSize i :=
    (hn i (seq i)).2.2.1
  let X := fun i => (Q i).x
  have xin (i j : ℕ) (hij : i ≤ j) : X j ∈ (Q i).cell :=
    (mon hij).sub (Q j).here
  have cau : CauchySeq X := by
    refine Metric.cauchySeq_iff.mpr fun ε he => ?_
    obtain ⟨i, hi⟩ := small_step he
    exact ⟨i+1, fun a ha b hb' =>
      (small i _ (xin _ a ha) _ (xin _ b hb')).trans hi⟩
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete cau
  have pref (i j : ℕ) (hj : j < (Q i).n) : y j = (Q i).x j := by
    have ht := ((coord_cont j).tendsto y).comp hy
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop i] with l hl
    exact ((mon hl).agree j hj).symm
  have hlim (i : ℕ) : y ∈ closure (Q i).cell := by
    apply mem_closure_of_tendsto hy
    filter_upwards [eventually_ge_atTop i] with l hl
    exact xin i l hl
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · refine ⟨mem_closure_of_tendsto hy (Eventually.of_forall fun i => (Q i).mem), ?_⟩
    intro hyi
    have hyu := interior_subset hyi
    obtain ⟨δ, hd, hsub⟩ := Metric.isOpen_iff.mp hu y hyu
    obtain ⟨i, hi⟩ := small_step (half_pos hd)
    let r := Q (i+1)
    let z := y + axis r.n (δ/2)
    have dz : dist z y = δ/2 := by
      simp [z, dist_eq_norm, abs_of_pos (half_pos hd)]
    have hz : z ∈ r.cell := by
      refine ⟨hsub (Metric.mem_ball.mpr (by rw [dz]; linarith)), fun j hj => ?_⟩
      simpa [z, axis_other hj.ne] using pref (i+1) j hj
    have hlt := small i z hz y ⟨hyu, pref (i+1)⟩
    linarith
  · refine ⟨pref 0, fun j hj => ?_⟩
    have hj' : j < (Q (j+1)).n := Nat.lt_of_succ_le (grow _)
    rw [pref (j+1) j hj']
    exact (seq (j+1)).property.rat j hj hj'
  · rw [← hc.closure_eq]
    refine Metric.mem_closure_iff.mpr fun ε he => ?_
    have h3 : 0 < ε/3 := by linarith
    obtain ⟨i, hi⟩ := small_step h3
    obtain ⟨e, he', he''⟩ := exists_rat_btwn h3
    obtain ⟨z, hz, w, hw, hd⟩ := h (Q (i+1)) (seq (i+1)).property e
      (by exact_mod_cast he')
    obtain ⟨a, ha, hya⟩ := Metric.mem_closure_iff.mp (hlim (i+1)) _ h3
    have haz := small i _ ha z hz
    exact ⟨w, hw, by linarith [dist_triangle y a w, dist_triangle a z w]⟩
  · intro i hyD
    obtain ⟨e, he, hno⟩ := (hn i (seq i)).2.2.2
    obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.mp (hlim (i+1)) (e : ℝ)
      (by exact_mod_cast he)
    exact hno ⟨a, ha, y, hyD, (dist_comm _ _).trans_lt hd⟩

end Menger.Node

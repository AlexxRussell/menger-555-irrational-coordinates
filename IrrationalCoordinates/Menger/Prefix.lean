module

public import IrrationalCoordinates.Menger.Hilbert

@[expose] public section

/-! # Prefixes of an open set of Hilbert space

A condition fixes the entries before n and witnesses feasibility inside U.
Further entries can be chosen rational while making the set of possible
continuations arbitrarily small in norm. -/

noncomputable section
open Set Filter Topology
namespace Menger

lemma rat_mem_open {V : Set ℝ} (h : IsOpen V) (h' : V.Nonempty) : ∃ r : ℚ, (r : ℝ) ∈ V := by
  obtain ⟨x, hx⟩ := h'
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp h x hx
  obtain ⟨r, hr⟩ := exists_rat_near x hε
  exact ⟨r, hsub (by rwa [Metric.mem_ball, dist_comm, Real.dist_eq])⟩

lemma rational_block {W : Set H} (hw : IsOpen W) (n m : ℕ) {x : H} (hx : x ∈ W) :
    ∃ z ∈ W, (∀ j < n, z j = x j) ∧
      ∀ j, n ≤ j → j < m → ∃ r : ℚ, z j = (r : ℝ) := by
  induction m with
  | zero => exact ⟨x, hx, fun _ _ => rfl, fun _ _ hj => by omega⟩
  | succ m ih =>
    by_cases h : m < n
    · exact ⟨x, hx, fun _ _ => rfl, fun _ _ hj => by omega⟩
    obtain ⟨z, hz, he, hr⟩ := ih
    obtain ⟨a, ha⟩ := rat_mem_open (hw.preimage (change_cont z m)) ⟨z m, by simpa using hz⟩
    refine ⟨change z m a, ha, fun j hj => ?_, fun j hj hj' => ?_⟩
    · rw [change_other (by omega : j ≠ m), he j hj]
    · by_cases hjm : j = m
      · subst j
        exact ⟨a, change_at ..⟩
      rw [change_other hjm]
      exact hr j hj (by omega)

/-- A feasible prefix, with a witness of feasibility in U. -/
structure Node (U : Set H) where
  n : ℕ
  x : H
  mem : x ∈ U

namespace Node
variable {U : Set H} (p q r : Node U)

def cell : Set H := {z | z ∈ U ∧ ∀ j < p.n, z j = p.x j}

theorem here : p.x ∈ p.cell := ⟨p.mem, fun _ _ => rfl⟩

/-- q extends p using only rational entries after the old prefix. -/
structure Ext : Prop where
  le : p.n ≤ q.n
  agree : ∀ j < p.n, q.x j = p.x j
  rat : ∀ j, p.n ≤ j → j < q.n → ∃ a : ℚ, q.x j = (a : ℝ)

theorem refl : p.Ext p := ⟨le_rfl, fun _ _ => rfl, fun _ h h' => (h'.not_ge h).elim⟩

variable {p q r}

theorem Ext.trans (h : p.Ext q) (g : q.Ext r) : p.Ext r := by
  refine ⟨h.le.trans g.le, fun j hj => ?_, fun j hj hj' => ?_⟩
  · rw [g.agree j (hj.trans_le h.le), h.agree j hj]
  · rcases lt_or_ge j q.n with hl|hl
    · rw [g.agree j hl]
      exact h.rat j hj hl
    exact g.rat j hl hj'

theorem Ext.sub (h : p.Ext q) : q.cell ⊆ p.cell := fun _ hz =>
  ⟨hz.1, fun j hj => (hz.2 j (hj.trans_le h.le)).trans (h.agree j hj)⟩

lemma energy_eq {z : H} (hz : z ∈ p.cell) : energy p.n z = energy p.n p.x :=
  Finset.sum_congr rfl fun i hi => by rw [hz.2 i (Finset.mem_range.mp hi)]

lemma trunc_eq {z : H} (hz : z ∈ p.cell) : trunc p.n z = trunc p.n p.x :=
  Finset.sum_congr rfl fun i hi => by rw [hz.2 i (Finset.mem_range.mp hi)]

variable (p)

theorem shrink (hu : IsOpen U) {M : ℝ} (hb : ∀ x ∈ U, ‖x‖ ≤ M)
    (ε : ℝ) (he : 0 < ε) :
    ∃ q : Node U, p.Ext q ∧ p.n < q.n ∧ ∀ a ∈ q.cell, ∀ b ∈ q.cell, dist a b < ε := by
  let S := (fun z : H => ‖z‖^2) '' p.cell
  have bn : BddAbove S := by
    refine ⟨M^2, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg z) (hb z hz.1) _
  have hn : S.Nonempty := ⟨_, p.x, p.here, rfl⟩
  let d := sSup S - (ε/2)^2
  have hd : d < sSup S := sub_lt_self _ (by positivity)
  obtain ⟨_, ⟨x, hx, rfl⟩, hdx⟩ := exists_lt_of_lt_csSup hn hd
  obtain ⟨m, hm, hm'⟩ := ((eventually_gt_atTop p.n).and
    ((energy_tendsto x).eventually (lt_mem_nhds hdx))).exists
  have hW := hu.inter (isOpen_lt (show Continuous (fun _ : H => d) from continuous_const) (energy_cont m))
  obtain ⟨z, ⟨hz, hz'⟩, heq, hrat⟩ := rational_block hW p.n m (x := x) ⟨hx.1, hm'⟩
  let q : Node U := ⟨m, z, hz⟩
  have hq : p.Ext q := ⟨hm.le, fun j hj => (heq j hj).trans (hx.2 j hj), hrat⟩
  have hez : d < energy q.n q.x := hz'
  have close (a : H) (ha : a ∈ q.cell) : dist a (trunc q.n q.x) < ε/2 := by
    rw [dist_eq_norm, ← trunc_eq ha]
    have ub : ‖a‖^2 ≤ sSup S := le_csSup bn ⟨a, hq.sub ha, rfl⟩
    have ht := tail_sq q.n a
    rw [energy_eq ha] at ht
    unfold d at hez
    nlinarith [norm_nonneg (a - trunc q.n a)]
  refine ⟨q, hq, hm, fun a ha b hb' => ?_⟩
  exact lt_of_le_of_lt (dist_triangle_right a b (trunc q.n q.x)) (by linarith [close a ha, close b hb'])

end Node
end Menger

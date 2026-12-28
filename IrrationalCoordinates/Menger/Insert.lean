module

public import IrrationalCoordinates.Menger.Fusion
public import Mathlib.Topology.Baire.CompleteMetrizable

@[expose] public section

/-! # Inserting an irrational entry

There are only countably many tests after specifying a finite rational
continuation and a rational tolerance. Their feasible parameter sets
are open. Avoid all their frontiers at once. -/

noncomputable section
open Set Filter Topology
namespace Menger.Node
variable {U : Set H} (p : Node U)

private theorem generic {ι : Type} [Countable ι] (V : ι → Set ℝ)
    (ho : ∀ i, IsOpen (V i)) {G : Set ℝ} (hg : IsOpen G) (hne : G.Nonempty) :
    ∃ a ∈ G, Irrational a ∧ ∀ i, a ∈ closure (V i) → a ∈ V i := by
  let F : ℚ ⊕ ι → Set ℝ := Sum.elim (fun q => {(q : ℝ)}ᶜ) (fun i => (frontier (V i))ᶜ)
  have op : ∀ j, IsOpen (F j) := by
    rintro (q | i)
    · exact isClosed_singleton.isOpen_compl
    · exact isClosed_frontier.isOpen_compl
  have de : ∀ j, Dense (F j) := by
    rintro (q | i)
    · exact dense_compl_singleton (q : ℝ)
    · apply interior_eq_empty_iff_dense_compl.mp
      simpa only [frontier_compl] using interior_frontier (ho i).isClosed_compl
  obtain ⟨a, ha, hag⟩ := (dense_iInter_of_isOpen op de).exists_mem_open hg hne
  replace ha := mem_iInter.mp ha
  refine ⟨a, hag, ?_, ?_⟩
  · rintro ⟨q, hq⟩
    exact ha (.inl q) (show a = (q : ℝ) from hq.symm)
  · intro i hi
    by_contra hn
    exact ha (.inr i) (show a ∈ frontier (V i) by rw [(ho i).frontier_eq]; exact ⟨hi, hn⟩)

/-- A slice parameter records entry n, with finitely many rational
constraints after it. The other coordinates are free. -/
private def slice (m : ℕ) (u : Fin m → ℚ) (W : Set H) : Set ℝ :=
  {a | ∃ z ∈ W, (∀ j < p.n, z j = p.x j) ∧ z p.n = a ∧
    ∀ i : Fin m, p.n < i.val → z i.val = (u i : ℝ)}

private theorem slice_open (m : ℕ) (u : Fin m → ℚ) {W : Set H} (hw : IsOpen W) :
    IsOpen (p.slice m u W) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro a ⟨z, hz, hpre, rfl, hpost⟩
  have h := (hw.preimage (change_cont z p.n)).mem_nhds
    (show z p.n ∈ change z p.n ⁻¹' W by simpa using hz)
  refine mem_of_superset h fun b hb => ⟨change z p.n b, hb, ?_, change_at .., ?_⟩
  · intro j hj
    rw [change_other hj.ne, hpre j hj]
  · intro i hi
    rw [change_other hi.ne', hpost i hi]

theorem insert_irrational (hu : IsOpen U) {C : Set H} (h : p.Holds C) :
    ∃ r : Node U, r.n = p.n + 1 ∧ (∀ i < p.n, r.x i = p.x i) ∧ Irrational (r.x p.n) ∧
      r.Holds C := by
  classical
  let V : (Σ m : ℕ, (Fin m → ℚ) × ℚ) → Set ℝ := fun j =>
    p.slice j.1 j.2.1 (U ∩ near C j.2.2)
  have hv : ∀ j, IsOpen (V j) := fun j =>
    p.slice_open _ _ (hu.inter (near_open C j.2.2))
  obtain ⟨a, ha, hirr, hgen⟩ := generic V hv (hu.preimage (change_cont p.x p.n))
    ⟨p.x p.n, by simpa using p.mem⟩
  let r : Node U := ⟨p.n + 1, change p.x p.n a, ha⟩
  have hr (j : ℕ) (hj : j < p.n) : r.x j = p.x j := change_other hj.ne _ _
  have hra : r.x p.n = a := change_at ..
  refine ⟨r, rfl, hr, hra.symm ▸ hirr, ?_⟩
  intro q hq e he
  have hlen : p.n < q.n := hq.le
  have ht (i : Fin q.n) : ∃ b : ℚ, p.n < i.val → q.x i.val = (b : ℝ) := by
    by_cases hi : p.n < i.val
    · obtain ⟨b, hb⟩ := hq.rat i hi i.isLt
      exact ⟨b, fun _ => hb⟩
    exact ⟨0, fun h' => (hi h').elim⟩
  choose u hu' using ht
  have hpre (i : ℕ) (hi : i < p.n) : q.x i = p.x i :=
    (hq.agree i (Nat.lt_succ_of_lt hi)).trans (hr i hi)
  have hmid : q.x p.n = a := (hq.agree _ (Nat.lt_succ_self _)).trans hra
  have hmain : a ∈ closure (p.slice q.n u (U ∩ near C e)) := by
    refine mem_closure_iff.mpr fun o hop hoa => ?_
    obtain ⟨b, hbo, x, hx, hxpre, hxb, hxpost⟩ := rat_mem_open
      (hop.inter (p.slice_open _ u hu)) ⟨a, hoa, q.x, q.mem, hpre, hmid, hu'⟩
    let s : Node U := ⟨q.n, x, hx⟩
    have hps : p.Ext s := by
      refine ⟨hlen.le, hxpre, fun j hj hj' => ?_⟩
      rcases hj.eq_or_lt with hje | hjl
      · subst j
        exact ⟨b, hxb⟩
      exact ⟨u ⟨j, hj'⟩, hxpost ⟨j, hj'⟩ hjl⟩
    obtain ⟨z, hz, hnear⟩ := h s hps e he
    refine ⟨b, hbo, z, ⟨hz.1, hnear⟩, (hps.sub hz).2, (hz.2 _ hlen).trans hxb, ?_⟩
    exact fun i hi => (hz.2 i i.isLt).trans (hxpost i hi)
  obtain ⟨z, ⟨hz, hne⟩, hzp, hza, hzu⟩ := hgen ⟨q.n, u, e⟩ hmain
  refine ⟨z, ⟨hz, fun j hj => ?_⟩, hne⟩
  rcases lt_trichotomy j p.n with hp | hp | hp
  · exact (hzp j hp).trans (hpre j hp).symm
  · subst j
    exact hza.trans hmid.symm
  exact (hzu ⟨j, hj⟩ hp).trans (hu' ⟨j, hj⟩ hp).symm

end Menger.Node

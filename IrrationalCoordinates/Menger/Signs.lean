module

public import IrrationalCoordinates.Menger.Statement

@[expose] public section

/-! # Ambient signs from relative partitions

We only extend the open sides to the ambient space. Intersect each
extension with the permitted strict half-space and adjoin its forced
half-space. This controls signs even off the given subspace. -/

noncomputable section
open Set
namespace Menger

private theorem detector {G : Set H} (h : IsOpen G) :
    ∃ u : H → ℝ, Continuous u ∧ (∀ x ∈ G, 0 < u x) ∧ ∀ x ∉ G, u x = 0 := by
  by_cases hn : Gᶜ.Nonempty
  · exact ⟨fun x => Metric.infDist x Gᶜ, Metric.continuous_infDist_pt _,
      fun x hx => (h.isClosed_compl.notMem_iff_infDist_pos hn).mp (fun h' => h' hx),
      fun _ hx => Metric.infDist_zero_of_mem hx⟩
  · exact ⟨fun _ => 1, continuous_const, fun _ _ => one_pos,
      fun x hx => (hn ⟨x, hx⟩).elim⟩

private theorem extend_side {S : Set H} (g : H → ℝ) (hg : Continuous g)
    (U : Set S) (hu : IsOpen U)
    (hl : ∀ x : S, g x.val ≤ -1 → x ∈ U) (hr : ∀ x : S, 1 ≤ g x.val → x ∉ U) :
    ∃ u : H → ℝ, Continuous u ∧
      (∀ x, g x < -1 → 0 < u x) ∧ (∀ x, 1 < g x → u x = 0) ∧
      (∀ x : S, x ∈ U → 0 < u x.val) ∧ ∀ x : S, x ∉ U → u x.val = 0 := by
  obtain ⟨T, ht, he⟩ : ∃ T : Set H, IsOpen T ∧ (Subtype.val : S → H) ⁻¹' T = U :=
    isOpen_induced_iff.mp hu
  let G := {x | g x < -1} ∪ (T ∩ {x | g x < 1})
  have hG : IsOpen G :=
    (isOpen_lt hg continuous_const).union (ht.inter (isOpen_lt hg continuous_const))
  have hS (x : S) : x.val ∈ G ↔ x ∈ U := by
    have hc : x.val ∈ T ↔ x ∈ U := by rw [← he]; rfl
    exact ⟨fun h => h.elim (fun h' => hl x (le_of_lt h')) (fun h' => hc.mp h'.1),
      fun h => .inr ⟨hc.mpr h, lt_of_not_ge (fun hv => hr x hv h)⟩⟩
  obtain ⟨u, huc, hp, hz⟩ := detector hG
  refine ⟨u, huc, fun x hx => hp x (.inl hx), ?_, fun x hx => hp _ ((hS x).mpr hx),
    fun x hx => hz _ (fun hm => hx ((hS x).mp hm))⟩
  intro x hx
  apply hz
  rintro (h | ⟨_, h⟩)
  · exact (show g x < -1 from h).not_ge (by linarith)
  · exact hx.not_ge (show g x ≤ 1 from le_of_lt h)

theorem ambient_signs {S : Set H} {k : ℕ} (hd : DimLE S k)
    (g : Fin (k+1) → H → ℝ) (hg : ∀ i, Continuous (g i)) :
    ∃ f : Fin (k+1) → H → ℝ, (∀ i, Continuous (f i)) ∧
      (∀ i x, g i x < -1 → f i x < 0) ∧ (∀ i x, 1 < g i x → 0 < f i x) ∧
      ∀ x ∈ S, ¬ ∀ i, f i x = 0 := by
  let A := fun i => {x : S | g i x.val ≤ -1}
  let B := fun i => {x : S | 1 ≤ g i x.val}
  have hc (i) : IsClosed (A i) ∧ IsClosed (B i) ∧ Disjoint (A i) (B i) := by
    have h := (hg i).comp (continuous_subtypeVal (p := fun x => x ∈ S))
    exact ⟨isClosed_le h continuous_const, isClosed_le continuous_const h,
      disjoint_left.mpr fun x ha hb =>
        (show ¬(1 : ℝ) ≤ -1 by norm_num) (le_trans hb ha)⟩
  obtain ⟨U,V,ho,hcov⟩ := hd A B hc
  have sep (i : Fin (k+1)) : ∃ w : H → ℝ, Continuous w ∧
      (∀ x, g i x < -1 → w x < 0) ∧ (∀ x, 1 < g i x → 0 < w x) ∧
      ∀ x : S, x ∈ U i ∪ V i → w x.val ≠ 0 := by
    obtain ⟨hu,hv,hdis,ha,hb⟩ := ho i
    obtain ⟨u, huc, hup, huz, hu', hu''⟩ :=
      extend_side _ (hg i) _ hu (fun _ hx => ha hx)
        (fun _ hx => disjoint_left.mp hdis.symm (hb hx))
    obtain ⟨v, hvc, hvp, hvz, hv', hv''⟩ :=
      extend_side (fun x => -g i x) (hg i).neg _ hv
        (fun x hx => hb (show 1 ≤ g i x.val by linarith))
        (fun x hx => disjoint_left.mp hdis (ha (show g i x.val ≤ -1 by linarith)))
    refine ⟨fun x => v x - u x, hvc.sub huc, ?_, ?_, ?_⟩
    · intro x hx
      exact sub_neg.mpr ((hvz x (by linarith)).trans_lt (hup x hx))
    · intro x hx
      exact sub_pos.mpr ((huz x hx).trans_lt (hvp x (by linarith)))
    · rintro x (hx | hx)
      · have h0 := hv'' x (disjoint_left.mp hdis hx)
        exact (sub_neg.mpr (h0.trans_lt (hu' x hx))).ne
      · have h0 := hu'' x (disjoint_left.mp hdis.symm hx)
        exact (sub_pos.mpr (h0.trans_lt (hv' x hx))).ne'
  choose f hf using sep
  refine ⟨f, fun i => (hf i).1, fun i => (hf i).2.1, fun i => (hf i).2.2.1, ?_⟩
  intro x hx hz
  obtain ⟨i, hi⟩ := hcov ⟨x,hx⟩
  exact (hf i).2.2.2 _ hi (hz i)

end Menger

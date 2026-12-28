module

public import IrrationalCoordinates.Menger.Insert
public import Mathlib.Topology.UnitInterval

@[expose] public section

/-! # Matching the two irrational-coordinate counts

A closed relation with compact cube fibres projects onto the relevant
boundary. If every lift has too few irrational entries, fix the value
of one more rational entry and add an irrational entry to the tail.
The two counts have to match in at most k steps. -/

noncomputable section
open Set Filter Topology
namespace Menger

abbrev Cube (k : ℕ) := Fin k → unitInterval

namespace Node
variable {U : Set H} {k : ℕ}

theorem holds_nonempty (p : Node U) {C : Set H} (h : p.Holds C) : C.Nonempty := by
  obtain ⟨_, -, y, hy, -⟩ := h p p.refl 1 (by norm_num)
  exact ⟨y, hy⟩

theorem force_member (p : Node U) (hu : IsOpen U) {M : ℝ} (hb : ∀ x ∈ U, ‖x‖ ≤ M)
    {C : Set H} (hc : IsClosed C) (h : p.Holds C)
    {ι : Type} [Countable ι] [Nonempty ι] (D : ι → Set H)
    (cover : ∀ y ∈ frontier U, p.Branch y → y ∈ C → ∃ i, y ∈ D i) :
    ∃ (i : ι) (q : Node U), p.Ext q ∧ q.Holds (D i) := by
  by_contra hn
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  obtain ⟨y, hy, hbr, hyc, hno⟩ := p.fusion hu hb hc h (D ∘ f)
    (fun i q hq hD => hn ⟨f i, q, hq, hD⟩)
  obtain ⟨i, hi⟩ := cover y hy hbr hyc
  obtain ⟨j, rfl⟩ := hf i
  exact hno j hi

/-- A prefix starts with k zeros, and s records the irrational entries fixed so far. -/
structure Trace (p : Node U) (k : ℕ) (s : Finset ℕ) : Prop where
  le : k ≤ p.n
  head : ∀ i < k, p.x i = 0
  bound : ∀ i ∈ s, k ≤ i ∧ i < p.n
  irr : ∀ i < p.n, Irrational (p.x i) ↔ i ∈ s

variable {p q : Node U} {s : Finset ℕ}

theorem Trace.extend (h : p.Trace k s) (e : p.Ext q) : q.Trace k s := by
  refine ⟨h.le.trans e.le, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [e.agree i (hi.trans_le h.le), h.head i hi]
  · exact ⟨(h.bound i hi).1, (h.bound i hi).2.trans_le e.le⟩
  · rcases lt_or_ge i p.n with hl|hl
    · rw [e.agree i hl, h.irr i hl]
    obtain ⟨a, ha⟩ := e.rat _ hl hi
    exact ⟨fun hx => (hx.ne_rat a ha).elim,
      fun hs => ((h.bound i hs).2.not_ge hl).elim⟩

theorem Trace.add (h : p.Trace k s) (hn : q.n = p.n + 1)
    (he : ∀ i < p.n, q.x i = p.x i) (hir : Irrational (q.x p.n)) :
    q.Trace k (insert p.n s) := by
  refine ⟨h.le.trans (by omega), fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [he i (hi.trans_le h.le), h.head i hi]
  · rcases Finset.mem_insert.mp hi with rfl | hs
    · exact ⟨h.le, by omega⟩
    · exact ⟨(h.bound i hs).1, by have := (h.bound i hs).2; omega⟩
  · by_cases h' : i = p.n
    · subst i
      simp [hir]
    have hl : i < p.n := by omega
    rw [he i hl, h.irr i hl]
    simp [h']

theorem Trace.branch {y : H} (h : p.Trace k s) (hy : p.Branch y) :
    (∀ i < k, y i = 0) ∧ ∀ i, Irrational (y i) ↔ i ∈ s := by
  refine ⟨fun i hi => (hy.1 i (hi.trans_le h.le)).trans (h.head _ hi), fun i => ?_⟩
  rcases lt_or_ge i p.n with hl|hl
  · rw [hy.1 _ hl, h.irr i hl]
  obtain ⟨a, ha⟩ := hy.2 _ hl
  exact ⟨fun hx => (hx.ne_rat a ha).elim,
    fun hs => ((h.bound i hs).2.not_ge hl).elim⟩

end Node

/-- An exact matching in a boundary relation. The head of y vanishes.
Its irrational tail indices and the irrational indices of t total k. -/
theorem boundary_matching {k : ℕ} (hk : 0 < k) {U : Set H}
    (hu : IsOpen U) {M : ℝ} (hb : ∀ x ∈ U, ‖x‖ ≤ M) (h0 : (0 : H) ∈ U)
    {L : Set (H × Cube k)} (hl : IsClosed L)
    (cover : ∀ y ∈ frontier U, (∀ i < k, y i = 0) → ∃ t, (y, t) ∈ L) :
    ∃ y : H, ∃ t : Cube k, (y, t) ∈ L ∧ (∀ i < k, y i = 0) ∧
      ∃ (s : Finset ℕ) (I : Finset (Fin k)),
        (∀ i ∈ s, k ≤ i) ∧ (∀ i, Irrational (y i) ↔ i ∈ s) ∧
        (∀ i, Irrational (t i : ℝ) ↔ i ∈ I) ∧ s.card + I.card = k := by
  classical
  let : NeZero k := ⟨hk.ne'⟩
  by_contra hn
  have grow (n : ℕ) : ∃ (p : Node U) (s : Finset ℕ) (J : Finset (Fin k))
      (E : Set (H × Cube k)), p.Trace k s ∧ s.card = n ∧ J.card = n ∧
      IsClosed E ∧ E ⊆ L ∧ (∀ z ∈ E, ∀ i ∈ J, ¬ Irrational (z.2 i : ℝ)) ∧
      p.Holds (Prod.fst '' E) := by
    induction n with
    | zero =>
      let r : Node U := ⟨k, 0, h0⟩
      have ht : r.Trace k ∅ := by
        refine ⟨le_rfl, fun _ _ => rfl, by simp, ?_⟩
        intro i _
        simp [r]
      obtain ⟨_, p, hp, hh⟩ := r.force_member hu hb isClosed_univ r.holds_univ
        (fun _ : Unit => Prod.fst '' L) (by
          intro y hy hy' _
          obtain ⟨t, ht'⟩ := cover y hy (ht.branch hy').1
          exact ⟨(), (y,t), ht', rfl⟩)
      exact ⟨p, ∅, ∅, L, ht.extend hp, rfl, rfl, hl, subset_rfl, by simp, hh⟩
    | succ n ih =>
      obtain ⟨p, s, J, E, ht, hs, hj, he, hel, hrat, hh⟩ := ih
      let D (a : Fin k × ℚ) := E ∩ {z | a.1 ∉ J ∧ (z.2 a.1 : ℝ) = (a.2 : ℝ)}
      have hcover : ∀ y ∈ frontier U, p.Branch y → y ∈ Prod.fst '' E →
          ∃ a, y ∈ Prod.fst '' D a := by
        rintro _ _ hbry ⟨⟨y,t⟩, hyt, rfl⟩
        obtain ⟨hzero, hirr⟩ := ht.branch hbry
        by_contra hno
        apply hn
        refine ⟨y, t, hel hyt, hzero, s, Jᶜ, fun i hi => (ht.bound i hi).1, hirr, ?_, ?_⟩
        · intro i
          rw [Finset.mem_compl]
          refine ⟨fun hi hiJ => hrat _ hyt i hiJ hi, ?_⟩
          rintro hi ⟨a, ha⟩
          exact hno ⟨(i, a), (y,t), ⟨hyt, hi, ha.symm⟩, rfl⟩
        · rw [Finset.card_compl, Fintype.card_fin]
          have hle := Finset.card_le_univ J
          rw [Fintype.card_fin] at hle
          omega
      obtain ⟨a, q, hq, hh'⟩ := p.force_member hu hb
        (isClosedMap_fst_of_compactSpace E he) hh (fun a => Prod.fst '' D a) hcover
      obtain ⟨_, z, hz, -⟩ := q.holds_nonempty hh'
      have hai : a.1 ∉ J := hz.2.1
      obtain ⟨r, hr, heq, hir, hh''⟩ := q.insert_irrational hu hh'
      have htq := ht.extend hq
      have hns : q.n ∉ s := fun hi => (lt_irrefl _ (htq.bound _ hi).2)
      refine ⟨r, insert q.n s, insert a.1 J, D a, htq.add hr heq hir,
        by rw [Finset.card_insert_of_notMem hns, hs],
        by rw [Finset.card_insert_of_notMem hai, hj], ?_, fun _ hx => hel hx.1, ?_, hh''⟩
      · have heq' : IsClosed {z : H × Cube k | (z.2 a.1 : ℝ) = (a.2 : ℝ)} :=
          isClosed_eq (continuous_subtypeVal.comp ((continuous_apply _).comp continuous_snd))
            continuous_const
        simpa [D, hai] using he.inter heq'
      · intro w hw i hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact fun hi' => hi'.ne_rat a.2 hw.2.2
        exact hrat w hw.1 i hi'
  obtain ⟨_, _, J, _, _, _, hj, -⟩ := grow (k+1)
  have hle := Finset.card_le_univ J
  rw [Fintype.card_fin, hj] at hle
  omega

end Menger

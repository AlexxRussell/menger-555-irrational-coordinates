module

public import IrrationalCoordinates.Menger.Cover

@[expose] public section

/-! # From partitions to small open refinements

Enlarge the closed pairs successively, keeping the two sides disjoint
within each pair. Once a tuple covers the space this persists through
all further enlargements. -/

noncomputable section
open Set
namespace Menger.Cover

variable {X : Type*} [TopologicalSpace X] [NormalSpace X]
variable {ι : Type} {n : ℕ}

private def Pairs (A B : ι → Set X) : Prop :=
  ∀ i, IsClosed (A i) ∧ IsClosed (B i) ∧ Disjoint (A i) (B i)

private def Spans (A B : ι → Set X) (e : Fin (n+1) ↪ ι) : Prop :=
  ∀ x, ∃ j, x ∈ A (e j) ∪ B (e j)

private theorem enlarge (hd : DimLE X n) {A B : ι → Set X} (h : Pairs A B)
    (e : Fin (n+1) ↪ ι) :
    ∃ F G : ι → Set X, Pairs F G ∧ (∀ i, A i ⊆ F i ∧ B i ⊆ G i) ∧ Spans F G e := by
  classical
  obtain ⟨U, V, ho, hc⟩ := hd (A ∘ e) (B ∘ e) (fun j => h (e j))
  let W : Fin (n+1) × Bool → Set X := fun a => if a.2 then U a.1 else V a.1
  have op : ∀ a, IsOpen (W a) := by
    rintro ⟨j,_|_⟩
    · exact (ho j).2.1
    · exact (ho j).1
  have cv (x : X) : ∃ a, x ∈ W a := by
    obtain ⟨j, hj⟩ := hc x
    exact hj.elim (fun h' => ⟨(j,true), h'⟩) (fun h' => ⟨(j,false), h'⟩)
  obtain ⟨K, hk, hsub, hcv⟩ := shrink op cv
  let F := Function.extend e (fun j => A (e j) ∪ K (j,true)) A
  let G := Function.extend e (fun j => B (e j) ∪ K (j,false)) B
  have he (j) : F (e j) = A (e j) ∪ K (j,true) := e.injective.extend_apply _ _ _
  have he' (j) : G (e j) = B (e j) ∪ K (j,false) := e.injective.extend_apply _ _ _
  have each (i : ι) : (IsClosed (F i) ∧ IsClosed (G i) ∧ Disjoint (F i) (G i)) ∧
      (A i ⊆ F i ∧ B i ⊆ G i) := by
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := hi
      rw [he, he']
      obtain ⟨_, _, hdis, ha, hb⟩ := ho j
      have hF : A (e j) ∪ K (j,true) ⊆ U j := union_subset ha (hsub (j,true))
      have hG : B (e j) ∪ K (j,false) ⊆ V j := union_subset hb (hsub (j,false))
      exact ⟨⟨(h _).1.union (hk _), (h _).2.1.union (hk _), hdis.mono hF hG⟩,
        subset_union_left, subset_union_left⟩
    · have hF : F i = A i := Function.extend_apply' _ _ _ hi
      have hG : G i = B i := Function.extend_apply' _ _ _ hi
      rw [hF,hG]
      exact ⟨h i, subset_rfl, subset_rfl⟩
  refine ⟨F, G, fun i => (each i).1, fun i => (each i).2, fun x => ?_⟩
  obtain ⟨⟨j,b⟩, hx⟩ := hcv x
  refine ⟨j, ?_⟩
  rw [he,he']
  cases b with
  | false => exact .inr (.inr hx)
  | true => exact .inl (.inr hx)

private theorem simultaneous (hd : DimLE X n) {A B : ι → Set X} (h : Pairs A B)
    (s : Finset (Fin (n+1) ↪ ι)) :
    ∃ F G : ι → Set X, Pairs F G ∧ (∀ i, A i ⊆ F i ∧ B i ⊆ G i) ∧ ∀ e ∈ s, Spans F G e := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨A, B, h, fun _ => ⟨subset_rfl, subset_rfl⟩, by simp⟩
  | @insert e s _ ih =>
    obtain ⟨F,G,hp,hsub,hcov⟩ := ih
    obtain ⟨F',G',hp',hsub',hc⟩ := enlarge hd hp e
    refine ⟨F', G', hp', fun i => ⟨(hsub i).1.trans (hsub' i).1,
      (hsub i).2.trans (hsub' i).2⟩, fun f hf => ?_⟩
    rcases Finset.mem_insert.mp hf with rfl|hm
    · exact hc
    intro x
    obtain ⟨i,hi⟩ := hcov f hm x
    exact ⟨i, union_subset_union (hsub' _).1 (hsub' _).2 hi⟩

theorem refine_cover (hd : DimLE X n) : CoverLE X n := by
  classical
  intro ι hι U ho hc
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite (Fin (n+1) ↪ ι)
  obtain ⟨A, hA, hsub, hcov⟩ := shrink ho hc
  have h : Pairs A (fun i => (U i)ᶜ) :=
    fun i => ⟨hA i, (ho i).isClosed_compl,
      disjoint_left.mpr fun _ ha hb => hb (hsub i ha)⟩
  obtain ⟨F,G,hpair,hinc,hall⟩ := simultaneous hd h Finset.univ
  let f := Fintype.equivFin ι
  let prior (i : ι) := Finset.univ.filter fun j => f j < f i
  let V (i : ι) := (G i)ᶜ ∩ ⋂ j ∈ prior i, (F j)ᶜ
  refine ⟨ι, hι, V, fun i => ?_, fun x => ?_, fun i => ?_, fun x s hs => ?_⟩
  · exact (hpair i).2.1.isOpen_compl.inter
      (isOpen_biInter_finset fun j _ => (hpair j).1.isOpen_compl)
  · let T := Finset.univ.filter fun i => x ∈ F i
    obtain ⟨i, hi⟩ := hcov x
    have hn : T.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hinc i).1 hi⟩⟩
    obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image T f hn
    refine ⟨j, disjoint_left.mp (hpair j).2.2 (Finset.mem_filter.mp hj).2,
      mem_iInter₂.mpr fun l hl hxl => ?_⟩
    exact (Finset.mem_filter.mp hl).2.not_ge
      (hmin l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxl⟩))
  · refine ⟨i, fun x hx => Classical.byContradiction fun hn => hx.1 ((hinc i).2 hn)⟩
  · by_contra! hl
    have hn : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s f hn
    have hle : Fintype.card (Fin (n+1)) ≤ (s.erase i).card := by
      rw [Fintype.card_fin, Finset.card_erase_of_mem hi]
      omega
    obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset hle
    obtain ⟨j,hj⟩ := hall e (Finset.mem_univ _) x
    have hj' : e j ∈ s.erase i := he ⟨j,rfl⟩
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hj'
    have hlt := lt_of_le_of_ne (hmax (e j) hm) (fun heq => hne (f.injective heq))
    have hpr : e j ∈ prior i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    exact hj.elim (mem_iInter₂.mp (hs i hi).2 _ hpr) (hs _ hm).1

end Menger.Cover

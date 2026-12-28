module

public import IrrationalCoordinates.Menger.Plane
public import IrrationalCoordinates.Menger.Miranda
public import IrrationalCoordinates.Menger.Signs
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

@[expose] public section

/-! # Lower bound

The k coordinate pairs and one norm pair are essential. The extra
pair bounds the path component in the parameter space of translated
cubes. A boundary point on the zero-head slice has a lift to the cube. -/

noncomputable section
open Set Topology
namespace Menger
variable {k : ℕ}

private def test (k : ℕ) : Fin (k+1) → H → ℝ :=
  Fin.cons (α := fun _ => H → ℝ) (fun z => ‖z‖ - (2 * (k : ℝ) + 2))
    (fun i z => z i.val)

private theorem test_cont (i : Fin (k+1)) : Continuous (test k i) := by
  cases i using Fin.cases with
  | zero =>
    simp only [test, Fin.cons_zero]
    exact continuous_norm.sub continuous_const
  | succ i => simpa [test] using coord_cont i.val

private def narrow (k : ℕ) : Set H := {y | ∀ i : Fin k, |y i.val| < 1}

private theorem narrow_open : IsOpen (narrow k) := by
  have he : narrow k = ⋂ i : Fin k, {y : H | |y i.val| < 1} := by
    ext y
    simp [narrow]
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (coord_cont i.val).abs continuous_const

private def zeros (f : Fin (k+1) → H → ℝ) : Set (H × Cube k) :=
  {z | ∀ i, f i (plane z.2 + z.1) = 0}

private theorem zeros_closed {f : Fin (k+1) → H → ℝ} (hf : ∀ i, Continuous (f i)) :
    IsClosed (zeros f) := by
  have he : zeros f = ⋂ i, {z : H × Cube k | f i (plane z.2 + z.1) = 0} := by
    ext z
    simp [zeros]
  rw [he]
  exact isClosed_iInter fun i =>
    isClosed_eq ((hf i).comp ((plane_cont.comp continuous_snd).add continuous_fst)) continuous_const

private theorem inner_test (t : Cube k) : test k 0 (plane t + 0) < -1 := by
  simp only [test, Fin.cons_zero, add_zero]
  linarith [plane_bound t]

private theorem outer_test (t : Cube k) {y : H} (hy : 4 * (k : ℝ) + 4 < ‖y‖) :
    1 < test k 0 (plane t + y) := by
  have hn := norm_sub_le (plane t + y) (plane t)
  rw [add_sub_cancel_left] at hn
  simp only [test, Fin.cons_zero]
  linarith [plane_bound t]

private theorem cross {f : Fin (k+1) → H → ℝ} (hf : ∀ i, Continuous (f i))
    (lo : ∀ i z, test k i z < -1 → f i z < 0)
    (hi : ∀ i z, 1 < test k i z → 0 < f i z)
    {y : H} (hy : 4 * (k : ℝ) + 4 < ‖y‖)
    (γ : Path (0 : H) y) (hg : ∀ u, γ u ∈ narrow k) :
    ∃ u : unitInterval, γ u ∈ Prod.fst '' zeros f := by
  let tail := fun x : Cube (k+1) => fun i : Fin k => x i.succ
  let z := fun x : Cube (k+1) => plane (tail x) + γ (x 0)
  have ht : Continuous tail := continuous_pi fun i => continuous_apply _
  have hz : Continuous z :=
    (plane_cont.comp ht).add (γ.continuous.comp (continuous_apply 0))
  have hlo (i : Fin (k+1)) (x : Cube (k+1)) (hx : x i = 0) : f i (z x) < 0 := by
    apply lo
    cases i using Fin.cases with
    | zero =>
      unfold z
      rw [hx, γ.source]
      exact inner_test _
    | succ j =>
      have h : |γ (x 0) j.val| < 1 := hg (x 0) j
      change test k j.succ (plane (tail x) + γ (x 0)) < -1
      simp only [test, Fin.cons_succ, FunLike.coe_add, Pi.add_apply, plane_at, tail, hx]
      norm_num
      linarith [(abs_lt.mp h).2]
  have hhi (i : Fin (k+1)) (x : Cube (k+1)) (hx : x i = 1) : 0 < f i (z x) := by
    apply hi
    cases i using Fin.cases with
    | zero =>
      unfold z
      rw [hx, γ.target]
      exact outer_test _ hy
    | succ j =>
      have h : |γ (x 0) j.val| < 1 := hg (x 0) j
      change 1 < test k j.succ (plane (tail x) + γ (x 0))
      simp only [test, Fin.cons_succ, FunLike.coe_add, Pi.add_apply, plane_at, tail, hx]
      norm_num
      linarith [(abs_lt.mp h).1]
  obtain ⟨x,hx⟩ := miranda (fun i x => f i (z x)) (fun i => (hf i).comp hz) hlo hhi
  exact ⟨x 0, (γ (x 0), tail x), hx, rfl⟩

theorem lower (hk : 0 < k) : ¬ DimLE (stratum k) k := by
  intro hd
  obtain ⟨f,hf,lo,hi,avoid⟩ := ambient_signs hd (test k) test_cont
  let V := narrow k ∩ (Prod.fst '' zeros f)ᶜ
  have ho : IsOpen V :=
    narrow_open.inter (isClosedMap_fst_of_compactSpace _ (zeros_closed hf)).isOpen_compl
  have h0 : (0 : H) ∈ V := by
    refine ⟨fun i => by simp, ?_⟩
    rintro ⟨⟨y,t⟩, hyt, he⟩
    change y = 0 at he
    subst y
    exact (lo _ _ (inner_test t)).ne (hyt 0)
  let U := pathComponentIn V 0
  have hu : IsOpen U := ho.pathComponentIn _
  have hb : ∀ y ∈ U, ‖y‖ ≤ 4 * (k : ℝ) + 4 := by
    rintro y ⟨γ, hγ⟩
    by_contra! hy
    obtain ⟨u,hu'⟩ := cross hf lo hi hy γ (fun a => (hγ a).1)
    exact (hγ u).2 hu'
  have cover (y : H) (hy : y ∈ frontier U) (hn : ∀ i < k, y i = 0) :
      ∃ t, (y,t) ∈ zeros f := by
    by_contra h
    have hv : y ∈ V := by
      refine ⟨fun i => by simp [hn i i.isLt], ?_⟩
      rintro ⟨⟨w,t⟩, hw, he⟩
      change w = y at he
      subst w
      exact h ⟨t,hw⟩
    obtain ⟨x,hxy,hx⟩ := mem_closure_iff.mp hy.1 _ (ho.pathComponentIn y)
      (mem_pathComponentIn_self hv)
    have he := (pathComponentIn_congr hxy).symm.trans (pathComponentIn_congr hx)
    have hmem : y ∈ U := by
      unfold U
      rw [← he]
      exact mem_pathComponentIn_self hv
    exact hy.2 (hu.interior_eq.symm ▸ hmem)
  obtain ⟨y,t,hy,hz,s,I,hs,hir,ht,hc⟩ :=
    boundary_matching hk hu hb (mem_pathComponentIn_self h0) (zeros_closed hf) cover
  exact avoid _ (count_plane hz hs hir ht hc) hy

end Menger

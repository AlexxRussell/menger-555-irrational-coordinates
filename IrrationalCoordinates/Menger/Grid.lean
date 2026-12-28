module

public import IrrationalCoordinates.Menger.Cochain

@[expose] public section

/-! # Discrete intermediate value theorem on a cube

Summing a coboundary telescopes in each axis. When each label is fixed
on its two opposite faces, the sum of the top cochain is one. Some cell
therefore sees a change in every label. -/

namespace Menger.Grid
open Finset
variable {ι : Type} [DecidableEq ι]

def total (N : ℕ) : List ι → Point ι → (Point ι → Bit) → Bit
  | [], x, f => f x
  | i :: l, x, f => ∑ n ∈ range N, total N l (shift x i n) f

variable (N : ℕ)

theorem total_add (l : List ι) (x : Point ι) (f g : Point ι → Bit) :
    total N l x (fun y => f y + g y) = total N l x f + total N l x g := by
  induction l generalizing x with
  | nil => rfl
  | cons _ _ ih => simp only [total, ih, sum_add_distrib]

theorem total_sum (l : List ι) (x : Point ι) (s : Finset ι) (f : ι → Point ι → Bit) :
    total N l x (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, total N l x (f i) := by
  induction l generalizing x with
  | nil => rfl
  | cons _ _ ih =>
    simp only [total, ih]
    rw [sum_comm]

theorem total_shift (l : List ι) (x : Point ι) (f : Point ι → Bit) (i : ι) (m : ℕ) :
    total N l x (fun y => f (shift y i m)) = total N l (shift x i m) f := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    simp only [total, ih]
    exact sum_congr rfl fun n _ => by rw [shift_comm x j i]

theorem telescope (l : List ι) (x : Point ι) (i : ι) (hi : i ∈ l) (f : Point ι → Bit) :
    total N l x (fun y => f y + f (shift y i 1)) =
      total N (l.erase i) x f + total N (l.erase i) (shift x i N) f := by
  induction l generalizing x with
  | nil => simp at hi
  | cons j l ih =>
    by_cases h : j = i
    · subst j
      rw [List.erase_cons_head, total]
      simp only [total_add, total_shift, shift_add]
      simpa only [CharTwo.sub_eq_add, shift_zero] using
        sum_range_sub' (fun n => total N l (shift x i n) f) N
    · have hi' := (List.mem_cons.mp hi).resolve_left (Ne.symm h)
      rw [List.erase_cons_tail (by simpa using h)]
      simp only [total, ih _ hi', sum_add_distrib]
      congr 1
      exact sum_congr rfl fun n _ => by rw [shift_comm x j i]

theorem stokes (l : List ι) (x : Point ι) (c : Cochain ι) :
    total N l x (delta c l.toFinset) =
      ∑ i ∈ l.toFinset, (total N (l.erase i) x (c (l.toFinset.erase i)) +
        total N (l.erase i) (shift x i N) (c (l.toFinset.erase i))) := by
  let f (i : ι) (y : Point ι) := c (l.toFinset.erase i) y + c (l.toFinset.erase i) (shift y i 1)
  refine (total_sum N l x l.toFinset f).trans ?_
  exact sum_congr rfl fun i hi => telescope N l x i (List.mem_toFinset.mp hi) _

theorem total_congr (l : List ι) (x : Point ι) (i : ι) (hi : i ∉ l)
    {f g : Point ι → Bit} (h : ∀ y, y i = x i → f y = g y) :
    total N l x f = total N l x g := by
  induction l generalizing x with
  | nil => exact h x rfl
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at hi
    rw [total, total]
    refine sum_congr rfl fun n _ => ih _ hi.2 ?_
    intro y hy
    exact h y (hy.trans (shift_other x hi.1 _))

theorem total_zero (l : List ι) (x : Point ι) :
    total N l x (fun _ => 0) = 0 := by
  induction l generalizing x with
  | nil => rfl
  | cons _ _ ih => simp [total, ih]

theorem total_ne_zero (l : List ι) (x : Point ι) (f : Point ι → Bit)
    (h : total N l x f ≠ 0) : ∃ y, f y ≠ 0 := by
  by_contra! hn
  rw [funext hn, total_zero] at h
  exact h rfl

theorem mass (g : ι → Point ι → Bit)
    (lo : ∀ i x, x i = 0 → g i x = 0) (hi : ∀ i x, x i = N → g i x = 1)
    (l : List ι) (hl : l.Nodup) (x : Point ι) (hx : ∀ i ∈ l, x i = 0) :
    total N l x (product g l l.toFinset) = 1 := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi', hl'⟩ := List.nodup_cons.mp hl
    have hx' : x i = 0 := hx i (List.mem_cons_self ..)
    let c : Cochain ι := fun s y => g i y * product g l s y
    change total N (i :: l) x (delta c _) = _
    rw [stokes, sum_eq_single_of_mem i (List.mem_toFinset.mpr (List.mem_cons_self ..))]
    · rw [List.erase_cons_head, List.toFinset_cons,
        erase_insert (show i ∉ l.toFinset by simpa using hi')]
      have bottom : total N l x (c l.toFinset) = 0 := by
        refine (total_congr N l x i hi' (g := fun _ => 0) ?_).trans (total_zero N l x)
        exact fun y hy => by simp [c, lo i y (hy.trans hx')]
      have top : total N l (shift x i N) (c l.toFinset) =
          total N l (shift x i N) (product g l l.toFinset) := by
        apply total_congr N l _ i hi'
        intro y hy
        have hy' : y i = N := by simpa [hx'] using hy
        simp [c, hi i y hy']
      rw [bottom, top, zero_add]
      apply ih hl'
      intro j hj
      have hne : j ≠ i := by rintro rfl; contradiction
      rw [shift_other x hne, hx _ (List.mem_cons_of_mem _ hj)]
    · intro j hj hji
      have hm : j ∈ l := (List.mem_cons.mp (List.mem_toFinset.mp hj)).resolve_left hji
      have hne : j ∉ (i :: l).erase j := hl.not_mem_erase
      let s := (i :: l).toFinset.erase j
      have hnot : j ∉ s := notMem_erase _ _
      have vanish (w : Point ι) (b : Bit) (hb : ∀ z : Point ι, z j = w j → g j z = b) :
          total N ((i :: l).erase j) w (c s) = 0 := by
        refine (total_congr N _ w j hne (g := fun _ => 0) ?_).trans (total_zero ..)
        intro y hy
        have hz := zero_of_constant g l hm s y b (fun z hv => hb z
          (((hv j).resolve_right fun h => hnot h.1).trans hy))
        exact (congrArg (g i y * ·) hz).trans (mul_zero _)
      have hj0 := hx j (List.mem_toFinset.mp hj)
      have hbt := vanish x 0 (fun z hz => lo j z (hz.trans hj0))
      have htp := vanish (shift x j N) 1 (fun z hz => hi j z (by simpa [hj0] using hz))
      exact (congrArg₂ (· + ·) hbt htp).trans (add_zero 0)

theorem mixed [Fintype ι] (g : ι → Point ι → Bit)
    (lo : ∀ i x, x i = 0 → g i x = 0) (hi : ∀ i x, x i = N → g i x = 1) :
    ∃ x : Point ι, ∀ i b, ¬ ∀ y, vertex univ x y → g i y = b := by
  let l := (univ : Finset ι).toList
  have h : total N l 0 (product g l l.toFinset) ≠ 0 :=
    (mass N g lo hi l (nodup_toList _) 0 (fun _ _ => rfl)).trans_ne one_ne_zero
  obtain ⟨y, hy⟩ := total_ne_zero N _ _ _ h
  refine ⟨y, fun i b hf => hy (zero_of_constant g l (j := i) (by simp [l]) _ _ b ?_)⟩
  simpa [l] using hf

end Menger.Grid

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-! # Cubical cochains over the two-element field

Grid points are unrestricted so that all translations commute. The
coboundary sums pairs of opposite faces. Prepending the label i takes
the coboundary after multiplying by its value at the lower vertex. -/

namespace Menger.Grid
open Finset
variable {ι : Type} [DecidableEq ι]

abbrev Point (ι : Type) := ι → ℕ
abbrev Bit := ZMod 2
abbrev Cochain (ι : Type) := Finset ι → Point ι → Bit

def shift (x : Point ι) (i : ι) (n : ℕ) : Point ι :=
  fun j => if j = i then x j + n else x j

@[simp] theorem shift_self (x : Point ι) (i : ι) (n : ℕ) :
    shift x i n i = x i + n := ite_eq_left rfl

@[simp] theorem shift_other (x : Point ι) {i j : ι} (h : j ≠ i) (n : ℕ) :
    shift x i n j = x j := ite_eq_right h

@[simp] theorem shift_zero (x : Point ι) (i : ι) : shift x i 0 = x := by
  funext; simp [shift]

theorem shift_add (x : Point ι) (i : ι) (m n : ℕ) :
    shift (shift x i m) i n = shift x i (m+n) := by
  funext j
  by_cases h : j = i <;> simp [shift, h, Nat.add_assoc]

theorem shift_comm (x : Point ι) (i j : ι) (m n : ℕ) :
    shift (shift x i m) j n = shift (shift x j n) i m := by
  funext a
  simp only [shift]
  split_ifs <;> omega

def delta (c : Cochain ι) : Cochain ι := fun s x =>
  ∑ i ∈ s, (c (s.erase i) x + c (s.erase i) (shift x i 1))

/-- Each codimension-two face occurs twice, once in each order. -/
theorem delta_delta (c : Cochain ι) (s : Finset ι) (x : Point ι) :
    delta (delta c) s x = 0 := by
  simp only [delta, ← sum_add_distrib]
  rw [sum_sigma']
  apply sum_involution (fun a _ => ⟨a.2, a.1⟩)
  · rintro ⟨i,j⟩ _
    simp only
    rw [erase_right_comm (s := s) (a := j) (b := i), shift_comm x j i]
    generalize c _ x = a
    generalize c _ (shift x j 1) = b
    generalize c _ (shift x i 1) = d
    generalize c _ (shift (shift x i 1) j 1) = e
    simpa only [add_assoc, add_left_comm, add_comm] using
      CharTwo.add_self_eq_zero (a + b + (d + e))
  · rintro ⟨i,j⟩ ha _ he
    exact (mem_erase.mp (mem_sigma.mp ha).2).1 (congrArg Sigma.fst he)
  · intro a _
    rfl
  · rintro ⟨i,j⟩ ha
    obtain ⟨hi, hj⟩ := mem_sigma.mp ha
    obtain ⟨hne, hj'⟩ := mem_erase.mp hj
    exact mem_sigma.mpr ⟨hj', mem_erase.mpr ⟨hne.symm, hi⟩⟩

def product (g : ι → Point ι → Bit) : List ι → Cochain ι
  | [] => fun _ _ => 1
  | i :: l => delta fun s x => g i x * product g l s x

theorem closed (g : ι → Point ι → Bit) (l : List ι) (s : Finset ι) (x : Point ι) :
    delta (product g l) s x = 0 := by
  cases l with
  | nil => simp [product, delta, CharTwo.add_self_eq_zero]
  | cons i l => exact delta_delta _ s x

/-- Vertices of the elementary cell at x with active axes s. -/
def vertex (s : Finset ι) (x y : Point ι) : Prop :=
  ∀ i, y i = x i ∨ (i ∈ s ∧ y i = x i + 1)

theorem vertex_lower {s : Finset ι} {x y : Point ι} {i : ι}
    (h : vertex (s.erase i) x y) : vertex s x y := by
  intro j
  exact (h j).imp_right fun h' => ⟨mem_of_mem_erase h'.1, h'.2⟩

theorem vertex_upper {s : Finset ι} {x y : Point ι} {i : ι} (hi : i ∈ s)
    (h : vertex (s.erase i) (shift x i 1) y) : vertex s x y := by
  intro j
  have hj := h j
  by_cases hji : j = i
  · subst j
    simp only [shift_self, notMem_erase, false_and, or_false] at hj
    exact .inr ⟨hi, hj⟩
  rw [shift_other x hji] at hj
  exact hj.imp_right fun h' => ⟨mem_of_mem_erase h'.1, h'.2⟩

/-- A constant label annihilates the product, irrespective of position. -/
theorem zero_of_constant (g : ι → Point ι → Bit) (l : List ι) {j : ι} (hj : j ∈ l)
    (s : Finset ι) (x : Point ι) (b : Bit) (h : ∀ y, vertex s x y → g j y = b) :
    product g l s x = 0 := by
  induction l generalizing s x with
  | nil => simp at hj
  | cons i l ih =>
    rcases List.mem_cons.mp hj with rfl | hmem
    · rw [product]
      have he : delta (fun t y => g j y * product g l t y) s x =
          b * delta (product g l) s x := by
        unfold delta
        rw [Finset.mul_sum]
        refine sum_congr rfl fun a ha => ?_
        have hv : vertex s x (shift x a 1) :=
          vertex_upper ha (fun _ => .inl rfl)
        dsimp only
        rw [h x (fun _ => .inl rfl), h _ hv, mul_add]
      rw [he, closed, mul_zero]
    · rw [product, delta]
      refine sum_eq_zero fun a ha => ?_
      rw [ih hmem _ _ (fun y hy => h y (vertex_lower hy)),
        ih hmem _ _ (fun y hy => h y (vertex_upper ha hy))]
      simp

end Menger.Grid

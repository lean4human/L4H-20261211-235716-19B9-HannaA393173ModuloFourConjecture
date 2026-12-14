import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Hanna
open PowerSeries Finset
noncomputable section
open scoped Classical

def bit (i : ℕ) := 2 * 2 ^ i

theorem bit_lt {a b : ℕ} (h : a < b) : bit a < bit b :=
  Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) h) (by decide)

theorem bit_pos (a : ℕ) : 0 < bit a := by unfold bit; positivity

theorem larger {a b c d : ℕ} (hab : a ≤ b) (hbd : b < d) :
    bit a + bit b < bit c + bit d := by
  have ha : bit a ≤ bit b := (show StrictMono bit from fun _ _ => bit_lt).monotone hab
  have hb : bit (b+1) ≤ bit d := (show StrictMono bit from fun _ _ => bit_lt).monotone hbd
  have he : bit (b+1) = bit b + bit b := by unfold bit; ring
  have := bit_pos c
  omega

theorem ordered_unique {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : bit a + bit b = bit c + bit d) : a = c ∧ b = d := by
  have he : b = d := le_antisymm
    (le_of_not_gt fun h' => (larger hcd h').ne h.symm)
    (le_of_not_gt fun h' => (larger hab h').ne h)
  subst d
  exact ⟨(show StrictMono bit from fun _ _ => bit_lt).injective (Nat.add_right_cancel h), rfl⟩

theorem pair_unique {a b c d : ℕ} (hab : a ≤ b)
    (h : bit a + bit b = bit c + bit d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases le_total c d with hcd | hdc
  · exact Or.inl (ordered_unique hab hcd h)
  · rw [add_comm (bit c)] at h
    exact Or.inr (ordered_unique hab hdc h)

def sparse : PowerSeries (ZMod 4) :=
  mk fun n => if ∃ i, n = bit i then 1 else 0

def pairs (n : ℕ) := (antidiagonal n).filter fun p =>
  (∃ i, p.1 = bit i) ∧ (∃ j, p.2 = bit j)

theorem square_count (n : ℕ) : coeff n (sparse ^ 2) = ((pairs n).card : ZMod 4) := by
  rw [sq, coeff_mul]
  unfold pairs
  rw [← Finset.sum_boole]
  simp only [sparse, coeff_mk]
  apply sum_congr rfl
  intro p _
  split_ifs <;> simp_all

theorem pairs_eq {i j : ℕ} (h : i ≤ j) :
    pairs (bit i + bit j) = {(bit i, bit j), (bit j, bit i)} := by
  ext ⟨x,y⟩
  simp only [pairs, mem_filter, mem_antidiagonal, mem_insert, mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨he, ⟨a,rfl⟩, ⟨b,rfl⟩⟩
    rcases pair_unique h he.symm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨rfl, ⟨i,rfl⟩, ⟨j,rfl⟩⟩
    · exact ⟨add_comm _ _, ⟨j,rfl⟩, ⟨i,rfl⟩⟩

theorem square_cases (n : ℕ) :
    (coeff n (sparse ^ 2) = 0 ∧ ¬ ∃ i j, n = bit i + bit j) ∨
    (coeff n (sparse ^ 2) = 1 ∧ ∃ i, n = bit i + bit i) ∨
    (coeff n (sparse ^ 2) = 2 ∧ ∃ i j, i < j ∧ n = bit i + bit j) := by
  rw [square_count]
  by_cases h : ∃ i j, n = bit i + bit j
  · obtain ⟨i,j,hij,he⟩ : ∃ i j, i ≤ j ∧ n = bit i + bit j := by
      obtain ⟨i,j,rfl⟩ := h
      rcases le_total i j with h | h
      · exact ⟨i,j,h,rfl⟩
      · exact ⟨j,i,h,add_comm _ _⟩
    subst n
    rw [pairs_eq hij]
    right
    rcases hij.eq_or_lt with rfl | hlt
    · exact Or.inl ⟨by simp, i, rfl⟩
    · exact Or.inr ⟨by simp [(bit_lt hlt).ne], i,j,hlt,rfl⟩
  · have he : pairs n = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨x,y⟩ hp
      simp only [pairs, mem_filter, mem_antidiagonal] at hp
      obtain ⟨he, ⟨i,rfl⟩, ⟨j,rfl⟩⟩ := hp
      exact h ⟨i,j,he.symm⟩
    exact Or.inl ⟨by simp [he], h⟩

end
end Hanna

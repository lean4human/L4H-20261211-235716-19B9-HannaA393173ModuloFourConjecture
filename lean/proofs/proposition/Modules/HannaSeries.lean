import HannaPairs

namespace Hanna
open PowerSeries
noncomputable section
open scoped Classical
abbrev PS := PowerSeries (ZMod 4)
def delta : PS := X ^ 2 - sparse ^ 2
def candidate : PS := 1 + X + delta

theorem bit_step (i : ℕ) : bit (i+1) = bit i + bit i := by unfold bit; ring

theorem bit_min (i : ℕ) : 2 ≤ bit i :=
  (show StrictMono bit from fun _ _ => bit_lt).monotone (Nat.zero_le i)

theorem split_bit {n : ℕ} (h : ∃ i, n = bit i) :
    n = 2 ∨ ∃ i, n = bit i + bit i := by
  obtain ⟨i,rfl⟩ := h
  cases i with
  | zero => exact Or.inl rfl
  | succ k => exact Or.inr ⟨k,bit_step k⟩

theorem distinct_not_bit {i j : ℕ} (h : i < j) :
    ¬ ∃ k, bit i + bit j = bit k := by
  intro he
  rcases split_bit he with hn | ⟨k,hk⟩
  · have := bit_min i
    have := bit_min j
    omega
  · obtain ⟨rfl,rfl⟩ := ordered_unique h.le le_rfl hk
    exact lt_irrefl _ h

theorem twice (n : ℕ) : 2 * coeff n delta = 2 * coeff n sparse := by
  rw [delta, map_sub, coeff_X_pow]
  conv => rhs; rw [sparse, coeff_mk]
  rcases square_cases n with ⟨he,hn⟩ | ⟨he,i,rfl⟩ | ⟨he,i,j,hij,rfl⟩
  · rw [he, sub_zero]
    have hi : (∃ i, n = bit i) ↔ n = 2 := by
      constructor
      · intro h
        rcases split_bit h with h | ⟨i,h⟩
        · exact h
        · exact (hn ⟨i,i,h⟩).elim
      · rintro rfl
        exact ⟨0,rfl⟩
    simp [hi]
  · have h : bit i + bit i ≠ 2 := by have := bit_min i; omega
    have hx : ∃ k, bit i + bit i = bit k := ⟨i+1,(bit_step i).symm⟩
    rw [he]
    simp only [h, hx, ite_false, ite_true]
    decide
  · have h : bit i + bit j ≠ 2 := by have := bit_min i; have := bit_min j; omega
    rw [he]
    simp only [h, distinct_not_bit hij, ite_false]
    decide

theorem quadratic : delta + delta ^ 2 = (X : PS) ^ 2 := by
  have aux : ∀ x : ZMod 4, 2 * x = 0 → x = 2 * ((x.val / 2 : ℕ) : ZMod 4) := by decide
  let w : PS := mk fun n => (((coeff n (delta - sparse)).val / 2 : ℕ) : ZMod 4)
  have hw : delta - sparse = w + w := by
    ext n
    rw [map_add, show coeff n w = _ from coeff_mk _ _, ← two_mul]
    apply aux
    rw [map_sub, mul_sub, twice, sub_self]
  have hz : (4 : PS) = 0 := by
    rw [← map_ofNat C 4, show (4 : ZMod 4) = 0 by decide, map_zero]
  have hs : delta ^ 2 = sparse ^ 2 := by
    rw [sub_eq_iff_eq_add.mp hw]
    calc
      _ = sparse ^ 2 + 4 * (w ^ 2 + w * sparse) := by ring
      _ = _ := by rw [hz, zero_mul, add_zero]
  rw [hs, delta, sub_add_cancel]

theorem delta_vanish (n : ℕ) (h : n < 2 ∨ Odd n) : coeff n delta = 0 := by
  have hn : n ≠ 2 := by rcases h with h | ⟨k,h⟩ <;> omega
  rw [delta, map_sub, coeff_X_pow, ite_eq_right hn, zero_sub, neg_eq_zero]
  have aux : ∀ i j, n ≠ bit i + bit j := by
    intro i j
    have hi := bit_min i
    have hj := bit_min j
    rcases h with h | ⟨k,h⟩
    · omega
    · unfold bit; omega
  rcases square_cases n with ⟨he,_⟩ | ⟨_,i,he⟩ | ⟨_,i,j,_,he⟩
  · exact he
  · exact (aux i i he).elim
  · exact (aux i j he).elim

theorem classification (n : ℕ) : coeff n candidate = 2 ↔
    ∃ r s : ℕ, r < s ∧ n = 2 * (2 ^ r + 2 ^ s) := by
  simp only [mul_add]
  change _ ↔ ∃ r s, r < s ∧ n = bit r + bit s
  rw [candidate, map_add, map_add, coeff_one, coeff_X, delta, map_sub, coeff_X_pow]
  rcases square_cases n with ⟨he,hn⟩ | ⟨he,i,rfl⟩ | ⟨he,i,j,hij,rfl⟩
  · rw [he]
    have h : ¬ ∃ i j, i < j ∧ n = bit i + bit j := by
      rintro ⟨i,j,_,he⟩
      exact hn ⟨i,j,he⟩
    rw [iff_false_intro h, iff_false]
    split_ifs <;> first | decide | omega
  · have h : ¬ ∃ a b, a < b ∧ bit i + bit i = bit a + bit b := by
      rintro ⟨a,b,hab,he⟩
      exact distinct_not_bit hab ⟨i+1, he.symm.trans (bit_step i).symm⟩
    have := bit_min i
    rw [he, iff_false_intro h, iff_false]
    split_ifs <;> first | decide | omega
  · have := bit_min i
    have := bit_min j
    refine iff_of_true ?_ ⟨i,j,hij,rfl⟩
    rw [he]
    split_ifs <;> first | decide | omega

theorem candidate_zero : constantCoeff candidate = 1 := by
  have h := delta_vanish 0 (Or.inl (by decide))
  rw [coeff_zero_eq_constantCoeff] at h
  simp [candidate, h]

theorem even_identity :
    X * invOfUnit candidate 1 = (X : PS) - delta := by
  have he : (X - delta) * candidate = (X : PS) := by
    unfold candidate
    linear_combination -quadratic
  calc
    _ = ((X - delta) * candidate) * invOfUnit candidate 1 := by rw [he]
    _ = _ := by rw [mul_assoc, mul_invOfUnit _ _ candidate_zero, mul_one]

theorem odd_identity :
    X ^ 2 * invOfUnit (candidate - X) 1 = delta := by
  have he : delta * (candidate - X) = (X : PS) ^ 2 := by
    unfold candidate
    linear_combination quadratic
  calc
    _ = (delta * (candidate - X)) * invOfUnit (candidate - X) 1 := by rw [he]
    _ = _ := by rw [mul_assoc, mul_invOfUnit _ _ (by simp [candidate_zero]), mul_one]

theorem candidate_eq (n : ℕ) (hn : 0 < n) :
    coeff n (invOfUnit (candidate - C ((n : ZMod 4)^2) * X) 1) = 0 := by
  rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
  · have hz : (n : ZMod 4)^2 = 0 := by
      rw [hk, Nat.cast_add]
      exact (show ∀ t : ZMod 4, (t+t)^2 = 0 by decide) _
    rw [hz, map_zero, zero_mul, sub_zero]
    have hc := congrArg (coeff (n+1)) even_identity
    have ho : Odd (n+1) := ⟨k, by omega⟩
    simpa [coeff_X, delta_vanish _ (Or.inr ho), Nat.ne_of_gt hn] using hc
  · have hz : (n : ZMod 4)^2 = 1 := by
      rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      exact (show ∀ t : ZMod 4, (2*t+1)^2 = 1 by decide) _
    rw [hz, map_one, one_mul]
    have hc := congrArg (coeff (n+2)) odd_identity
    have ho : Odd (n+2) := ⟨k+1, by omega⟩
    simpa [coeff_X_pow_mul', delta_vanish _ (Or.inr ho)] using hc

end
end Hanna

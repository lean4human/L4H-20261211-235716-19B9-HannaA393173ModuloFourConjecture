-- Adapted from trureturing D5/S1/Recurrence/Invariants/HannaA393173PowerTwoParity.lean
-- Revision 7e94c1b764497fbb3e81c46e24a443c21e95362b, Apache-2.0. Retains the general fixed point argument.
import Mathlib
import D5.S1.Recurrence.Invariants.PowerSeriesNormalizedContraction
import D5.S1.Recurrence.Invariants.UnitReversionSquareParity
import D5.S1.Recurrence.Residue.QuotientThetaCompositionModFour

open PowerSeries
namespace Hanna
open D5.S1.Recurrence.Invariants.UnitReversionSquareParity (Agree)
open D5.S1.Recurrence.Residue.QuotientThetaCompositionModFour (inverse_agreement)


def IsGF (A : PowerSeries ℚ) : Prop :=
  constantCoeff A = 1 ∧ ∀ n : ℕ, 1 ≤ n → coeff n (A - C ((n : ℚ) ^ 2) * X)⁻¹ = 0


variable {R : Type*} [CommRing R]

private theorem inverse_top {d : ℕ} {f g : PowerSeries R} (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) (h : ∀ n < d, coeff n f = coeff n g) :
    coeff d (invOfUnit f 1) - coeff d (invOfUnit g 1) = -(coeff d f - coeff d g) := by
  have hd : (X : PowerSeries R) ^ d ∣ f - g :=
    (D5.S1.Recurrence.Invariants.UnitReversionSquareParity.agree_iff d f g).mp h
  obtain ⟨w, hw⟩ := hd
  let : Invertible f := ⟨invOfUnit f 1, invOfUnit_mul f 1 hf, mul_invOfUnit f 1 hf⟩
  let : Invertible g := ⟨invOfUnit g 1, invOfUnit_mul g 1 hg, mul_invOfUnit g 1 hg⟩
  have he : invOfUnit f 1 - invOfUnit g 1 = -(f - g) * (invOfUnit f 1 * invOfUnit g 1) := by
    calc
      _ = invOfUnit f 1 * (g - f) * invOfUnit g 1 := invOf_sub_invOf f g
      _ = _ := by ring
  rw [hw] at he
  have he' : invOfUnit f 1 - invOfUnit g 1 =
      X ^ d * (-(w * (invOfUnit f 1 * invOfUnit g 1))) := by rw [he]; ring
  have hc := congrArg (coeff d) he'
  have hc' := congrArg (coeff d) hw
  simp only [map_sub, coeff_X_pow_mul', le_refl, ↓reduceIte, Nat.sub_self,
    coeff_zero_eq_constantCoeff, map_neg, map_mul, constantCoeff_invOfUnit,
    Units.val_one, inv_one, mul_one] at hc hc'
  rw [hc']
  exact hc



private noncomputable def step (f : PowerSeries R) : PowerSeries R :=
  mk fun n => if n = 0 then 1 else coeff n f + coeff n (invOfUnit (f - C ((n : R)^2) * X) 1)

private theorem denominator_zero (f : PowerSeries R) (hf : constantCoeff f = 1) (n : ℕ) :
    constantCoeff (f - C ((n : R)^2) * X) = 1 := by simp [hf]

private theorem step_zero (f : PowerSeries R) : constantCoeff (step f) = 1 :=
  MonoidHom.mem_mker.mp rfl

private theorem step_contract (d : ℕ) (f g : PowerSeries R) (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) (h : Agree d f g) : Agree (d+1) (step f) (step g) := by
  intro n hn
  simp only [step, coeff_mk]
  split_ifs with hn0
  · rfl
  have hd : Agree d (f - C ((n : R)^2) * X) (g - C ((n : R)^2) * X) := by
    intro k hk
    simp only [map_sub, h k hk]
  by_cases hnd : n < d
  · rw [h n hnd, inverse_agreement (denominator_zero f hf n) (denominator_zero g hg n) hd n hnd]
  · have hnd : n = d := Nat.eq_of_lt_succ_of_not_lt hn hnd
    subst n
    have ht := inverse_top (denominator_zero f hf d) (denominator_zero g hg d) hd
    simp only [map_sub] at ht
    linear_combination ht

private theorem fixed_iff (f : PowerSeries R) (hf : constantCoeff f = 1) :
    f = step f ↔ ∀ n : ℕ, 0 < n → coeff n (invOfUnit (f - C ((n : R)^2) * X) 1) = 0 := by
  constructor
  · intro he n hn
    have hc := congrArg (coeff n) he
    simp only [step, coeff_mk, ite_eq_right (by omega : n ≠ 0)] at hc
    linear_combination -hc
  · intro h
    ext n
    by_cases hn : n = 0
    · subst n
      simpa [step, coeff_zero_eq_constantCoeff] using hf
    · simp only [step, coeff_mk, ite_eq_right hn, h n (by omega), add_zero]

private theorem fixed_map {T : Type*} [CommRing T] (hom : R →+* T) (f : PowerSeries R)
    (hf : constantCoeff f = 1) (he : f = step f) : f.map hom = step (f.map hom) := by
  have hz : constantCoeff (f.map hom) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, hf, map_one]
  apply (fixed_iff _ hz).mpr
  intro n hn
  have h := congrArg hom ((fixed_iff f hf).mp he n hn)
  rw [map_zero, ← coeff_map, D5.S1.Recurrence.Residue.QuotientThetaCompositionModFour.map_inverse hom _ (denominator_zero f hf n)] at h
  simpa only [map_sub, map_mul, map_X, map_C, map_pow, map_natCast] using h

private theorem isGF_iff_fixed (A : PowerSeries ℚ) :
    IsGF A ↔ constantCoeff A = 1 ∧ A = step A := by
  constructor
  · rintro ⟨hz, he⟩
    refine ⟨hz, (fixed_iff A hz).mpr ?_⟩
    intro n hn
    rw [invOfUnit_eq' _ 1 (denominator_zero A hz n)]
    exact he n (by omega)
  · rintro ⟨hz, he⟩
    refine ⟨hz, fun n hn => ?_⟩
    have h := (fixed_iff A hz).mp he n (by omega)
    rw [invOfUnit_eq' _ 1 (denominator_zero A hz n)] at h
    exact h


private theorem normalized_solution : ∃ f : PowerSeries R, constantCoeff f = 1 ∧ f = step f ∧
    ∀ g, constantCoeff g = 1 → g = step g → g = f :=
  D5.S1.Recurrence.Invariants.PowerSeriesNormalizedContraction.exists_unique_fixed
    step (fun f _ => step_zero f) (fun _ hf hg h => step_contract _ _ _ hf hg h)

private theorem fixed_unique (f g : PowerSeries R) (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) (hff : f = step f) (hgg : g = step g) : f = g := by
  obtain ⟨u, _, _, hu⟩ := normalized_solution (R := R)
  exact (hu f hf hff).trans (hu g hg hgg).symm


theorem lift_solution :
    (∃ A, IsGF A) ∧ ∀ A, IsGF A → ∃ f : PowerSeries ℤ, A = f.map (Int.castRingHom ℚ) ∧
      ∀ g : PowerSeries (ZMod 4), constantCoeff g = 1 →
        (∀ n : ℕ, 0 < n → coeff n (invOfUnit (g - C ((n : ZMod 4)^2) * X) 1) = 0) →
        f.map (Int.castRingHom (ZMod 4)) = g := by
  obtain ⟨f, hf, he, _⟩ := normalized_solution (R := ℤ)
  have hq : IsGF (f.map (Int.castRingHom ℚ)) :=
    (isGF_iff_fixed _).mpr ⟨by
      rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, hf]; rfl,
      fixed_map _ f hf he⟩
  refine ⟨⟨_, hq⟩, ?_⟩
  intro A hA
  obtain ⟨hA0, hAf⟩ := (isGF_iff_fixed A).mp hA
  have hEq : A = f.map (Int.castRingHom ℚ) :=
    fixed_unique _ _ hA0 ((isGF_iff_fixed _).mp hq).1 hAf
      ((isGF_iff_fixed _).mp hq).2
  refine ⟨f, hEq, ?_⟩
  intro g hg eq
  apply fixed_unique _ _ _ hg (fixed_map _ f hf he) ((fixed_iff _ hg).mpr eq)
  rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, hf, map_one]

end Hanna

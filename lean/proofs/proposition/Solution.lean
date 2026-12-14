-- trureturing-ref: 7e94c1b764497fbb3e81c46e24a443c21e95362b
import Target
import HannaFixed
import HannaSeries

open PowerSeries Hanna

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨hex, liftA⟩ := lift_solution
  refine ⟨hex, ?_⟩
  intro A hA n
  obtain ⟨f, hf, hu⟩ := liftA A hA
  refine ⟨coeff n f, ?_, ?_⟩
  · rw [hf, coeff_map]
    rfl
  · have hc := congrArg (coeff n) (hu candidate candidate_zero candidate_eq)
    rw [coeff_map, Int.coe_castRingHom] at hc
    change ((coeff n f : ℤ) : ZMod 4) = coeff n candidate at hc
    exact (ZMod.intCast_eq_intCast_iff (coeff n f) 2 4).symm.trans (by
      rw [hc, Int.cast_ofNat]
      exact classification n)

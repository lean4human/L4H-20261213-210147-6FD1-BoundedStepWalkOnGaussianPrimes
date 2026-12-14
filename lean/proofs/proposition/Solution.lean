import Target
import OAI.NumberTheory.GaussianMoat.Main

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rintro ⟨x, C, hinj, h⟩
  apply OAI.GaussianMoat.fullMain.1 ((C : ℝ) + 1) x
    (fun n => (h n).1.irreducible) hinj
  intro n
  have hnorm : ‖((x (n + 1) : GaussianInt) : ℂ) - (x n : ℂ)‖ ^ 2 < (C : ℝ) := by
    rw [Complex.sq_norm, ← GaussianInt.toComplex_sub, ← GaussianInt.intCast_real_norm]
    exact_mod_cast (h n).2
  rw [dist_eq_norm]
  have hz : 0 ≤ ‖((x (n + 1) : GaussianInt) : ℂ) - (x n : ℂ)‖ := norm_nonneg _
  have hc : 0 ≤ (C : ℝ) := (sq_nonneg _).trans hnorm.le
  nlinarith [sq_nonneg (‖((x (n + 1) : GaussianInt) : ℂ) - (x n : ℂ)‖ - 1)]

module

public import Kirchhoff.Domains.Compact.Correlation
public import Kirchhoff.Domains.Test.Calculus
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Poincaré inequality on a bounded open set

A translate by more than the diameter moves a test function off its support.
The autocorrelation then vanishes. The resulting bound extends by density to
the entire Dirichlet form domain, with no assumption on the boundary.
-/

noncomputable section

namespace Kirchhoff.Domains

open MeasureTheory Set
variable {d : ℕ} {Ω : Set (Space d)}

namespace Rellich

theorem test_sq (u : Test Ω) : (∫ x, u.f x ^ 2) = ‖u.val‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, u.inner_test]
  simp only [sq]

theorem test_corr (u : Test Ω) (h : Space d) :
    ‖corr u.f h - ‖u.val‖ ^ 2‖ ≤ d * (‖h‖ * (‖u.grad‖ * ‖u.val‖)) := by
  rw [← test_sq]
  apply corr_bound u.smooth u.compact (norm_nonneg _) (norm_nonneg _) (test_sq u).le
  intro i
  change (∫ x, (u.der i).f x ^ 2) ≤ _
  rw [test_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le u.grad i) 2

theorem outside (u : Test Ω) (x : Space d) (hx : x ∉ Ω) : u.f x = 0 :=
  image_eq_zero_of_notMem_tsupport (mt (@u.inside x) hx)

private theorem off_support (u : Test Ω) {R : ℝ} (hR : ∀ x ∈ Ω, ‖x‖ ≤ R)
    (h : Space d) (hh : 2 * R < ‖h‖) : corr u.f h = 0 := by
  have H (x : Space d) : u.f (x + h) * u.f x = 0 := by
    by_cases hx : x ∈ Ω
    · have hn : x + h ∉ Ω := by
        intro hhx
        have h' := norm_sub_le (x + h) x
        rw [add_sub_cancel_left] at h'
        linarith [hR _ hhx, hR _ hx]
      rw [outside u _ hn, zero_mul]
    · rw [outside u _ hx, mul_zero]
  simp only [corr, H, integral_zero]

theorem test_poincare (hd : 0 < d) (hb : Bornology.IsBounded Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Test Ω, ‖u.val‖ ≤ C * ‖u.grad‖ := by
  obtain ⟨R, hR, hR'⟩ := hb.exists_pos_norm_le
  let h : Space d := EuclideanSpace.single ⟨0, hd⟩ (3 * R)
  have hh : 2 * R < ‖h‖ := by
    have hnorm : ‖h‖ = ‖3 * R‖ := PiLp.norm_single 2 (fun _ : Fin d => ℝ) ⟨0,hd⟩ (3 * R)
    rw [hnorm, Real.norm_of_nonneg (by positivity)]
    linarith
  have hh' : 0 < ‖h‖ := lt_trans (by positivity) hh
  refine ⟨d * ‖h‖, by positivity, fun u => ?_⟩
  have H := test_corr u h
  rw [off_support u hR' h hh, zero_sub, norm_neg, Real.norm_of_nonneg (sq_nonneg _),
    sq, ← mul_assoc, ← mul_assoc] at H
  rcases eq_or_lt_of_le (norm_nonneg u.val) with he | he
  · rw [← he]
    positivity
  exact le_of_mul_le_mul_right H he

end Rellich

namespace V

/-- Poincaré inequality for the closure of the test graph on a bounded set. -/
theorem poincare (hd : 0 < d) (_hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : V Ω, ‖val v‖ ≤ C * ‖grad v‖ := by
  obtain ⟨C, hC, hc⟩ := Rellich.test_poincare hd hb
  refine ⟨C, hC, fun v => ?_⟩
  exact (Test.denseRange_toV Ω).induction_on
    (p := fun w => ‖proj Ω w‖ ≤ C * ‖gradient Ω w‖) v
    (isClosed_le (proj Ω).continuous.norm (continuous_const.mul (gradient Ω).continuous.norm)) hc

/-- The form has trivial nullspace. -/
theorem val_eq_zero_of_grad_eq_zero (hd : 0 < d) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (v : V Ω) (hv : grad v = 0) : val v = 0 := by
  obtain ⟨_, _, h⟩ := poincare hd hΩ hb
  simpa [hv] using h v

end V
end Kirchhoff.Domains

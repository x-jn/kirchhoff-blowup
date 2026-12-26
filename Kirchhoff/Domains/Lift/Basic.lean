module

public import Kirchhoff.Domains.Spectrum.Form
public import Kirchhoff.RealModes.Orbit
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Synthesis from a selected family of Dirichlet modes

The displacement coordinate is the coefficient multiplied by the frequency,
whereas the velocity coordinate is already the coefficient. The two series
converge in the full zero-trace graph space and in Lebesgue space respectively.
No completeness assumption on the selected family is needed.
-/

noncomputable section

namespace Kirchhoff.Domains.DirichletBasis

open Set MeasureTheory
open scoped InnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)} (B : DirichletBasis Ω) (e : ℕ ↪ B.ι)

/-- Synthesis in real Lebesgue space. -/
def liftH (a : ℕ → ℝ) : H Ω := ∑' n, a n • B.basis (e n)

/-- Synthesis in the zero-boundary Sobolev space. -/
def liftV (a : ℕ → ℝ) : V Ω := ∑' n, a n • B.mode (e n)

/-- Both components of the state, expressed using normalized coordinates. -/
def state (x v : ℕ → ℝ) : V Ω × H Ω :=
  (B.liftV e (fun n => x n / B.ν (e n)), B.liftH e v)

variable {a x v : ℕ → ℝ}

theorem summable_liftH_norm (ha : Summable a) :
    Summable (fun n => ‖a n • B.basis (e n)‖) := by
  simpa only [norm_smul, B.basis.orthonormal.1, mul_one] using ha.norm

theorem hasSum_liftH (ha : Summable a) :
    HasSum (fun n => a n • B.basis (e n)) (B.liftH e a) :=
  (B.summable_liftH_norm e ha).of_norm.hasSum

theorem liftH_ae (f : B.ι → Space d → ℝ)
    (hf : ∀ i, (B.basis i : Space d → ℝ) =ᵐ[μ Ω] f i) (ha : Summable a) :
    (B.liftH e a : Space d → ℝ) =ᵐ[μ Ω] fun z => ∑' n, a n * f (e n) z := by
  have h := Lp.coeFn_tsum (f := fun n => a n • B.basis (e n))
    (tsum_eNorm_ne_top_iff_summable_norm.mpr (B.summable_liftH_norm e ha))
  refine h.trans ?_
  have hterm (n : ℕ) : (a n • B.basis (e n) : H Ω) =ᵐ[μ Ω] fun z => a n * f (e n) z := by
    filter_upwards [Lp.coeFn_smul (a n) (B.basis (e n)), hf (e n)] with z hz hfz
    rw [hz, Pi.smul_apply, hfz, smul_eq_mul]
  filter_upwards [ae_all_iff.mpr hterm] with z hz using tsum_congr hz

theorem coeff_liftH (ha : Summable a) (n : ℕ) :
    ⟪B.basis (e n), B.liftH e a⟫_ℝ = a n := by
  change innerSL ℝ (B.basis (e n)) (B.liftH e a) = _
  rw [liftH, ContinuousLinearMap.map_tsum _ (B.hasSum_liftH e ha).summable,
    tsum_eq_single n]
  · change ⟪B.basis (e n), a n • B.basis (e n)⟫_ℝ = _
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, B.basis.orthonormal.1,
      one_pow, mul_one]
  · intro k hk
    change ⟪B.basis (e n), a k • B.basis (e k)⟫_ℝ = _
    rw [real_inner_smul_right, B.basis.orthonormal.2 (e.injective.ne hk.symm), mul_zero]

theorem coeff_liftH_off (ha : Summable a) {i : B.ι} (hi : i ∉ range e) :
    ⟪B.basis i, B.liftH e a⟫_ℝ = 0 := by
  change innerSL ℝ (B.basis i) (B.liftH e a) = _
  rw [liftH, ContinuousLinearMap.map_tsum _ (B.hasSum_liftH e ha).summable]
  refine (tsum_congr ?_).trans (show (∑' _ : ℕ, (0 : ℝ)) = 0 by simp)
  intro k
  change ⟪B.basis i, a k • B.basis (e k)⟫_ℝ = _
  rw [real_inner_smul_right, B.basis.orthonormal.2 (show i ≠ e k from
    fun hk => hi ⟨k, hk.symm⟩), mul_zero]

theorem norm_sq_liftH (ha : Summable a) :
    ‖B.liftH e a‖ ^ 2 = ∑' n, a n ^ 2 := by
  rw [← (Coordinates.parseval B.basis _).tsum_eq, ← e.injective.tsum_eq]
  · exact tsum_congr fun n => congrArg (· ^ 2) (B.coeff_liftH e ha n)
  · refine Function.support_subset_iff'.mpr fun i hi => ?_
    rw [B.coeff_liftH_off e ha hi, zero_pow (by decide : 2 ≠ 0)]

theorem summable_liftV (ha : Summable a) (hν : Summable (fun n => B.ν (e n) * a n)) :
    Summable (fun n => a n • B.mode (e n)) := by
  refine (ha.abs.add hν.abs).of_norm_bounded fun n => ?_
  have hp := B.pos (e n)
  have hs : ‖B.mode (e n)‖ ≤ 1 + B.ν (e n) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [B.norm_sq_mode]
    nlinarith
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans_eq (by ring)

theorem val_liftV (ha : Summable a) (hν : Summable (fun n => B.ν (e n) * a n)) :
    V.val (B.liftV e a) = B.liftH e a := by
  rw [V.val, liftV, ContinuousLinearMap.map_tsum _ (B.summable_liftV e ha hν)]
  refine tsum_congr fun n => ?_
  rw [map_smul, ← V.val, B.rep]

variable (ho : ∃ c > 0, ∃ C > 0, ∀ n, c * freq n ≤ (B.ν ∘ e) n ∧
  (B.ν ∘ e) n ≤ C * freq n)

include ho in
theorem summable_div (hx : Summable x) :
    Summable (fun n => x n / B.ν (e n)) := by
  obtain ⟨c, hc, _, _, h⟩ := ho
  refine (hx.abs.div_const c).of_norm_bounded fun n => ?_
  have hn : c ≤ B.ν (e n) :=
    (le_mul_of_one_le_right hc.le (show 1 ≤ freq n from
      le_add_of_nonneg_left (Nat.cast_nonneg n))).trans (h n).1
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (B.pos _)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hc hn

include ho in
theorem val_state (hx : Summable x) (v : ℕ → ℝ) :
    V.val (B.state e x v).1 = B.liftH e (fun n => x n / B.ν (e n)) := by
  refine B.val_liftV e (B.summable_div e ho hx) ?_
  exact hx.congr fun n => (mul_div_cancel₀ _ (B.pos (e n)).ne').symm

include ho in
theorem grad_state (hΩ : IsOpen Ω) (hx : Summable x) (v : ℕ → ℝ) :
    ‖V.grad (B.state e x v).1‖ ^ 2 = ∑' n, x n ^ 2 := by
  have hs := B.summable_div e ho hx
  rw [← (B.gradient_parseval hΩ _).tsum_eq, B.val_state e ho hx v, ← e.injective.tsum_eq]
  · refine tsum_congr fun n => ?_
    rw [B.coeff_liftH e hs n, mul_div_cancel₀ _ (B.pos _).ne']
  · refine Function.support_subset_iff'.mpr fun i hi => ?_
    rw [B.coeff_liftH_off e hs hi, mul_zero, zero_pow (by decide : 2 ≠ 0)]

/-- In the physical space the doubled energy is exactly the normalized modal energy. -/
theorem energy_state (hΩ : IsOpen Ω)
    (hb : ∃ c > 0, ∃ C > 0, ∀ n, c * freq n ≤ (B.ν ∘ e) n ∧ (B.ν ∘ e) n ≤ C * freq n)
    (hx : Summable x) (hv : Summable v) :
    let z := B.state e x v
    ‖z.2‖ ^ 2 + ‖V.grad z.1‖ ^ 2 + (‖V.grad z.1‖ ^ 2)^2/2 =
      (∑' n, v n ^ 2) + (∑' n, x n ^ 2) + (∑' n, x n ^ 2) ^ 2 / 2 := by
  dsimp only
  rw [B.grad_state e hb hΩ hx v]
  exact congrArg (fun s => s + (∑' n, x n ^ 2) + (∑' n, x n ^ 2) ^ 2 / 2) (B.norm_sq_liftH e hv)

end Kirchhoff.Domains.DirichletBasis

module

public import Kirchhoff.Domains.Lift.Basic
public import Kirchhoff.Domains.Spectrum.Graph
public import Kirchhoff.RealModes.Moment
public import Kirchhoff.RealModes.TimeJet

@[expose] public section

/-!
# Real powers and the higher energies of a selected orbit

Expanding in the full Dirichlet basis gives zero in each unused direction.
The selected displacement coefficient is divided by its own frequency.
Its extra half power of the operator cancels this divisor exactly.
-/

noncomputable section

namespace Kirchhoff.Domains.DirichletBasis

open Set RealModes Filter
open scoped InnerProductSpace Topology

variable {d : ℕ} {Ω : Set (Space d)} (B : DirichletBasis Ω) (e : ℕ ↪ B.ι)
  {a : ℕ → ℝ} {x v : ℝ → ℕ → ℝ} {t T : ℝ}

theorem power_liftH {s : ℝ} (ha : Summable a)
    (hb : Summable (fun n => B.ν (e n) ^ (2 * s) * a n)) :
    B.InDomain s (B.liftH e a) ∧
    B.applyPower s (B.liftH e a) = B.liftH e (fun n => B.ν (e n) ^ (2 * s) * a n) := by
  apply B.isPowerImage_iff.mp
  intro i
  by_cases hi : i ∈ range e
  · obtain ⟨n, rfl⟩ := hi
    rw [B.coeff_liftH e ha, B.coeff_liftH e hb]
  · rw [B.coeff_liftH_off e hb hi, B.coeff_liftH_off e ha hi, mul_zero]

variable (o : Orbit (B.ν ∘ e))

include o in
/-- This also controls negative powers, since the selected frequencies stay
away from zero. -/
theorem summable_power (hx : RapidOn T x) (ht : t ∈ Ico 0 T) (r : ℝ) :
    Summable (fun n => B.ν (e n) ^ r * x t n) := by
  obtain ⟨c, hc, C, hC, h⟩ := o.bounds
  rcases le_total 0 r with hr | hr
  · exact summable_rpow_weight hx ht hr hC.le (fun n => (B.pos (e n)).le)
      (fun n => (h n).2)
  · refine ((hx.summable ht).norm.mul_left (c ^ r)).of_norm_bounded fun n => ?_
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (B.pos _) _)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hcn : c ≤ B.ν (e n) :=
      (le_mul_of_one_le_right hc.le (show 1 ≤ freq n by simp [freq])).trans (h n).1
    exact Real.rpow_le_rpow_of_nonpos hc hcn hr

include o in
theorem liftH_inDomain (hx : RapidOn T x) (ht : t ∈ Ico 0 T) (s : ℝ) :
    B.InDomain s (B.liftH e (x t)) :=
  (B.power_liftH e (s := s) (hx.summable ht) (B.summable_power e o hx ht _)).1

include o in
theorem liftH_norm_sq_power (hx : RapidOn T x) (ht : t ∈ Ico 0 T) (s : ℝ) :
    ‖B.applyPower s (B.liftH e (x t))‖ ^ 2 =
      ∑' n, (B.ν (e n) ^ (2 * s) * x t n) ^ 2 := by
  have hs := B.summable_power e o hx ht (2 * s)
  rw [(B.power_liftH e (s := s) (hx.summable ht) hs).2, B.norm_sq_liftH e hs]

include o in
theorem state_inDomain (hx : RapidOn T x) (hv : RapidOn T v) (ht : t ∈ Ico 0 T) (s : ℝ) :
    B.InDomain s (V.val (B.state e (x t) (v t)).1) ∧
      B.InDomain s (B.state e (x t) (v t)).2 := by
  rw [B.val_state e o.bounds (hx.summable ht)]
  exact ⟨B.liftH_inDomain e o (o.rapid_div_freq hx) ht s, B.liftH_inDomain e o hv ht s⟩

include o in
theorem state_dInfinity (hΩ : IsOpen Ω) (hx : RapidOn T x) (hv : RapidOn T v)
    (ht : t ∈ Ico 0 T) :
    DInfinity (V.val (B.state e (x t) (v t)).1) ∧ DInfinity (B.state e (x t) (v t)).2 :=
  ⟨(B.dInfinity_iff hΩ).mpr fun k => (B.state_inDomain e o hx hv ht k).1,
   (B.dInfinity_iff hΩ).mpr fun k => (B.state_inDomain e o hx hv ht k).2⟩

theorem trace_dInfinity (hΩ : IsOpen Ω) :
    DInfinity (V.val (B.state e o.p o.q).1) ∧ DInfinity (B.state e o.p o.q).2 :=
  B.state_dInfinity e o (T := 1) (t := 0) (x := fun _ => o.p) (v := fun _ => o.q)
    hΩ o.rapidP o.rapidQ ⟨le_rfl, zero_lt_one⟩

theorem orbit_dInfinity (hΩ : IsOpen Ω) {t : ℝ} (ht : t ∈ Ico 0 o.T) :
    DInfinity (V.val (B.state e (o.x t) (o.v t)).1) ∧ DInfinity (B.state e (o.x t) (o.v t)).2 :=
  B.state_dInfinity e o hΩ o.motion.rapidX o.motion.rapidV ht

include o in
theorem hasSum_liftH_power (hx : RapidOn T x) (ht : t ∈ Ico 0 T) (s : ℝ) :
    HasSum (fun n => (B.ν (e n) ^ (2 * s) * x t n) ^ 2)
      (‖B.applyPower s (B.liftH e (x t))‖ ^ 2) := by
  let y := B.applyPower s (B.liftH e (x t))
  have hQ := B.power_coeff (B.liftH_inDomain e o hx ht s)
  have hoff (i : B.ι) (hi : i ∉ range e) : ⟪B.basis i, y⟫_ℝ ^ 2 = 0 := by
    unfold y
    rw [hQ i, B.coeff_liftH_off e (hx.summable ht) hi, mul_zero, zero_pow (by decide : 2 ≠ 0)]
  refine ((e.injective.hasSum_iff (f := fun i => ⟪B.basis i, y⟫_ℝ ^ 2) hoff).mpr
    (Coordinates.parseval B.basis y)).congr_fun ?_
  intro n
  simp only [Function.comp_apply, y, hQ, B.coeff_liftH e (hx.summable ht)]

private theorem weight_sq (r a σ : ℝ) (hr : 0 < r) :
    (r ^ (2 * σ) * a) ^ 2 = r ^ (4 * σ) * a ^ 2 := by
  rw [mul_pow, sq (r ^ (2 * σ)), ← Real.rpow_add hr, show 2 * σ + 2 * σ = 4 * σ by ring]

private theorem shift_weight (r a σ : ℝ) (hr : 0 < r) :
    r ^ (2 * (1 / 2 + σ)) * (a / r) = r ^ (2 * σ) * a := by
  rw [show 2 * (1 / 2 + σ) = 2 * σ + 1 by ring, Real.rpow_add hr, Real.rpow_one,
    mul_assoc, mul_div_cancel₀ _ hr.ne']

include o in
/-- Every real order uses the same state. Division by the frequency in the
displacement series exactly cancels the extra half power. -/
theorem state_moment (hx : RapidOn T x) (hv : RapidOn T v) (ht : t ∈ Ico 0 T) (σ : ℝ) :
    ‖B.applyPower (1 / 2 + σ) (V.val (B.state e (x t) (v t)).1)‖ ^ 2 +
      ‖B.applyPower σ (B.state e (x t) (v t)).2‖ ^ 2 =
      Moment (B.ν ∘ e) σ (x t) (v t) := by
  rw [B.val_state e o.bounds (hx.summable ht)]
  have hu := B.hasSum_liftH_power e o (o.rapid_div_freq hx) ht (1 / 2 + σ)
  have hw := B.hasSum_liftH_power e o hv ht σ
  symm
  refine HasSum.tsum_eq ((hu.add hw).congr_fun ?_)
  intro n
  simp only [Function.comp_apply, shift_weight _ _ σ (B.pos _), weight_sq _ _ σ (B.pos _)]
  exact mul_add _ _ _

/-- Both sides of the rate hold in the actual domain's spectral norms. -/
theorem state_rate (σ : ℝ) (hσ : 0 < σ) :
    RateBounds o.T σ (fun t =>
      ‖B.applyPower (1 / 2 + σ) (V.val (B.state e (o.x t) (o.v t)).1)‖ ^ 2 +
        ‖B.applyPower σ (B.state e (o.x t) (o.v t)).2‖ ^ 2) := by
  obtain ⟨l, hl, u, hu, h⟩ := o.rate σ hσ
  refine ⟨l, hl, u, hu, ?_⟩
  filter_upwards [h, Ico_mem_nhdsLT o.pos] with t h ht
  rwa [B.state_moment e o o.motion.rapidX o.motion.rapidV ht σ]

/-- Blow-up is along the full left filter. -/
theorem state_blowup (σ : ℝ) (hσ : 0 < σ) :
    Tendsto (fun t =>
      ‖B.applyPower (1 / 2 + σ) (V.val (B.state e (o.x t) (o.v t)).1)‖ ^ 2 +
        ‖B.applyPower σ (B.state e (o.x t) (o.v t)).2‖ ^ 2) (𝓝[<] o.T) atTop := by
  refine (o.blowup σ hσ).congr' ?_
  filter_upwards [Ico_mem_nhdsLT o.pos] with t ht
  exact (B.state_moment e o o.motion.rapidX o.motion.rapidV ht σ).symm

end Kirchhoff.Domains.DirichletBasis

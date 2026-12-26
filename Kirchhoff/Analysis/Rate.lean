module

public import Kirchhoff.Analysis.TerminalBlowup
public import Kirchhoff.RealModes.Orbit
public import Kirchhoff.Cascade.Frequencies
public import Kirchhoff.Cascade.Gaussian
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two-sided spectral rate

The remaining time during a generation is controlled by the whole next generation
and the tail beginning with the current one. All estimates apply at the joining
times too. The amplitude bound is on a finite packet, so individual oscillators
may pass through zero without changing the rate.
-/

noncomputable section

namespace Kirchhoff.Rate

open Filter Set Real
open scoped Topology
open Kirchhoff.Cascade (H)
open Kirchhoff.Cascade.Gaussian

variable {a R c C T b p f g m M : ℝ} {J : ℕ}

/-- Clock used in the rate estimate, before taking the power `4 * σ`. -/
def clock (T t : ℝ) : ℝ := (log (1 / (T - t))) ^ 2 / (T - t)

/-- The multiplicative constant in the duration estimate disappears from the
leading logarithmic term. -/
theorem log_scale (hJ : 1 ≤ J) (ha : 1 < a) (hR : 0 < R) (hc : 0 < c) :
    Tendsto (fun j : ℕ => log (1 / (c * H J j / (R * a^j))) / (J + (j : ℝ)))
      atTop (𝓝 (log a)) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hJ0 : 0 < (J : ℝ) := Nat.cast_pos.mpr hJ
  have h : Tendsto (fun j : ℕ => (J : ℝ) + j) atTop atTop :=
    tendsto_atTop_add_const_left atTop _ tendsto_natCast_atTop_atTop
  have h₁ := h.const_div_atTop (log R - log c - J * log a)
  have h₂ := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h).const_mul 2
  have h₃ := (h₁.sub h₂).const_add (log a)
  rw [mul_zero, sub_zero, add_zero] at h₃
  refine h₃.congr' (Eventually.of_forall fun j => ?_)
  simp only [Function.comp_apply, id_eq, H, one_div, Real.log_inv,
    Real.log_div (by positivity : c * ((J : ℝ) + j)^2 ≠ 0) (by positivity : R * a^j ≠ 0),
    Real.log_mul hc.ne' (by positivity : ((J : ℝ) + j)^2 ≠ 0),
    Real.log_mul hR.ne' (by positivity : a^j ≠ 0), Real.log_pow, Nat.cast_ofNat]
  have h' : (J : ℝ) + j ≠ 0 := by positivity
  field_simp
  ring

/-- Squeezing between two multiplicative constants gives a true limit, uniformly
over all positions in the current generation. -/
theorem log_time {ι : Type*} {l : Filter ι} {j : ι → ℕ} {τ : ι → ℝ}
    (hJ : 1 ≤ J) (ha : 1 < a) (hR : 0 < R) (hc : 0 < c) (hC : 0 < C)
    (hj : Tendsto j l atTop)
    (hd : ∀ᶠ t in l, c * H J (j t) / (R * a ^ j t) ≤ τ t ∧
      τ t ≤ C * H J (j t) / (R * a ^ j t)) :
    Tendsto (fun t => log (1 / τ t) / ((J : ℝ) + j t)) l (𝓝 (log a)) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hJ0 : 0 < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hpos (i : ℕ) : 0 < c * H J i / (R * a ^ i) := by unfold H; positivity
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((log_scale hJ ha hR hC).comp hj) ((log_scale hJ ha hR hc).comp hj)
  · filter_upwards [hd] with t ht
    have hτ := (hpos _).trans_le ht.1
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (one_div_pos.mpr (hτ.trans_le ht.2))
        (one_div_le_one_div_of_le hτ ht.2)) (by positivity)
  · filter_upwards [hd] with t ht
    have hτ := (hpos _).trans_le ht.1
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (one_div_pos.mpr hτ)
        (one_div_le_one_div_of_le (hpos _) ht.1)) (by positivity)

/-- Comparison of the logarithmic scale with the entire moving frequency range.
The constants are explicit in the two duration constants. -/
theorem clock_between {ι : Type*} {l : Filter ι} {j : ι → ℕ} {τ : ι → ℝ}
    (hJ : 1 ≤ J) (ha : 1 < a) (hR : 0 < R) (hc : 0 < c) (hC : 0 < C)
    (hj : Tendsto j l atTop)
    (hd : ∀ᶠ t in l, c * H J (j t) / (R * a ^ j t) ≤ τ t ∧
      τ t ≤ C * H J (j t) / (R * a ^ j t)) :
    ∀ᶠ t in l, ((log a / 2)^2 / C) * (R * a ^ j t) ≤ (log (1 / τ t))^2 / τ t ∧
      (log (1 / τ t))^2 / τ t ≤ ((2 * log a)^2 / c) * (R * a ^ j t) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hJ0 : 0 < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hlog := log_time hJ ha hR hc hC hj hd
  have ha' := Real.log_pos ha
  filter_upwards [hd, hlog.eventually_const_lt (half_lt_self ha'),
    hlog.eventually_lt_const (show log a < 2 * log a by linarith)] with t ht hl hu
  have hpos : 0 < (J : ℝ) + j t := by positivity
  have hτ := lt_of_lt_of_le (by unfold H; positivity :
    0 < c * H J (j t) / (R * a ^ j t)) ht.1
  have hl' := (lt_div_iff₀ hpos).mp hl
  have hu' := (div_lt_iff₀ hpos).mp hu
  have hL : 0 < log (1 / τ t) := lt_trans (by positivity) hl'
  have hH : 0 < H J (j t) := by unfold H; positivity
  constructor
  · calc
      _ = ((log a / 2) * ((J : ℝ) + j t))^2 /
          (C * H J (j t) / (R * a ^ j t)) := by
            unfold H
            field_simp
      _ ≤ _ := div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hl'.le 2)
          hτ ht.2
  · calc
      _ ≤ ((2 * log a) * ((J : ℝ) + j t))^2 /
          (c * H J (j t) / (R * a ^ j t)) :=
        div_le_div₀ (by positivity) (pow_le_pow_left₀ hL.le hu'.le 2)
          (by positivity) ht.1
      _ = _ := by
        unfold H
        field_simp

variable {d : ℕ → ℝ}

/-- The lower estimate uses the next whole generation, even at a right
endpoint. The upper estimate uses the schedule's uniform tail bound. -/
theorem generation_bounds (hJ : 1 ≤ J) (ha : 1 < a) (hR : 0 < R)
    (hc : 0 < c) (hC : 0 < C)
    (hd : ∀ j, c * H J j / (R * a^j) ≤ d j ∧ d j ≤ C * H J j / (R * a^j)) :
    (∀ j, 0 < d j) ∧ Summable d ∧
    ∃ D > 0, ∀ j t, t ∈ Icc (Duration.start d j) (Duration.start d (j + 1)) →
      (c / a) * H J j / (R * a^j) ≤ (∑' k, d k) - t ∧
        (∑' k, d k) - t ≤ D * H J j / (R * a^j) := by
  obtain ⟨K, hK, htail⟩ := duration_bound ha
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hp (j : ℕ) : 0 < d j := by
    have := zero_lt_one.trans_le (H_one_le hJ j)
    exact lt_of_lt_of_le (by positivity) (hd j).1
  have hu (j k : ℕ) : d (j+k) ≤ (C / R) * (H J (j+k) / a^(j+k)) :=
    (hd _).2.trans_eq (by ring)
  have hs (j : ℕ) : Summable (fun k : ℕ => d (j+k)) :=
    Summable.of_nonneg_of_le (fun k => (hp _).le) (hu j)
      ((htail J hJ j).1.mul_left (C / R))
  have hd' : Summable d := by simpa using hs 0
  refine ⟨hp, hd', C * K, by positivity, ?_⟩
  intro j t ht
  obtain ⟨hl, hr⟩ := Duration.time_remaining hp hd' ht
  constructor
  · refine le_trans ?_ ((hd _).1.trans hl)
    calc
      _ = c * H J j / (R * a ^ (j+1)) := by rw [pow_succ]; ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (H_mono J (Nat.le_succ j)) hc.le) (by positivity)
  · refine hr.trans (((hs j).tsum_le_tsum (hu j)
      ((htail J hJ j).1.mul_left (C / R))).trans ?_)
    rw [tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left (htail J hJ j).2 (div_nonneg hC.le hR.le)).trans_eq ?_
    ring

/-- The clock comparison remains valid when the physical time unit changes by
`√b`. The starting and ending times of all generations change together. -/
theorem rescaled_clock (hb : 0 < b) (hJ : 1 ≤ J) (ha : 1 < a) (hR : 0 < R)
    (hc : 0 < c) (hC : 0 < C)
    (hd : ∀ j, c * H J j / (R * a^j) ≤ d j ∧ d j ≤ C * H J j / (R * a^j))
    (hT : T = ∑' k, d k) :
    0 < T ∧ ∃ L > 0, ∃ U > 0, ∀ᶠ t in 𝓝[<] (√b * T),
      L * (R * a ^ Duration.generation d (t / √b)) ≤ clock (√b * T) t ∧
      clock (√b * T) t ≤ U * (R * a ^ Duration.generation d (t / √b)) := by
  subst T
  obtain ⟨hp, hs, D, hD, hd'⟩ := generation_bounds hJ ha hR hc hC hd
  have h₀ := Duration.tsum_pos hp hs
  have hr := Real.sqrt_pos_of_pos hb
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hlog := Real.log_pos ha
  have ht := Rescale.time_tendsto hb (∑' k, d k)
  have hj := (Duration.tendsto_generation hp hs).comp ht
  refine ⟨h₀, (log a / 2)^2 / (√b * D), by positivity,
    (2 * log a)^2 / (√b * (c / a)), by positivity, ?_⟩
  apply clock_between (τ := fun t => √b * (∑' k, d k) - t)
    hJ ha hR (by positivity : 0 < √b * (c / a)) (by positivity : 0 < √b * D) hj
  filter_upwards [ht.eventually (Ico_mem_nhdsLT h₀)] with t h
  obtain ⟨hl, hu⟩ := hd' _ _ (Ico_subset_Icc_self (Duration.generation_mem hs h))
  simp only [Function.comp_apply]
  rw [show √b * (∑' k, d k) - t = √b * ((∑' k, d k) - t / √b) by
      rw [mul_sub, mul_div_cancel₀ _ hr.ne']]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hr.le)
    exact le_of_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left hu hr.le).trans_eq (by ring)

/-- Summability with all integer exponents suffices for the passive majorant
at every real exponent. -/
theorem envelope {A : ℕ → ℝ}
    (hA : ∀ k : ℕ, Summable (fun n => freq n ^ k * A n ^ 2)) (p : ℝ) :
    Summable (fun n => freq n ^ p * A n ^ 2) := by
  obtain ⟨k, hk⟩ := exists_nat_ge p
  refine Summable.of_nonneg_of_le (fun n => by unfold freq; positivity) (fun n => ?_) (hA k)
  have hω : 1 ≤ freq n := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h := Real.rpow_le_rpow_of_exponent_le hω hk
  rw [Real.rpow_natCast] at h
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

/-- A frequency cap on the packet and an independent summable envelope on its
complement control the full series, including the proof of its convergence. -/
theorem moment_upper {x v P : ℕ → ℝ} {F : Finset ℕ} {U : ℝ}
    (hp : 0 ≤ p) (hU : 0 ≤ U)
    (hF : ∀ n ∈ F, freq n ≤ U) (hpacket : (∑ n ∈ F, (x n ^ 2 + v n ^ 2)) ≤ C)
    (hP : ∀ n, 0 ≤ P n) (hps : Summable (fun n => freq n ^ p * P n))
    (hpass : ∀ n ∉ F, x n ^ 2 + v n ^ 2 ≤ P n) :
    Summable (fun n => freq n ^ p * (x n ^ 2 + v n ^ 2)) ∧
      (∑' n, freq n ^ p * (x n ^ 2 + v n ^ 2)) ≤ U^p * C + ∑' n, freq n ^ p * P n := by
  let E (n : ℕ) := x n ^ 2 + v n ^ 2
  let active (n : ℕ) := if n ∈ F then E n else 0
  have ha : HasSum active (∑ n ∈ F, E n) := by
    have he : (∑ n ∈ F, E n) = ∑ n ∈ F, active n :=
      Finset.sum_congr rfl fun _ hn => (ite_eq_left hn).symm
    rw [he]
    exact hasSum_sum_of_ne_finset_zero fun _ hn => ite_eq_right hn
  have hsum := (ha.mul_left (U ^ p)).add hps.hasSum
  have hbound (n : ℕ) : freq n ^ p * E n ≤ U ^ p * active n + freq n ^ p * P n := by
    have hω : 0 ≤ freq n := by unfold freq; positivity
    by_cases hn : n ∈ F
    · rw [show active n = E n by exact ite_eq_left hn]
      exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hω (hF n hn) hp)
        (show 0 ≤ E n by unfold E; positivity)).trans
          (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hω _) (hP n)))
    · rw [show active n = 0 by exact ite_eq_right hn, mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_left (hpass n hn) (Real.rpow_nonneg hω _)
  have hs := Summable.of_nonneg_of_le (fun n => by unfold freq E; positivity) hbound hsum.summable
  refine ⟨hs, (hs.tsum_le_tsum hbound hsum.summable).trans ?_⟩
  rw [hsum.tsum_eq]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hpacket (Real.rpow_nonneg hU p)) _

/-- Lower and upper factors for the two different amplitude rescalings. -/
def lower (b : ℝ) : ℝ := min ((√b)⁻¹ ^ 2) (b⁻¹ ^ 2)
def upper (b : ℝ) : ℝ := max ((√b)⁻¹ ^ 2) (b⁻¹ ^ 2)

theorem lower_pos (hb : 0 < b) : 0 < lower b := by unfold lower; positivity
theorem upper_pos (hb : 0 < b) : 0 < upper b := by unfold upper; positivity

theorem scale_pair (x v b : ℝ) :
    lower b * (x ^ 2 + v ^ 2) ≤ (x / √b)^2 + (v / b)^2 ∧
    (x / √b)^2 + (v / b)^2 ≤ upper b * (x ^ 2 + v ^ 2) := by
  rw [div_eq_inv_mul, div_eq_inv_mul, mul_pow, mul_pow, mul_add, mul_add]
  constructor
  · exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  · exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- Weighted series of a pair of normalized modal arrays. -/
def moment (p : ℝ) (x v : ℕ → ℝ) : ℝ :=
  ∑' n, freq n ^ p * (x n ^ 2 + v n ^ 2)

variable {A : ℕ → ℝ} {x v : ℝ → ℕ → ℝ}

/-- Explicit packet estimates after the change of units. The additive passive
bound depends only on the fixed envelope and the exponent. -/
theorem packet_moment {t r : ℝ} {F : Finset ℕ}
    (hb : 0 < b) (hp : 0 ≤ p) (hr : 0 < r) (hf : 0 < f) (hg : 0 < g)
    (hfreq : ∀ n ∈ F, f * r ≤ freq n ∧ freq n ≤ g * r)
    (hmass : m ≤ ∑ n ∈ F, (x (t / √b) n ^ 2 + v (t / √b) n ^ 2) ∧
      (∑ n ∈ F, (x (t / √b) n ^ 2 + v (t / √b) n ^ 2)) ≤ M)
    (hpass : ∀ n ∉ F, |x (t / √b) n| ≤ A n ∧ |v (t / √b) n| ≤ A n)
    (hA : Summable (fun n => freq n ^ p * A n ^ 2)) :
    Summable (fun n => freq n ^ p *
      (Rescale.X b x t n ^ 2 + Rescale.V b v t n ^ 2)) ∧
    (lower b * m) * (f * r) ^ p ≤ moment p (Rescale.X b x t) (Rescale.V b v t) ∧
    moment p (Rescale.X b x t) (Rescale.V b v t) ≤
      (g * r) ^ p * (upper b * M) + (2 * upper b) * ∑' n, freq n ^ p * A n ^ 2 := by
  have h₁ := lower_pos hb
  have h₂ := upper_pos hb
  have hhi : (∑ n ∈ F, (Rescale.X b x t n ^ 2 + Rescale.V b v t n ^ 2)) ≤ upper b * M := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hmass.2 h₂.le)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun n _ => (scale_pair _ _ _).2
  have hlo : lower b * m ≤ ∑ n ∈ F, (Rescale.X b x t n ^ 2 + Rescale.V b v t n ^ 2) := by
    refine (mul_le_mul_of_nonneg_left hmass.1 h₁.le).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun n _ => (scale_pair _ _ _).1
  have hps : HasSum (fun n => freq n ^ p * (2 * upper b * A n ^ 2))
      ((2 * upper b) * ∑' n, freq n ^ p * A n ^ 2) := by
    exact (hA.hasSum.mul_left _).congr_fun (fun n => by ring)
  have hpass' (n : ℕ) (hn : n ∉ F) :
      Rescale.X b x t n ^ 2 + Rescale.V b v t n ^ 2 ≤ 2 * upper b * A n ^ 2 := by
    obtain ⟨hx, hv⟩ := hpass n hn
    have hx' := pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hv' := pow_le_pow_left₀ (abs_nonneg _) hv 2
    rw [sq_abs] at hx' hv'
    calc
      _ ≤ upper b * (x (t / √b) n ^ 2 + v (t / √b) n ^ 2) := (scale_pair _ _ _).2
      _ ≤ upper b * (A n ^ 2 + A n ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hx' hv') h₂.le
      _ = _ := by ring
  obtain ⟨hs, hu⟩ := moment_upper hp (mul_pos hg hr).le (fun n hn => (hfreq n hn).2)
    hhi (fun n => by positivity) hps.summable hpass'
  refine ⟨hs, Escape.moment_lower hp (mul_pos hf hr).le
    (fun n hn => (hfreq n hn).1) hlo hs, ?_⟩
  rw [hps.tsum_eq] at hu
  exact hu

/-- A bounded passive contribution can be absorbed into the upper coefficient
once the generation scale is bounded away from zero. -/
theorem compare_moment {L U q r S z : ℝ}
    (hL : 0 < L) (hU : 0 < U) (hR : 0 < R) (hr : R ≤ r)
    (hf : 0 < f) (hg : 0 < g) (hp : 0 ≤ p)
    (hm : 0 < m) (hM : 0 < M) (hS : 0 ≤ S)
    (hq : L * r ≤ q ∧ q ≤ U * r)
    (hz : m * (f * r)^p ≤ z ∧ z ≤ (g * r)^p * M + S) :
    (m * (f / U)^p) * q^p ≤ z ∧ z ≤ ((g/L)^p * M + S / (L * R)^p) * q^p := by
  have hr' := hR.trans_le hr
  have hq' := (mul_pos hL hr').trans_le hq.1
  have lo : f / U * q ≤ f * r :=
    (mul_le_mul_of_nonneg_left hq.2 (by positivity : 0 ≤ f / U)).trans_eq (by field_simp)
  have hi : g * r ≤ g / L * q :=
    le_trans (le_of_eq (by field_simp))
      (mul_le_mul_of_nonneg_left hq.1 (by positivity : 0 ≤ g / L))
  have small : (L * R)^p ≤ q^p := Real.rpow_le_rpow (by positivity)
    ((mul_le_mul_of_nonneg_left hr hL.le).trans hq.1) hp
  constructor
  · rw [mul_assoc, ← Real.mul_rpow (by positivity) hq'.le]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) lo hp) hm.le).trans hz.1
  · refine hz.2.trans ?_
    rw [add_mul, mul_right_comm ((g/L)^p) M, ← Real.mul_rpow (by positivity) hq'.le]
    refine add_le_add (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) hi hp) hM.le) ?_
    calc
      S = (S / (L * R)^p) * (L * R)^p := (div_mul_cancel₀ S (by positivity)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left small (by positivity)

/-- Both spectral norms are squared, so the common power in the modal sum is
`4 * σ`, including when the power is nonintegral. -/
theorem spectral_eq (h : ModalSolution b T x v) {t : ℝ} (ht : t ∈ Ico 0 T) (σ : ℝ) :
    normSq (1/2 + σ) (reconstruct x t) + normSq σ (velocity (reconstruct x) t) =
      moment (4 * σ) (x t) (v t) := by
  rw [weightedEnergy_eq (h.inDomain ht _).1 (h.inDomain ht _).2]
  exact tsum_congr fun n => by rw [h.coeff_x ht n, h.coeff_v ht n]

/-- A two-sided estimate along the whole left filter. The same solution and
terminal time are used for every positive real exponent. -/
def TwoSided (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ σ : ℝ, 0 < σ → ∃ l > 0, ∃ h > 0, ∀ᶠ t in 𝓝[<] T,
    l * clock T t ^ (4 * σ) ≤ normSq (1/2 + σ) (u t) + normSq σ (velocity u t) ∧
    normSq (1/2 + σ) (u t) + normSq σ (velocity u t) ≤ h * clock T t ^ (4 * σ)

/-- The frequency cap concerns only the active packet. Frequencies outside
it can be arbitrarily high, subject to the common envelope. -/
theorem index_rate {active : ℕ → Finset ℕ}
    (hT : T = ∑' k, d k) (hb : 0 < b) (ha : 1 < a) (hR : 0 < R) (hJ : 1 ≤ J)
    (hc : 0 < c) (hC : 0 < C) (hm : 0 < m) (hM : 0 < M) (hf : 0 < f) (hg : 0 < g)
    (hd : ∀ j, c * H J j / (R * a^j) ≤ d j ∧ d j ≤ C * H J j / (R * a^j))
    (hfreq : ∀ j n, n ∈ active j → f * (R * a^j) ≤ freq n ∧ freq n ≤ g * (R * a^j))
    (hmass : ∀ t ∈ Ico 0 T,
      m ≤ ∑ n ∈ active (Duration.generation d t), (x t n ^ 2 + v t n ^ 2) ∧
      (∑ n ∈ active (Duration.generation d t), (x t n ^ 2 + v t n ^ 2)) ≤ M)
    (hpass : ∀ t ∈ Ico 0 T, ∀ n ∉ active (Duration.generation d t),
      |x t n| ≤ A n ∧ |v t n| ≤ A n)
    (hA : ∀ k : ℕ, Summable (fun n => freq n ^ k * A n ^ 2)) :
    ∀ σ : ℝ, 0 < σ → RealModes.RateBounds (√b * T) σ
      (fun t => RealModes.Moment freq σ (Rescale.X b x t) (Rescale.V b v t)) := by
  obtain ⟨h₀, L, hL, U, hU, hclock⟩ := rescaled_clock hb hJ ha hR hc hC hd hT
  intro σ hσ
  let p : ℝ := 4 * σ
  have hp : 0 ≤ p := by unfold p; positivity
  have ha0 := zero_lt_one.trans ha
  have hm' := mul_pos (lower_pos hb) hm
  have hM' := mul_pos (upper_pos hb) hM
  let S := 2 * upper b * ∑' n, freq n ^ p * A n ^ 2
  have hS : 0 ≤ S := mul_nonneg (by have := upper_pos hb; positivity)
    (tsum_nonneg fun n => by unfold freq; positivity)
  refine ⟨lower b * m * (f / U)^p, by positivity,
    (g / L)^p * (upper b * M) + S / (L * R)^p, by positivity, ?_⟩
  filter_upwards [Ico_mem_nhdsLT (Rescale.terminal_pos hb h₀), hclock] with t ht hq
  have ht' := Rescale.time_mem hb ht
  let j := Duration.generation d (t / √b)
  have hr : R ≤ R * a^j := le_mul_of_one_le_right hR.le (one_le_pow₀ ha.le)
  have hh := packet_moment (t := t) hb hp (hR.trans_le hr) hf hg (hfreq j)
    (hmass _ ht') (hpass _ ht') (envelope hA p)
  exact compare_moment hL hU hR hr hf hg hp hm' hM' hS hq hh.2

/-- For the sine basis the counting weight is exactly the frequency. -/
theorem spectral_of_modes {b₀ : ℝ} {active : ℕ → Finset ℕ}
    (hT : T = ∑' k, d k) (hb : 0 < b) (ha : 1 < a) (hR : 0 < R) (hJ : 1 ≤ J)
    (hc : 0 < c) (hC : 0 < C) (hm : 0 < m) (hM : 0 < M) (hf : 0 < f) (hg : 0 < g)
    (hd : ∀ j, c * H J j / (R * a^j) ≤ d j ∧ d j ≤ C * H J j / (R * a^j))
    (hfreq : ∀ j n, n ∈ active j → f * (R * a^j) ≤ freq n ∧ freq n ≤ g * (R * a^j))
    (hmass : ∀ t ∈ Ico 0 T,
      m ≤ ∑ n ∈ active (Duration.generation d t), (x t n ^ 2 + v t n ^ 2) ∧
      (∑ n ∈ active (Duration.generation d t), (x t n ^ 2 + v t n ^ 2)) ≤ M)
    (hpass : ∀ t ∈ Ico 0 T, ∀ n ∉ active (Duration.generation d t),
      |x t n| ≤ A n ∧ |v t n| ≤ A n)
    (hA : ∀ k : ℕ, Summable (fun n => freq n ^ k * A n ^ 2))
    (hs : ModalSolution b₀ (√b * T) (Rescale.X b x) (Rescale.V b v)) :
    TwoSided (√b * T) (reconstruct (Rescale.X b x)) := by
  intro σ hσ
  obtain ⟨l, hl, h, hh, hr⟩ :=
    index_rate hT hb ha hR hJ hc hC hm hM hf hg hd hfreq hmass hpass hA σ hσ
  refine ⟨l, hl, h, hh, ?_⟩
  have ht := (rescaled_clock hb hJ ha hR hc hC hd hT).1
  filter_upwards [hr, Ico_mem_nhdsLT (Rescale.terminal_pos hb ht)] with t hrt ht'
  rw [spectral_eq hs ht' σ]
  exact hrt

/-- The normalized solution has this rate in physical time. -/
theorem spectral {active : ℕ → Finset ℕ}
    (hT : T = ∑' k, d k) (hb : 0 < b) (ha : 1 < a) (hR : 0 < R) (hJ : 1 ≤ J)
    (hc : 0 < c) (hC : 0 < C) (hm : 0 < m) (hM : 0 < M) (hf : 0 < f) (hg : 0 < g)
    (hd : ∀ j, c * H J j / (R * a^j) ≤ d j ∧ d j ≤ C * H J j / (R * a^j))
    (hfreq : ∀ j n, n ∈ active j → f * (R * a^j) ≤ freq n ∧ freq n ≤ g * (R * a^j))
    (hmass : ∀ t ∈ Ico 0 T,
      m ≤ ∑ n ∈ active (Duration.generation d t), (x t n ^ 2 + v t n ^ 2) ∧
      (∑ n ∈ active (Duration.generation d t), (x t n ^ 2 + v t n ^ 2)) ≤ M)
    (hpass : ∀ t ∈ Ico 0 T, ∀ n ∉ active (Duration.generation d t),
      |x t n| ≤ A n ∧ |v t n| ≤ A n)
    (hA : ∀ k : ℕ, Summable (fun n => freq n ^ k * A n ^ 2))
    (hs : ModalSolution b T x v) :
    TwoSided (√b * T) (reconstruct (Rescale.X b x)) := by
  exact spectral_of_modes hT hb ha hR hJ hc hC hm hM hf hg hd hfreq hmass hpass hA
    (Rescale.normalize hb hs)

/-- Divergence of the comparison function at the physical endpoint. -/
theorem tendsto_clock (T : ℝ) : Tendsto (clock T) (𝓝[<] T) atTop := by
  have ht : Tendsto (fun t : ℝ => T - t) (𝓝[<] T) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hi : Tendsto id (𝓝[<] T) (𝓝 T) := tendsto_id'.mpr nhdsWithin_le_nhds
      simpa only [sub_self, id_eq] using hi.const_sub T
    · filter_upwards [eventually_mem_nhdsWithin] with t h
      exact sub_pos.mpr (show t < T from h)
  have h₁ : Tendsto (fun t => 1 / (T - t)) (𝓝[<] T) atTop := by
    simp only [one_div]
    exact tendsto_inv_nhdsGT_zero.comp ht
  refine tendsto_atTop_mono' _ ?_ h₁
  filter_upwards [(Real.tendsto_log_atTop.comp h₁).eventually (eventually_ge_atTop 1),
    eventually_mem_nhdsWithin] with t hl ht'
  exact div_le_div_of_nonneg_right (one_le_pow₀ hl) (sub_nonneg.mpr (le_of_lt ht'))

/-- The rate itself implies the full left-limit conclusion, independently of
the qualitative proof via escaping finite sets. -/
theorem TwoSided.tendsto {u : ℝ → ℝ → ℝ} (h : TwoSided T u) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun t => normSq (1/2 + σ) (u t) + normSq σ (velocity u t)) (𝓝[<] T) atTop := by
  obtain ⟨l, hl, _, _, h₀⟩ := h σ hσ
  have hpow := (tendsto_rpow_atTop (show 0 < 4 * σ by positivity)).comp (tendsto_clock T)
  exact tendsto_atTop_mono' _ (h₀.mono fun _ ht => ht.1) (hpow.const_mul_atTop hl)

/-- The quantitative assertion in standard asymptotic notation. -/
theorem TwoSided.isTheta {u : ℝ → ℝ → ℝ} (h : TwoSided T u) {σ : ℝ} (hσ : 0 < σ) :
    Asymptotics.IsTheta (𝓝[<] T)
      (fun t => normSq (1/2 + σ) (u t) + normSq σ (velocity u t))
      (fun t => clock T t ^ (4 * σ)) := by
  obtain ⟨l, hl, H, _, h₀⟩ := h σ hσ
  have hq := (tendsto_clock T).eventually (eventually_ge_atTop 0)
  refine ⟨Asymptotics.IsBigO.of_bound H ?_, Asymptotics.IsBigO.of_bound l⁻¹ ?_⟩
  · filter_upwards [h₀, hq] with t ht hq'
    have hp := Real.rpow_nonneg hq' (4 * σ)
    rw [Real.norm_eq_abs, abs_of_nonneg ((mul_nonneg hl.le hp).trans ht.1),
      Real.norm_eq_abs, abs_of_nonneg hp]
    exact ht.2
  · filter_upwards [h₀, hq] with t ht hq'
    have hp := Real.rpow_nonneg hq' (4 * σ)
    rw [Real.norm_eq_abs, abs_of_nonneg hp, Real.norm_eq_abs,
      abs_of_nonneg ((mul_nonneg hl.le hp).trans ht.1)]
    exact (le_inv_mul_iff₀ hl).mpr ht.1

end Kirchhoff.Rate

namespace Kirchhoff.Terminal.Approximation.Witness

open Cascade (H Label Letter)
open Cascade.Frequencies (Admissible)

set_option linter.concreteInstances false

variable {β E a R c C f g : ℝ} {J : ℕ} {P : Approximation β E} {w : P.Extraction}

/-- A packet includes the adjacent slot. This only increases the frequency
upper constant by one factor of the fixed dilation. -/
theorem packet_frequencies [grid : Grid] {P : @Approximation grid β E} (ha : 1 < a) (hR : 0 < R) (hf : 0 < f) (hg : 0 < g)
    (hslot : ∀ j n, n ∈ P.slot j → f * (R * a^j) ≤ freq n ∧ freq n ≤ g * (R * a^j)) :
    ∀ j n, n ∈ packet P.slot j → f * (R * a^j) ≤ freq n ∧ freq n ≤ (g * a) * (R * a^j) := by
  intro j n hn
  have ha' := zero_lt_one.trans ha
  rcases Finset.mem_union.mp hn with h | h
  · obtain ⟨hl, hu⟩ := hslot j n h
    exact ⟨hl, hu.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hg.le ha.le) (by positivity))⟩
  · obtain ⟨hl, hu⟩ := hslot (j+1) n h
    rw [pow_succ] at hl hu
    refine ⟨le_trans ?_ hl, hu.trans_eq (by ring)⟩
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (by positivity) ha.le) hR.le) hf.le

/-- The same extraction as in the classical blow-up construction realizes
the rate for every real exponent. -/
theorem wave_rate (hw : Witness w) (ha : 1 < a) (hR : 0 < R) (hJ : 1 ≤ J)
    (hc : 0 < c) (hC : 0 < C) (hf : 0 < f) (hg : 0 < g)
    (hd : ∀ j, c * H J j / (R * a^j) ≤ w.d j ∧ w.d j ≤ C * H J j / (R * a^j))
    (hslot : ∀ j n, n ∈ P.slot j → f * (R * a^j) ≤ freq n ∧ freq n ≤ g * (R * a^j)) :
    Rate.TwoSided w.endTime w.wave :=
  Rate.spectral rfl hw.coeff_pos ha hR hJ hc hC (half_pos P.hE.1)
    (mul_pos (by norm_num) P.bound_pos) hf (mul_pos hg (zero_lt_one.trans ha))
    hd (packet_frequencies ha hR hf hg hslot) hw.active hw.passive P.rapid_square hw.solution

/-- The rate in the original time variable before normalizing the constant
part of the coefficient. -/
theorem unscaled_rate (hw : Witness w) (ha : 1 < a) (hR : 0 < R) (hJ : 1 ≤ J)
    (hc : 0 < c) (hC : 0 < C) (hf : 0 < f) (hg : 0 < g)
    (hd : ∀ j, c * H J j / (R * a^j) ≤ w.d j ∧ w.d j ≤ C * H J j / (R * a^j))
    (hslot : ∀ j n, n ∈ P.slot j → f * (R * a^j) ≤ freq n ∧ freq n ≤ g * (R * a^j)) :
    Rate.TwoSided w.T (reconstruct w.x) := by
  have hx : Rescale.X 1 w.x = w.x := by funext t n; simp [Rescale.X]
  have hv : Rescale.V 1 w.v = w.v := by funext t n; simp [Rescale.V]
  have hs : ModalSolution (β - w.B) (√(1 : ℝ) * w.T) (Rescale.X 1 w.x) (Rescale.V 1 w.v) := by
    simpa only [hx, hv, Real.sqrt_one, one_mul] using hw.solution
  have hr := Rate.spectral_of_modes (T := w.T) (d := w.d) rfl zero_lt_one ha hR hJ hc hC (half_pos P.hE.1)
    (mul_pos (by norm_num) P.bound_pos) hf (mul_pos hg (zero_lt_one.trans ha))
    hd (packet_frequencies ha hR hf hg hslot) hw.active hw.passive P.rapid_square hs
  simpa only [hx, Real.sqrt_one, one_mul] using hr

/-- It suffices to check the duration bounds before extraction and the frequency
bounds before rounding. No limiting slot estimates are additional inputs. -/
theorem wave_rate_rounded (hw : Witness w) {N : ℕ} {Ω : Label → ℝ}
    (h : Admissible N Ω) (ha : 1 < a) (hJ : 1 ≤ J)
    (hc : 0 < c) (hC : 0 < C) (hf : 0 < f) (hg : 0 < g)
    (hd : ∀ j, c * H J j / (N * a^j) ≤ P.lo j ∧ P.hi j ≤ C * H J j / (N * a^j))
    (hslot : ∀ j n, n ∈ P.slot j → ∃ k : Letter, n = h.embedding (j, k))
    (hΩ : ∀ i : Label, f * a^i.1 ≤ Ω i ∧ Ω i ≤ g * a^i.1) :
    Rate.TwoSided w.endTime w.wave := by
  refine hw.wave_rate ha (Nat.cast_pos.mpr h.pos) hJ hc hC
    (show 0 < f / 2 by positivity) (show 0 < 3 * g / 2 by positivity) ?_ ?_
  · exact fun j => ⟨(hd j).1.trans (w.duration j).1, (w.duration j).2.trans (hd j).2⟩
  · intro j n hn
    obtain ⟨k, rfl⟩ := hslot j n hn
    exact h.shape (j, k) (hΩ _).1 (hΩ _).2

end Kirchhoff.Terminal.Approximation.Witness

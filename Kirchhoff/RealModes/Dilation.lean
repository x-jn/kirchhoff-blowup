module

public import Kirchhoff.RealModes.Orbit
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Restoring the physical frequencies

The modal displacement already contains its frequency. Multiplication of all
frequencies by a positive number therefore only changes the clock of the two
phase coordinates. The trace, energy and nonlinear coefficient are unchanged.
-/

noncomputable section

namespace Kirchhoff.RealModes

open Set Filter
open scoped Topology

variable {ν : ℕ → ℝ} {T q σ t : ℝ}

private theorem mul_mem_time (hq : 0 < q) (ht : t ∈ Ico 0 (T / q)) :
    q * t ∈ Ico 0 T :=
  ⟨mul_nonneg hq.le ht.1, by rw [mul_comm]; exact (lt_div_iff₀ hq).mp ht.2⟩

theorem mul_tendsto_time (T : ℝ) (hq : 0 < q) :
    Tendsto (fun t => q * t) (𝓝[<] (T / q)) (𝓝[<] T) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto id (𝓝[<] (T / q)) (𝓝 (T / q)) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa only [id_eq, mul_div_cancel₀ T hq.ne'] using h.const_mul q
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    change q * t < T
    rw [mul_comm]
    exact (lt_div_iff₀ hq).mp ht

private theorem rapid_dilate {x : ℝ → ℕ → ℝ} (hq : 0 < q) (hx : RapidOn T x) :
    RapidOn (T / q) (fun t => x (q * t)) := by
  intro τ hτ k
  obtain ⟨M, hs, hM⟩ := hx _ (mul_mem_time hq hτ) k
  exact ⟨M, hs, fun t ht => hM (q * t)
    ⟨mul_nonneg hq.le ht.1, mul_le_mul_of_nonneg_left ht.2 hq.le⟩⟩

theorem driven_dilate {x v : ℝ → ℕ → ℝ} (hq : 0 < q) (h : Driven ν 1 T x v) :
    Driven (fun n => q * ν n) 1 (T / q) (fun t => x (q * t)) (fun t => v (q * t)) := by
  have hd (t : ℝ) : HasDerivWithinAt (fun s => q * s) q (Ici 0) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul q).hasDerivWithinAt (s := Ici 0)
  have hm : MapsTo (fun s => q * s) (Ici 0) (Ici 0) := fun _ hs => mul_nonneg hq.le hs
  refine ⟨rapid_dilate hq h.rapidX, rapid_dilate hq h.rapidV, ?_, ?_⟩
  · intro t ht n
    have h' := (h.dx _ (mul_mem_time hq ht) n).comp (h := fun s => q * s) t (hd t) hm
    rw [show ν n * v (q * t) n * q = q * ν n * v (q * t) n by ring] at h'
    exact h'
  · intro t ht n
    have h' := (h.dv _ (mul_mem_time hq ht) n).comp (h := fun s => q * s) t (hd t) hm
    rw [show -ν n * (1 + modalStrain x (q * t)) * x (q * t) n * q =
      -(q * ν n) * (1 + modalStrain x (q * t)) * x (q * t) n by ring] at h'
    exact h'

theorem Moment.dilate (hν : ∀ n, 0 ≤ ν n) (hq : 0 < q) (σ : ℝ) (x v : ℕ → ℝ) :
    Moment (fun n => q * ν n) σ x v = q ^ (4 * σ) * Moment ν σ x v := by
  rw [Moment, Moment, ← tsum_mul_left]
  exact tsum_congr fun n => by rw [Real.mul_rpow hq.le (hν n), mul_assoc]

private def clock (T t : ℝ) : ℝ := Real.log (1 / (T - t)) ^ 2 / (T - t)

/-- In the new time scale the logarithm differs by the constant `log q`.
It therefore suffices to compare the two logarithms for times close to
the endpoint, independently of the spectral exponent. -/
private theorem clock_change (T : ℝ) (hq : 0 < q) :
    ∀ᶠ t in 𝓝[<] (T / q), 0 ≤ clock (T / q) t ∧ 0 ≤ clock T (q * t) ∧
      1/4 * clock (T / q) t ≤ q * clock T (q * t) ∧
      q * clock T (q * t) ≤ 4 * clock (T / q) t := by
  have hd : Tendsto (fun t : ℝ => T / q - t) (𝓝[<] (T / q)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hi : Tendsto id (𝓝[<] (T / q)) (𝓝 (T / q)) := tendsto_id'.mpr nhdsWithin_le_nhds
      simpa only [sub_self, id_eq] using hi.const_sub (T / q)
    · filter_upwards [eventually_mem_nhdsWithin] with t ht
      exact sub_pos.mpr (show t < T / q from ht)
  have hlog : Tendsto (fun t => Real.log (1 / (T / q - t))) (𝓝[<] (T / q)) atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hd)
  filter_upwards [hlog.eventually (eventually_ge_atTop (2 * |Real.log q|)),
    eventually_mem_nhdsWithin] with t ht ht'
  let d := T / q - t
  let L := Real.log (1 / d)
  have hd' : 0 < d := sub_pos.mpr (show t < T / q from ht')
  have hD : T - q * t = q * d := by rw [show d = T / q - t from rfl, mul_sub, mul_div_cancel₀ _ hq.ne']
  have hpos : 0 < T - q * t := hD.symm ▸ mul_pos hq hd'
  have eq : q * clock T (q * t) = (L - Real.log q)^2 / d := by
    have he : Real.log (1 / (T - q * t)) = L - Real.log q := by
      rw [hD, mul_comm, ← div_div, Real.log_div (by positivity) hq.ne']
    unfold clock
    rw [he, hD]
    field_simp
  have hl : 2 * |Real.log q| ≤ L := ht
  have h₀ : 0 ≤ L / 2 := by linarith [abs_nonneg (Real.log q)]
  have hlo : L/2 ≤ L - Real.log q := by linarith [le_abs_self (Real.log q)]
  have hhi : L - Real.log q ≤ 2*L := by linarith [neg_le_abs (Real.log q)]
  rw [eq]
  refine ⟨div_nonneg (sq_nonneg _) hd'.le, div_nonneg (sq_nonneg _) hpos.le, ?_, ?_⟩
  · change 1/4 * (L^2 / d) ≤ _
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [pow_le_pow_left₀ h₀ hlo 2]) hd'.le
  · change _ ≤ 4 * (L^2 / d)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [pow_le_pow_left₀ (h₀.trans hlo) hhi 2]) hd'.le

theorem RateBounds.dilate {F : ℝ → ℝ} (h : RateBounds T σ F) (hq : 0 < q) (hσ : 0 < σ) :
    RateBounds (T / q) σ (fun t => q ^ (4 * σ) * F (q * t)) := by
  obtain ⟨l, hl, u, hu, he⟩ := h
  let p := 4 * σ
  have hp : 0 < p := by unfold p; positivity
  refine ⟨l * (1/4 : ℝ)^p, by positivity, u * (4 : ℝ)^p, by positivity, ?_⟩
  filter_upwards [(mul_tendsto_time T hq).eventually he, clock_change T hq] with t ht hcomp
  obtain ⟨hd, hD, hc, hC⟩ := hcomp
  change l * clock T (q * t)^p ≤ F (q * t) ∧ F (q * t) ≤ u * clock T (q * t)^p at ht
  change l * (1/4 : ℝ)^p * clock (T / q) t ^ p ≤ q^p * F (q * t) ∧
    q^p * F (q * t) ≤ u * (4 : ℝ)^p * clock (T / q) t ^ p
  have hm : 0 ≤ q^p := by positivity
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left ht.1 hm)
    rw [mul_assoc, mul_left_comm (q^p), ← Real.mul_rpow (by norm_num) hd,
      ← Real.mul_rpow hq.le hD]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hc hp.le) hl.le
  · refine le_trans (mul_le_mul_of_nonneg_left ht.2 hm) ?_
    rw [mul_assoc u, mul_left_comm (q^p), ← Real.mul_rpow hq.le hD,
      ← Real.mul_rpow (by norm_num) hd]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hC hp.le) hu.le

/-- Restore physical time on a once-and-for-all selected subsystem.
The phase coordinates satisfy the unforced law with coefficient
`1 + ∑' n, x n ^ 2`, with exactly the same initial energy and terminal gap. -/
def Orbit.dilate {ν : ℕ → ℝ} (o : Orbit ν) {q : ℝ} (hq : 0 < q) : Orbit (fun n => q * ν n) where
  T := o.T / q
  x t := o.x (q * t)
  v t := o.v (q * t)
  p := o.p
  q := o.q
  pos := div_pos o.pos hq
  bounds := by
    obtain ⟨c, hc, C, hC, hb⟩ := o.bounds
    refine ⟨q*c, mul_pos hq hc, q*C, mul_pos hq hC, fun n => ?_⟩
    rw [mul_assoc, mul_assoc q C]
    exact ⟨mul_le_mul_of_nonneg_left (hb n).1 hq.le, mul_le_mul_of_nonneg_left (hb n).2 hq.le⟩
  motion := driven_dilate hq o.motion
  energy t ht := by
    change modalEnergy 1 o.x o.v (q * t) = modalEnergy 1 o.x o.v (q * 0)
    rw [mul_zero]
    exact o.energy _ (mul_mem_time hq ht)
  rapidP := o.rapidP
  rapidQ := o.rapidQ
  limX n := (o.limX n).comp (mul_tendsto_time o.T hq)
  limV n := (o.limV n).comp (mul_tendsto_time o.T hq)
  gap := by
    change _ < modalEnergy 1 o.x o.v (q * 0)
    rw [mul_zero]
    exact o.gap
  rate σ hσ := by
    obtain ⟨c, hc, _, _, hb⟩ := o.bounds
    have hν (n : ℕ) : 0 ≤ ν n := le_trans (by unfold freq; positivity) (hb n).1
    simp only [Moment.dilate hν hq]
    exact (o.rate σ hσ).dilate hq hσ
  blowup σ hσ := by
    obtain ⟨c, hc, _, _, hb⟩ := o.bounds
    have hν (n : ℕ) : 0 ≤ ν n := le_trans (by unfold freq; positivity) (hb n).1
    simp only [Moment.dilate hν hq]
    exact ((o.blowup σ hσ).comp (mul_tendsto_time o.T hq)).const_mul_atTop
      (show 0 < q ^ (4 * σ) by positivity)

end Kirchhoff.RealModes

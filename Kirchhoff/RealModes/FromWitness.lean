module

public import Kirchhoff.RealModes.Orbit
public import Kirchhoff.Analysis.Rate

@[expose] public section

/-!
# Removing the offset on a real frequency grid

Only the time and the two amplitudes change in this normalization. The
frequency grid remains fixed. Every fixed mode is eventually outside the
active packet, so the terminal coordinates obey the same Gaussian majorant
as the passive modes. All conclusions concern the same extraction.
-/

noncomputable section

namespace Kirchhoff

open Set Filter
open scoped Topology

namespace Driven

open Rescale

variable {ν : ℕ → ℝ} {b T : ℝ} {x v : ℝ → ℕ → ℝ}

/-- Normalization of the constant term in the Kirchhoff law. -/
theorem normalize (h : Driven ν b T x v) (hb : 0 < b) :
    Driven ν 1 (√b * T) (X b x) (V b v) := by
  refine ⟨rapid hb h.rapidX _, rapid hb h.rapidV _, ?_, ?_⟩
  · intro t ht n
    apply (deriv_scale hb (h.dx _ (time_mem hb ht) n) (√b)).congr_deriv
    rw [mul_one_div, div_div, Real.mul_self_sqrt hb.le, mul_div_assoc]
    rfl
  · intro t ht n
    apply (deriv_scale hb (h.dv _ (time_mem hb ht) n) b).congr_deriv
    rw [coefficient hb h.rapidX ht, X]
    ring

/-- The doubled energy scales by the inverse square of the constant term. -/
theorem energy_scale (h : Driven ν b T x v) (hb : 0 < b) {t : ℝ}
    (ht : t ∈ Ico 0 (√b * T)) :
    modalEnergy 1 (X b x) (V b v) t = modalEnergy b x v (t / √b) / b ^ 2 := by
  rw [modalEnergy, modalEnergy, strain_X hb h.rapidX ht, strain_V hb h.rapidV ht]
  field_simp

end Driven

namespace RealModes

/-- The lower logarithmic rate forces the full left limit. -/
theorem RateBounds.tendsto {T σ : ℝ} {F : ℝ → ℝ} (h : RateBounds T σ F)
    (hσ : 0 < σ) : Tendsto F (𝓝[<] T) atTop := by
  obtain ⟨l, hl, _, _, hbound⟩ := h
  have hpow := (tendsto_rpow_atTop (show 0 < 4 * σ by positivity)).comp (Rate.tendsto_clock T)
  exact tendsto_atTop_mono' _ (hbound.mono fun _ ht => ht.1) (hpow.const_mul_atTop hl)

set_option linter.concreteInstances false

variable [G : Grid] {β E : ℝ} {P : Terminal.Approximation β E}

/-- The physical frequencies of the active packet diverge, so each fixed
coordinate is eventually passive. -/
private theorem terminal_majorant (w : P.Extraction) {p q : ℕ → ℝ}
    (hx : ∀ n, Tendsto (fun t => w.x t n) (𝓝[<] w.T) (𝓝 (p n)))
    (hv : ∀ n, Tendsto (fun t => w.v t n) (𝓝[<] w.T) (𝓝 (q n)))
    (n : ℕ) : |p n| ≤ P.A n ∧ |q n| ≤ P.A n := by
  have he : ∀ᶠ t in 𝓝[<] w.T, |w.x t n| ≤ P.A n ∧ |w.v t n| ≤ P.A n := by
    apply Escape.eventually_generation (Duration.strictMono_start w.duration_pos)
      (Duration.tendsto_start_tsum w.sum)
    filter_upwards [P.packet_above_grid (Grid.ν n + 1)] with j hj t ht
    exact (w.generation_bounds ht).2 n (fun hn => by linarith [hj n hn])
  exact ⟨le_of_tendsto (hx n).abs (he.mono fun _ h => h.1),
    le_of_tendsto (hv n).abs (he.mono fun _ h => h.2)⟩

private theorem rapid_trace (P : Terminal.Approximation β E) {p : ℕ → ℝ}
    (hp : ∀ n, |p n| ≤ P.A n) (c : ℝ) : RapidOn 1 (fun _ n => p n / c) := by
  intro τ _ k
  refine ⟨_, (P.rapid k).div_const |c|, fun _ _ n => ?_⟩
  rw [abs_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hp n)
    (pow_nonneg (freq_pos n).le _)) (abs_nonneg _)

/-- Convert the finite-system limit into a normalized orbit with explicit
terminal profile and a strict energy deficit. -/
theorem of_witness (w : P.Extraction) (hw : P.Witness w)
    (hr : ∀ σ : ℝ, 0 < σ → RateBounds (√(β - w.B) * w.T) σ
      (fun t => Moment Grid.ν σ (Rescale.X (β - w.B) w.x t) (Rescale.V (β - w.B) w.v t))) :
    Nonempty (Orbit Grid.ν) := by
  have hb := hw.coeff_pos
  have hT := Rescale.terminal_pos hb hw.pos
  have h0 : (0 : ℝ) ∈ Ico 0 (√(β - w.B) * w.T) := ⟨le_rfl, hT⟩
  have energy (t : ℝ) (ht : t ∈ Ico 0 (√(β - w.B) * w.T)) :
      modalEnergy 1 (Rescale.X (β - w.B) w.x) (Rescale.V (β - w.B) w.v) t =
        (E + w.G + β * w.B - w.B ^ 2 / 2) / (β - w.B) ^ 2 := by
    rw [hw.drive.energy_scale hb ht, hw.energy _ (Rescale.time_mem hb ht)]
  obtain ⟨p, q, hx, hv, hB, hG⟩ := w.trace_coordinates hw.pos
  have hbound := terminal_majorant w hx hv
  have hlim := Rescale.limits hb hx hv
  refine ⟨{
    T := √(β - w.B) * w.T
    x := Rescale.X (β - w.B) w.x
    v := Rescale.V (β - w.B) w.v
    p := fun n => p n / √(β - w.B)
    q := fun n => q n / (β - w.B)
    pos := hT
    bounds := ⟨1 / 2, by norm_num, 2, by norm_num, fun n =>
      ⟨by linarith [Grid.lower n], Grid.upper n⟩⟩
    motion := hw.drive.normalize hb
    energy := fun t ht => (energy t ht).trans (energy 0 h0).symm
    rapidP := rapid_trace P (p := p) (fun n => (hbound n).1) _
    rapidQ := rapid_trace P (p := q) (fun n => (hbound n).2) _
    limX := fun n => (hlim n).1
    limV := fun n => (hlim n).2
    gap := ?_
    rate := hr
    blowup := fun σ hσ => (hr σ hσ).tendsto hσ
  }⟩
  rw [energy 0 h0, modalEnergy, one_mul]
  change Rescale.traceEnergy (fun n => p n / √(β - w.B)) (fun n => q n / (β - w.B)) < _
  rw [Rescale.trace_energy hb hB hG]
  exact div_lt_div_of_pos_right (by linarith [P.hE.1]) (sq_pos_of_pos hb)

end RealModes
end Kirchhoff

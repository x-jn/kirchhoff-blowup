module

public import Kirchhoff.RealModes.Hilbert.Lift
public import Kirchhoff.RealModes.Hilbert.Statement

@[expose] public section

/-!
# The physical equation and higher energies

Reconstruction divides each weighted displacement by its own frequency.
The equation and its coefficient both involve the original operator.
-/

noncomputable section

namespace Kirchhoff.RealModes.Hilbert

open Set Filter TimeJet
open scoped Topology ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ν : ℕ → ℝ} (o : Orbit ν) {e : ℕ → E}

def U (e : ℕ → E) (s t : ℝ) : E := spectralSeries e ν (fun n => o.x t n / ν n) s
def V (e : ℕ → E) (s t : ℝ) : E := spectralSeries e ν (o.v t) s
def P (e : ℕ → E) (s : ℝ) : E := spectralSeries e ν (fun n => o.p n / ν n) s
def Q (e : ℕ → E) (s : ℝ) : E := spectralSeries e ν o.q s

theorem U_half (e : ℕ → E) (t : ℝ) : U o e (1/2) t = series e (o.x t) :=
  spectral_half o e (o.x t)

theorem P_half (e : ℕ → E) : P o e (1/2) = series e o.p := spectral_half o e o.p

theorem acceleration :
    RapidOn o.T (fun t n => -ν n * (1 + modalStrain o.x t) * o.x t n) := by
  have hx := o.jetX 0
  have hs : Jet o.T 0 (fun t n => o.x t n ^ 2) := by
    simpa only [sq] using hx.mul hx
  apply ((o.jet_mul_freq (hx.add (hs.tsum_mul hx))).const_mul (-1)).congr
  intro t _ n
  unfold modalStrain
  ring

variable [CompleteSpace E] (he : Orthonormal ℝ e)

include he

theorem wave_smooth (s : ℝ) :
    ContDiffOn ℝ ∞ (U o e s) (Ico 0 o.T) ∧ ContDiffOn ℝ ∞ (V o e s) (Ico 0 o.T) :=
  ⟨spectral_smooth o he o.jetU s, spectral_smooth o he o.jetV s⟩

theorem wave_derivative (s t : ℝ) (ht : t ∈ Ico 0 o.T) :
    HasDerivWithinAt (U o e s) (V o e s t) (Ici 0) t :=
  spectral_deriv o he (o.rapid_div_freq o.motion.rapidX) o.motion.rapidV o.du s t ht

theorem strain_eq {t : ℝ} (ht : t ∈ Ico 0 o.T) :
    ‖U o e (1/2) t‖ ^ 2 = modalStrain o.x t := by
  rw [U_half]
  exact series_norm_sq he (o.motion.rapidX.square.summable ht)

theorem energy_eq {t : ℝ} (ht : t ∈ Ico 0 o.T) :
    doubled (U o e (1/2) t) (V o e 0 t) = modalEnergy 1 o.x o.v t := by
  rw [doubled, strain_eq o he ht, V, spectral_zero,
    series_norm_sq he (o.motion.rapidV.square.summable ht), modalEnergy, one_mul]
  rfl

theorem wave_energy (t : ℝ) (ht : t ∈ Ico 0 o.T) :
    doubled (U o e (1/2) t) (V o e 0 t) = doubled (U o e (1/2) 0) (V o e 0 0) := by
  rw [energy_eq o he ht, energy_eq o he (left_mem_Ico.mpr o.pos), o.energy t ht]

theorem wave_gap : doubled (P o e (1/2)) (Q o e 0) < doubled (U o e (1/2) 0) (V o e 0 0) := by
  have ht : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := left_mem_Ico.mpr zero_lt_one
  rw [energy_eq o he (left_mem_Ico.mpr o.pos), doubled, P_half, Q, spectral_zero,
    series_norm_sq he (o.rapidQ.square.summable ht),
    series_norm_sq he (o.rapidP.square.summable ht)]
  simpa only [modalEnergy, one_mul, modalStrain] using o.gap

theorem higher_eq (σ : ℝ) {t : ℝ} (ht : t ∈ Ico 0 o.T) :
    higher (U o e) (V o e) σ t = Moment ν σ (o.x t) (o.v t) :=
  spectral_moment o he o.motion.rapidX o.motion.rapidV σ ht

theorem wave_rate (σ : ℝ) (hσ : 0 < σ) : RateBounds o.T σ (higher (U o e) (V o e) σ) := by
  obtain ⟨a, ha, b, hb, h⟩ := o.rate σ hσ
  refine ⟨a, ha, b, hb, ?_⟩
  filter_upwards [Ico_mem_nhdsLT o.pos, h] with t ht h'
  rw [higher_eq o he σ ht]
  exact h'

theorem wave_blowup (σ : ℝ) (hσ : 0 < σ) :
    Tendsto (higher (U o e) (V o e) σ) (𝓝[<] o.T) atTop := by
  apply (o.blowup σ hσ).congr'
  filter_upwards [Ico_mem_nhdsLT o.pos] with t ht using (higher_eq o he σ ht).symm

variable {A : E →ₗ.[ℝ] E} (hA : IsSelfAdjoint A)
  (heig : ∀ i, (e i, (ν i)^2 • e i) ∈ A.graph)

include hA heig

theorem wave_powers (t : ℝ) (ht : t ∈ Ico 0 o.T) :
    Powers A (fun s => U o e s t) ∧ Powers A (fun s => V o e s t) :=
  ⟨spectral_powers o he hA heig (o.rapid_div_freq o.motion.rapidX) ht,
    spectral_powers o he hA heig o.motion.rapidV ht⟩

theorem trace_powers : Powers A (P o e) ∧ Powers A (Q o e) :=
  ⟨spectral_powers o he hA heig (o.rapid_div_freq o.rapidP) (left_mem_Ico.mpr zero_lt_one),
    spectral_powers o he hA heig o.rapidQ (left_mem_Ico.mpr zero_lt_one)⟩

/-- Strong derivatives at all times, including the right derivative
at zero. The half-power norm is replaced by the actual quadratic form. -/
theorem wave_solution : Solution A o.T (U o e 0) (V o e 0) (U o e 1) (V o e 1) := by
  have hpow := wave_powers o he hA heig
  have hu (t : ℝ) (ht : t ∈ Ico 0 o.T) := ((hpow t ht).1.spectral 1).one hA
  refine ⟨(wave_smooth o he 0).1, (wave_smooth o he 0).2,
    (wave_smooth o he 1).1, (wave_smooth o he 1).2, hu,
    fun t ht => ((hpow t ht).2.spectral 1).one hA,
    wave_derivative o he 0, wave_derivative o he 1, ?_⟩
  intro t ht
  have hs := ((hpow t ht).1.spectral (1/2)).half hA (hu t ht)
  rw [strain_eq o he ht] at hs
  have ha : series e (fun n => -ν n * (1 + modalStrain o.x t) * o.x t n) =
      -(1 + modalStrain o.x t) • U o e 1 t := by
    have h := series_hasSum he
      ((rapid_power o (o.rapid_div_freq o.motion.rapidX) 1).square.summable ht)
    apply HasSum.tsum_eq
    refine (h.const_smul (-(1 + modalStrain o.x t))).congr_fun ?_
    intro n
    rw [smul_smul, mul_one, Real.rpow_two, sq, mul_assoc (ν n),
      mul_div_cancel₀ _ (o.pos_freq n).ne']
    congr 1
    ring
  rw [← hs, ← ha, show V o e 0 = (fun r => series e (o.v r)) by
    funext r
    exact spectral_zero e ν (o.v r)]
  exact series_deriv he o.motion.rapidV (acceleration o) o.motion.dv t ht

end Kirchhoff.RealModes.Hilbert

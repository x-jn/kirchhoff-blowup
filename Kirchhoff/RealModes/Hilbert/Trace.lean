module

public import Kirchhoff.RealModes.Hilbert.Wave
public import Kirchhoff.Analysis.Trace

@[expose] public section

/-!
# Weak convergence and a strict loss of energy

Coordinate convergence is used only after a uniform Hilbert norm bound has
been proved. The synthesis isometry transports the weak limit into the full
space, including its tests outside the chosen span.
-/

noncomputable section

namespace Kirchhoff.RealModes.Hilbert

open Set Filter
open scoped Topology InnerProductSpace

section Product

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} {l : Filter ι}

theorem pair_weak {u : ι → E} {v : ι → F} {x : E} {y : F}
    (hu : Tendsto (fun t => toWeakSpace ℝ _ (u t)) l (𝓝 (toWeakSpace ℝ _ x)))
    (hv : Tendsto (fun t => toWeakSpace ℝ _ (v t)) l (𝓝 (toWeakSpace ℝ _ y))) :
    Tendsto (fun t => toWeakSpace ℝ _ (u t, v t)) l (𝓝 (toWeakSpace ℝ _ (x,y))) := by
  let f := ContinuousLinearMap.inl ℝ E F
  let g := ContinuousLinearMap.inr ℝ E F
  have h := ((WeakSpace.map f).continuous.continuousAt.tendsto.comp hu).add
    ((WeakSpace.map g).continuous.continuousAt.tendsto.comp hv)
  have he (a : E) (b : F) :
      WeakSpace.map f (toWeakSpace ℝ _ a) + WeakSpace.map g (toWeakSpace ℝ _ b) =
        toWeakSpace ℝ _ (a,b) := by
    change toWeakSpace ℝ _ (f a) + toWeakSpace ℝ _ (g b) = _
    rw [← map_add]
    simp [f, g]
  simpa only [Function.comp_apply, he] using h

end Product

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {e : ℕ → E} (he : Orthonormal ℝ e)

include he in
theorem weak_series {T C : ℝ} {f : ℝ → ℕ → ℝ} {p : ℕ → ℝ}
    (hT : 0 < T) (hf : RapidOn T f) (hp : RapidOn 1 (fun _ => p))
    (hb : ∀ t ∈ Ico 0 T, modalStrain f t ≤ C)
    (hl : ∀ n, Tendsto (fun t => f t n) (𝓝[<] T) (𝓝 (p n))) :
    Tendsto (fun t => toWeakSpace ℝ _ (series e (f t)))
      (𝓝[<] T) (𝓝 (toWeakSpace ℝ _ (series e p))) := by
  classical
  let z (t : ℝ) : EnergySeq := if ht : t ∈ Ico 0 T then
    ⟨f t, mem_energySeq_iff.mpr (hf.square.summable ht)⟩ else 0
  let y : EnergySeq :=
    ⟨p, mem_energySeq_iff.mpr (hp.square.summable (left_mem_Ico.mpr zero_lt_one))⟩
  have hz (t : ℝ) (ht : t ∈ Ico 0 T) : (z t : ℕ → ℝ) = f t := by
    unfold z
    rw [dite_eq_left ht]
    rfl
  have hnorm : ∀ᶠ t in 𝓝[<] T, ‖z t‖ ≤ C + 1 := by
    filter_upwards [Ico_mem_nhdsLT hT] with t ht
    have hs : ‖z t‖ ^ 2 ≤ C := by
      rw [EnergySeq.norm_sq, hz t ht]
      exact hb t ht
    nlinarith only [hs, sq_nonneg (‖z t‖ - 1 / 2)]
  have hlim (n : ℕ) : Tendsto (fun t => z t n) (𝓝[<] T) (𝓝 (y n)) := by
    apply (hl n).congr'
    filter_upwards [Ico_mem_nhdsLT hT] with t ht using congrFun (hz t ht).symm n
  have h := (WeakSpace.map (synthesis he).toContinuousLinearMap).continuous.continuousAt.tendsto.comp
    (Trace.weak_tendsto hnorm hlim)
  apply h.congr'
  filter_upwards [Ico_mem_nhdsLT hT] with t ht
  change toWeakSpace ℝ _ (series e (z t)) = _
  rw [hz t ht]

variable {ν : ℕ → ℝ} (o : Orbit ν)

theorem strain_bound (t : ℝ) (ht : t ∈ Ico 0 o.T) :
    modalStrain o.x t ≤ modalEnergy 1 o.x o.v 0 ∧
      modalStrain o.v t ≤ modalEnergy 1 o.x o.v 0 := by
  rw [← o.energy t ht, modalEnergy, one_mul]
  have hx : 0 ≤ modalStrain o.x t := tsum_nonneg (fun _ => sq_nonneg _)
  have hv : 0 ≤ modalStrain o.v t := tsum_nonneg (fun _ => sq_nonneg _)
  constructor <;> linarith [sq_nonneg (modalStrain o.x t)]

theorem displacement_bound :
    ∃ C : ℝ, ∀ t ∈ Ico 0 o.T, modalStrain (fun t n => o.x t n / ν n) t ≤ C := by
  obtain ⟨c, hc, _, _, h⟩ := o.bounds
  refine ⟨c⁻¹ ^ 2 * modalEnergy 1 o.x o.v 0, fun t ht => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (strain_bound o t ht).1 (sq_nonneg (c⁻¹)))
  refine hasSum_le ?_ ((o.rapid_div_freq o.motion.rapidX).square.summable ht).hasSum
    ((o.motion.rapidX.square.summable ht).hasSum.mul_left _)
  intro n
  rw [div_eq_inv_mul, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact pow_le_pow_left₀ (inv_pos.mpr (o.pos_freq n)).le
    (inv_anti₀ hc ((le_mul_of_one_le_right hc.le (by simp [freq])).trans (h n).1)) _

include he

theorem weak_u :
    Tendsto (fun t => toWeakSpace ℝ _ (U o e 0 t))
      (𝓝[<] o.T) (𝓝 (toWeakSpace ℝ _ (P o e 0))) := by
  obtain ⟨_, h⟩ := displacement_bound o
  simp only [U, P, spectral_zero]
  exact weak_series he o.pos (o.rapid_div_freq o.motion.rapidX) (o.rapid_div_freq o.rapidP) h
    fun n => (o.limX n).div_const _

theorem weak_half :
    Tendsto (fun t => toWeakSpace ℝ _ (U o e (1/2) t))
      (𝓝[<] o.T) (𝓝 (toWeakSpace ℝ _ (P o e (1/2)))) := by
  simp only [U_half, P_half]
  exact weak_series he o.pos o.motion.rapidX o.rapidP (fun t ht => (strain_bound o t ht).1) o.limX

theorem weak_v :
    Tendsto (fun t => toWeakSpace ℝ _ (V o e 0 t))
      (𝓝[<] o.T) (𝓝 (toWeakSpace ℝ _ (Q o e 0))) := by
  simp only [V, Q, spectral_zero]
  exact weak_series he o.pos o.motion.rapidV o.rapidQ (fun t ht => (strain_bound o t ht).2) o.limV

theorem weak_graph :
    Tendsto (fun t => toWeakSpace ℝ _ ((U o e 0 t, U o e (1/2) t), V o e 0 t))
      (𝓝[<] o.T) (𝓝 (toWeakSpace ℝ _ ((P o e 0, P o e (1/2)), Q o e 0))) :=
  pair_weak (pair_weak (weak_u he o) (weak_half he o)) (weak_v he o)

/-- Every nontrivial approach to the endpoint has the same strict gap. -/
theorem no_strong {ι : Type*} {l : Filter ι} [l.NeBot] {τ : ι → ℝ}
    (hτ : Tendsto τ l (𝓝[<] o.T)) (z : E × E) :
    ¬ Tendsto (fun i => (U o e (1/2) (τ i), V o e 0 (τ i))) l (𝓝 z) := by
  intro hz
  have hw := pair_weak (weak_half he o) (weak_v he o)
  have heq : z = (P o e (1/2), Q o e 0) := (toWeakSpace ℝ _).injective
    (tendsto_nhds_unique (WeakSpace.continuous_toWeakSpace.continuousAt.tendsto.comp hz)
      (hw.comp hτ))
  subst z
  have hc : Continuous (fun p : E × E => doubled p.1 p.2) := by
    unfold doubled
    fun_prop
  have hE : Tendsto (fun i => doubled (U o e (1/2) (τ i)) (V o e 0 (τ i))) l
      (𝓝 (doubled (U o e (1/2) 0) (V o e 0 0))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hτ.eventually (Ico_mem_nhdsLT o.pos)] with i hi using
      (wave_energy o he _ hi).symm
  exact (wave_gap o he).ne (tendsto_nhds_unique (hc.continuousAt.tendsto.comp hz) hE)

end Kirchhoff.RealModes.Hilbert

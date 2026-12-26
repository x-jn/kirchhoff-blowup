module

public import Kirchhoff.Domains.Equation
public import Kirchhoff.Domains.Test.Energy
public import Kirchhoff.Domains.Lift.Basic
public import Kirchhoff.Domains.WeakLimit.Basic
public import Kirchhoff.PDE.Bootstrap

@[expose] public section

/-!
# The physical terminal trace of a selected orbit

The weak trace and its energy are computed in the same basis as the solution.
Modes outside the selected family vanish identically, including at the limit.
-/

noncomputable section

namespace Kirchhoff.Domains

open scoped ContDiff RealInnerProductSpace

/-- The graph energy equals the original Lebesgue integral on smooth
representatives. The velocity here need only be square integrable. -/
theorem stateEnergy_eq_doubledEnergy {d : ℕ} {Ω : Set (Space d)} (ho : IsOpen Ω)
    (z : V Ω × H Ω) {f g : Space d → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    (hu : (V.val z.1 : Space d → ℝ) =ᵐ[μ Ω] f) (hv : (z.2 : Space d → ℝ) =ᵐ[μ Ω] g) :
    stateEnergy z = doubledEnergy Ω f g := by
  have hs := V.energy_self_integral ho z.1 hf hu
  rw [V.energy, real_inner_self_eq_norm_sq] at hs
  rw [stateEnergy, doubledEnergy, strain, norm_sq_integral hv, hs]

end Kirchhoff.Domains

namespace Kirchhoff.Domains.DirichletBasis

open Set Filter RealModes
open scoped Topology RealInnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)} (B : DirichletBasis Ω) (e : ℕ ↪ B.ι)

/-- Coordinate limits are preserved by synthesis on an orthonormal subfamily. -/
theorem liftH_lim {α : Type*} {l : Filter α} {x : α → ℕ → ℝ} {p : ℕ → ℝ}
    (hx : ∀ᶠ i in l, Summable (x i)) (hp : Summable p)
    (h : ∀ n, Tendsto (fun i => x i n) l (𝓝 (p n))) (k : B.ι) :
    Tendsto (fun i => ⟪B.basis k, B.liftH e (x i)⟫) l (𝓝 ⟪B.basis k, B.liftH e p⟫) := by
  by_cases hmem : k ∈ range e
  · obtain ⟨n, rfl⟩ := hmem
    rw [B.coeff_liftH e hp]
    exact (h n).congr' (hx.mono (fun _ hi => (B.coeff_liftH e hi n).symm))
  · rw [B.coeff_liftH_off e hp hmem]
    exact tendsto_const_nhds.congr' (hx.mono (fun _ hi => (B.coeff_liftH_off e hi hmem).symm))

variable (o : Orbit (B.ν ∘ e))

private theorem zero_mem_unit : (0 : ℝ) ∈ Ico 0 1 := ⟨le_rfl, zero_lt_one⟩

/-- Equality to the initial doubled energy in modal coordinates. -/
theorem state_constant (ho : IsOpen Ω) {t : ℝ} (ht : t ∈ Ico 0 o.T) :
    stateEnergy (B.state e (o.x t) (o.v t)) = modalEnergy 1 o.x o.v 0 := by
  rw [← o.energy t ht]
  unfold stateEnergy modalEnergy modalStrain
  rw [one_mul]
  exact B.energy_state e ho o.bounds (o.motion.rapidX.summable ht) (o.motion.rapidV.summable ht)

theorem state_conserved (ho : IsOpen Ω) {t : ℝ} (ht : t ∈ Ico 0 o.T) :
    stateEnergy (B.state e (o.x t) (o.v t)) = stateEnergy (B.state e (o.x 0) (o.v 0)) :=
  (B.state_constant e o ho ht).trans (B.state_constant e o ho ⟨le_rfl, o.pos⟩).symm

theorem state_gap (ho : IsOpen Ω) :
    stateEnergy (B.state e o.p o.q) < stateEnergy (B.state e (o.x 0) (o.v 0)) := by
  rw [B.state_constant e o ho ⟨le_rfl, o.pos⟩]
  refine lt_of_eq_of_lt ?_ o.gap
  unfold stateEnergy modalEnergy modalStrain
  rw [one_mul]
  exact B.energy_state e ho o.bounds (o.rapidP.summable zero_mem_unit)
    (o.rapidQ.summable zero_mem_unit)

/-- The lifted path converges in the weak topology of the full energy space. -/
theorem state_weak (hd : 0 < d) (ho : IsOpen Ω) (hΩ : Bornology.IsBounded Ω) :
    Tendsto (fun t => toWeakSpace ℝ _ (B.state e (o.x t) (o.v t))) (𝓝[<] o.T)
      (𝓝 (toWeakSpace ℝ _ (B.state e o.p o.q))) := by
  have ht : ∀ᶠ t in 𝓝[<] o.T, t ∈ Ico 0 o.T := Ico_mem_nhdsLT o.pos
  have hx := ht.mono fun _ h => o.motion.rapidX.summable h
  have hv := ht.mono fun _ h => o.motion.rapidV.summable h
  have hp : Summable o.p := o.rapidP.summable zero_mem_unit
  have hq : Summable o.q := o.rapidQ.summable zero_mem_unit
  refine WeakLimit.of_coefficients B hd ho hΩ
    (ht.mono fun _ h => B.state_constant e o ho h) ?_ ?_
  · intro k
    rw [B.val_state e o.bounds hp]
    have h := B.liftH_lim e (x := fun t n => o.x t n / B.ν (e n))
      (hx.mono fun _ h => B.summable_div e o.bounds h) (B.summable_div e o.bounds hp)
      (fun n => (o.limX n).div_const _) k
    refine h.congr' ?_
    filter_upwards [hx] with t hxt
    rw [B.val_state e o.bounds hxt]
  · exact B.liftH_lim e hv hq o.limV

theorem state_no_strong_subsequence (hd : 0 < d) (ho : IsOpen Ω) (hΩ : Bornology.IsBounded Ω)
    {ι : Type*} {k : Filter ι} [k.NeBot] {r : ι → ℝ} (hr : Tendsto r k (𝓝[<] o.T))
    (z : V Ω × H Ω) :
    ¬ Tendsto (fun j => B.state e (o.x (r j)) (o.v (r j))) k (𝓝 z) := by
  have ht : ∀ᶠ t in 𝓝[<] o.T, t ∈ Ico 0 o.T := Ico_mem_nhdsLT o.pos
  exact WeakLimit.no_strong (B.state_weak e o hd ho hΩ)
    (ht.mono fun _ h => B.state_conserved e o ho h) (B.state_gap e o ho) hr z

theorem state_no_strong (hd : 0 < d) (ho : IsOpen Ω) (hΩ : Bornology.IsBounded Ω)
    (z : V Ω × H Ω) :
    ¬ Tendsto (fun t => B.state e (o.x t) (o.v t)) (𝓝[<] o.T) (𝓝 z) :=
  B.state_no_strong_subsequence e o hd ho hΩ tendsto_id z

end Kirchhoff.Domains.DirichletBasis

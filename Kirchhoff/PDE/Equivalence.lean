module

public import Kirchhoff.PDE.RapidProjection
public import Kirchhoff.PDE.Reconstruction
public import Kirchhoff.PDE.Cosine
public import Kirchhoff.PDE.Topology

@[expose] public section

/-!
# Equivalence between smooth strings and rapidly decreasing modal solutions

The transforms use the original Lebesgue measure. Equalities between fields are
asserted on the physical strip, so the construction is independent of arbitrary
extensions beyond the endpoints.
-/

open Set MeasureTheory Real
open scoped ContDiff

noncomputable section

namespace Kirchhoff

/-- Frequency-weighted displacement of a physical field. -/
def projectX (u : ℝ → ℝ → ℝ) (t : ℝ) (n : ℕ) := freq n * coeff (u t) n

/-- Velocity of a physical field in the normalized sine basis. -/
def projectV (u : ℝ → ℝ → ℝ) (t : ℝ) (n : ℕ) := coeff (velocity u t) n

variable {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {T t : ℝ} {x v : ℝ → ℕ → ℝ}

theorem eqOn_of_coeff_eq {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 π))
    (hg : ContinuousOn g (Icc 0 π)) (he : ∀ n, coeff f n = coeff g n) :
    EqOn f g (Icc 0 π) := by
  have hae : f =ᵐ[volume.restrict (Icc 0 π)] g := by
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume)).symm]
    exact ae_eq_of_coeff_eq (Dirichlet.memLp_of_continuousOn hf)
      (Dirichlet.memLp_of_continuousOn hg) he
  apply Measure.eqOn_of_ae_eq hae hf hg
  rw [interior_Icc, closure_Ioo pi_pos.ne]

namespace SmoothSolution

theorem strain_eq_projectX (h : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) :
    strain (u t) = modalStrain (projectX u) t := by
  obtain ⟨h₀, hπ⟩ := h.boundary t ht
  rw [Dirichlet.strain_eq_normSq ((h.smooth_spaceSlice ht).of_le (by simp)) h₀ hπ]
  simp only [normSq, mode_half, modalStrain, projectX]

/-- Every smooth solution yields a rapidly decreasing modal solution. -/
theorem toModalSolution (h : SmoothSolution u T u₀ u₁) :
    ModalSolution 1 T (projectX u) (projectV u) where
  rapidX := h.rapid_coeff.mul_freq
  rapidV := h.rapid_coeff_velocity
  dx := fun _ ht n => (h.energy_modal n ht).1
  dv := by
    intro r hr n
    rw [← h.strain_eq_projectX hr]
    exact (h.energy_modal n hr).2

theorem power_domains (h : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) (s : ℝ) :
    InDomain s (u t) ∧ InDomain s (velocity u t) :=
  ⟨⟨Dirichlet.memLp_of_continuousOn (h.smooth_spaceSlice ht).continuousOn,
     h.rapid_coeff.summable_rpow_sq ht (2 * s)⟩,
   ⟨Dirichlet.memLp_of_continuousOn (continuousOn_spaceSlice h.continuousOn_velocity ht),
     h.rapid_coeff_velocity.summable_rpow_sq ht (2 * s)⟩⟩

theorem initial_power_domains (h : SmoothSolution u T u₀ u₁) (hT : 0 < T) (s : ℝ) :
    InDomain s u₀ ∧ InDomain s u₁ := by
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hc₀ : ContinuousOn u₀ (Icc 0 π) :=
    (h.smooth_spaceSlice h0).continuousOn.congr fun _ hx => (h.initial _ hx).1.symm
  have hc₁ : ContinuousOn u₁ (Icc 0 π) :=
    (continuousOn_spaceSlice h.continuousOn_velocity h0).congr fun _ hx => (h.initial _ hx).2.symm
  obtain ⟨hx, hv⟩ := h.power_domains h0 s
  refine ⟨⟨Dirichlet.memLp_of_continuousOn hc₀, hx.2.congr ?_⟩,
    ⟨Dirichlet.memLp_of_continuousOn hc₁, hv.2.congr ?_⟩⟩
  · intro n
    rw [mode, mode, (h.initial_modal n).1]
  · intro n
    rw [mode, mode, (h.initial_modal n).2]

theorem energy_eq_projection (h : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) :
    doubledEnergy u t = modalEnergy 1 (projectX u) (projectV u) t := by
  rw [doubledEnergy, modalEnergy, one_mul, h.strain_eq_projectX ht,
    ← parseval (h.power_domains ht 0).2.1]
  rfl

theorem energy_conservation (h : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) :
    doubledEnergy u t = doubledEnergy u 0 := by
  rw [h.energy_eq_projection ht,
    h.energy_eq_projection (t := 0) ⟨le_rfl, ht.1.trans_lt ht.2⟩,
    h.toModalSolution.energy_eq ht]

/-- Pointwise inversion up to both physical endpoints. -/
theorem reconstruct_projectX (h : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) :
    EqOn (reconstruct (projectX u) t) (u t) (Icc 0 π) := by
  have hm := h.toModalSolution
  apply eqOn_of_coeff_eq (continuousOn_spaceSlice hm.smooth.continuousOn ht)
    (h.smooth_spaceSlice ht).continuousOn
  intro n
  exact mul_left_cancel₀ (freq_ne_zero n) (hm.coeff_x ht n)

theorem reconstruct_projectV (h : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) :
    EqOn (velocity (reconstruct (projectX u)) t) (velocity u t) (Icc 0 π) := by
  have hm := h.toModalSolution
  exact eqOn_of_coeff_eq (continuousOn_spaceSlice (Strip.smooth_velocity hm.smooth).continuousOn ht)
    (continuousOn_spaceSlice h.continuousOn_velocity ht) (hm.coeff_v ht)

end SmoothSolution

namespace ModalSolution

/-- Only the values before the terminal time affect the modal system. -/
theorem congrOn {b : ℝ} {y w : ℝ → ℕ → ℝ} (h : ModalSolution b T x v)
    (hx : EqOn x y (Ico 0 T)) (hv : EqOn v w (Ico 0 T)) :
    ModalSolution b T y w := by
  refine ⟨h.rapidX.congr (fun _ ht => congrFun (hx ht)),
    h.rapidV.congr (fun _ ht => congrFun (hv ht)), ?_, ?_⟩
  · intro r hr n
    rw [← hv hr]
    apply (h.dx r hr n).congr_of_eventuallyEq_of_mem _ hr.1
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr.2)]
      with s hs hsT
    exact congrFun (hx (show s ∈ Ico 0 T from ⟨hs, hsT⟩)).symm n
  · intro r hr n
    have hs : modalStrain x r = modalStrain y r := by rw [modalStrain, modalStrain, hx hr]
    rw [← hx hr, ← hs]
    apply (h.dv r hr n).congr_of_eventuallyEq_of_mem _ hr.1
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr.2)]
      with s hs hsT
    exact congrFun (hv (show s ∈ Ico 0 T from ⟨hs, hsT⟩)).symm n

/-- The modal equations used in reconstruction are equivalent to projection of a
smooth classical solution on the same time interval. -/
theorem iff_smoothSolution (hT : 0 < T) :
    ModalSolution 1 T x v ↔
      ∃ u u₀ u₁, SmoothSolution u T u₀ u₁ ∧
        EqOn (projectX u) x (Ico 0 T) ∧ EqOn (projectV u) v (Ico 0 T) := by
  constructor
  · intro h
    exact ⟨reconstruct x, _, _, h.smoothSolution hT, fun _ ht => funext (h.coeff_x ht),
      fun _ ht => funext (h.coeff_v ht)⟩
  · rintro ⟨u, u₀, u₁, h, hx, hv⟩
    exact h.toModalSolution.congrOn hx hv

end ModalSolution

end Kirchhoff

module

public import Kirchhoff.Second.Basic
public import Kirchhoff.PDE.Consequences
public import Kirchhoff.PDE.Cosine

@[expose] public section

/-!
# The energy distance and continuity on compact time intervals

The quantitative distance uses the sum of the two squared component
norms. The topology of the coordinate space comes from a product with the
maximum metric. The first identity below keeps the physical normalization
exact when passing between these two descriptions.
-/

noncomputable section
namespace Kirchhoff.Second

open Dirichlet Set MeasureTheory
open scoped Real

/-- The first sequence records the half power of the Dirichlet Laplacian.
No additional displacement term is included in the energy distance. -/
theorem sq_coordinates_sub (z w : EnergySpace) :
    sq (coordinates z - coordinates w) =
      ‖z.1.val.2 - w.1.val.2‖ ^ 2 + ‖z.2 - w.2‖ ^ 2 := by
  rw [coordinates_apply, coordinates_apply, sq, Prod.fst_sub, Prod.snd_sub]
  simp only [← map_sub, LinearIsometryEquiv.norm_map]

/-- If the squared graph norm includes the displacement L² term, its
value lies between the squared energy norm and twice that number. -/
theorem graph_sq_bounds (z w : EnergySpace) :
    ‖z.1.val.1 - w.1.val.1‖ ^ 2 + ‖z.1.val.2 - w.1.val.2‖ ^ 2 + ‖z.2 - w.2‖ ^ 2 ∈
      Icc (sq (coordinates z - coordinates w)) (2 * sq (coordinates z - coordinates w)) := by
  rw [sq_coordinates_sub]
  have h := (z.1.property.sub w.1.property).norm_le (by norm_num)
  constructor
  · linarith only [sq_nonneg ‖z.1.val.1 - w.1.val.1‖]
  · linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg ‖z.2 - w.2‖]

/-- Quantitative comparison with the maximum metric on the product. -/
theorem gap_metric_bounds (z w : X) :
    gap z w ∈ Icc (dist z w) (Real.sqrt 2 * dist z w) := by
  rw [gap, sq, Prod.fst_sub, Prod.snd_sub, dist_eq_norm_sub, Prod.norm_def,
    Prod.fst_sub, Prod.snd_sub]
  constructor
  · apply Real.le_sqrt_of_sq_le
    rcases le_total ‖z.1 - w.1‖ ‖z.2 - w.2‖ with h|h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), two_mul]
    exact ⟨by positivity, add_le_add
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _)
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)⟩

variable {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {T τ t s : ℝ}

/-- Parseval for two slices gives the exact squared distance based on the
spatial derivative and velocity, including at time zero. -/
theorem sq_energyPath_sub (h : SmoothSolution u T u₀ u₁)
    (ht : t ∈ Ico 0 T) (hs : s ∈ Ico 0 T) :
    sq (energyPath u T h.energy_domains t - energyPath u T h.energy_domains s) =
      (∫ y in Ioo 0 π, (Strip.dx T u t y - Strip.dx T u s y) ^ 2) +
      (∫ y in Ioo 0 π, (velocity u t y - velocity u s y) ^ 2) := by
  have hx : ⇑(energyPath u T h.energy_domains s).1 = fun n => freq n * coeff (u s) n :=
    funext (energyPath_fst h.energy_domains hs)
  have hv : ⇑(energyPath u T h.energy_domains s).2 = coeff (velocity u s) :=
    funext (energyPath_snd h.energy_domains hs)
  rw [sq, Prod.fst_sub, Prod.snd_sub, energyPath_dist_sq h.energy_domains ht, hx, hv]
  exact (h.hasSum_energyDiff ht hs).tsum_eq

/-- Strong continuity on a compact interval before the singularity. -/
theorem continuousOn_energyPath_Icc (h : SmoothSolution u T u₀ u₁) (hτ : τ ∈ Ico 0 T) :
    ContinuousOn (energyPath u T h.energy_domains) (Icc 0 τ) :=
  h.continuousOn_energyPath.mono (Icc_subset_Ico_right hτ.2)

theorem uniformContinuousOn_energyPath_Icc (h : SmoothSolution u T u₀ u₁)
    (hτ : τ ∈ Ico 0 T) :
    UniformContinuousOn (energyPath u T h.energy_domains) (Icc 0 τ) :=
  isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_energyPath_Icc h hτ)

/-- Uniform continuity measured by the energy distance, using the square
root of the sum of the squared component distances. -/
theorem energyPath_gap_modulus (h : SmoothSolution u T u₀ u₁) (hτ : τ ∈ Ico 0 T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ t ∈ Icc 0 τ, ∀ s ∈ Icc 0 τ, |t - s| < d →
      gap (energyPath u T h.energy_domains t) (energyPath u T h.energy_domains s) < ε := by
  have hr : 0 < Real.sqrt 2 := by positivity
  obtain ⟨d, hd, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (uniformContinuousOn_energyPath_Icc h hτ) _ (div_pos hε hr)
  refine ⟨d, hd, fun t ht s hs hts => (gap_metric_bounds _ _).2.trans_lt ?_⟩
  rw [mul_comm]
  exact (lt_div_iff₀ hr).mp (hu t ht s hs (by rw [Real.dist_eq]; exact hts))

/-- A graph-domain input has an absolutely continuous representative.
The length of its spectral half derivative is its spatial gradient norm. -/
theorem gradient_of_half_power {a b : H} (h : Power (1 / 2) a b) :
    ∃ f : ℝ → ℝ, AbsolutelyContinuousOnInterval f 0 π ∧ f 0 = 0 ∧ f π = 0 ∧
      MemLp (deriv f) 2 stringMeasure ∧ a =ᵐ[stringMeasure] f ∧
      strain f = ‖b‖ ^ 2 ∧ ∀ n, freq n * coeff f n = sineBasis.repr b n := by
  have hi : InDomain (1 / 2) a := by
    rw [inDomain_iff_power (Lp.memLp a), Lp.toLp_coeFn]
    exact ⟨b, h, fun _ h' => h'.singleValued h⟩
  obtain ⟨f, hf, h₀, hπ, hd, he⟩ := inDomain_half_iff_ac.mp hi
  have hm := memLp_of_ac hf
  have hh : Power (1 / 2) (hm.toLp f) b := by
    rw [show hm.toLp f = a from Lp.ext (hm.coeFn_toLp.trans he.symm)]
    exact h
  refine ⟨f, hf, h₀, hπ, hd, he, ?_, fun n => ?_⟩
  · have hdom : InDomain (1 / 2) f := inDomain_half_iff_ac.mpr
      ⟨f, hf, h₀, hπ, hd, Filter.EventuallyEq.rfl⟩
    rw [strain_eq_normSq_of_ac hf h₀ hπ hd, normSq_eq_norm_sq hdom,
      (applyPower_spec hdom).singleValued hh]
  · exact (mode_half f n).symm.trans ((power_iff_repr hm).mp hh n).symm

/-- Every point of the sequence space has the physical displacement and
velocity required by the energy formulation, with the same numerical energy. -/
theorem exists_physical_pair (z : X) :
    ∃ f g : ℝ → ℝ, AbsolutelyContinuousOnInterval f 0 π ∧ f 0 = 0 ∧ f π = 0 ∧
      MemLp (deriv f) 2 stringMeasure ∧ MemLp g 2 stringMeasure ∧
      (∀ n, freq n * coeff f n = z.1 n ∧ coeff g n = z.2 n) ∧
      sq z = strain f + (∫ x in Ioo 0 π, g x ^ 2) ∧
      energy z = strain f + (∫ x in Ioo 0 π, g x ^ 2) + strain f ^ 2 / 2 := by
  obtain ⟨p, rfl⟩ := coordinates.surjective z
  obtain ⟨f, hf, h₀, hπ, hd, _, hstrain, hcoeff⟩ := gradient_of_half_power p.1.property
  refine ⟨f, p.2, hf, h₀, hπ, hd, Lp.memLp p.2,
    fun n => ⟨hcoeff n, (sineBasis_repr _ _).symm⟩, ?_⟩
  have hv : (∫ x in Ioo 0 π, p.2 x ^ 2) = ‖p.2‖ ^ 2 := by
    rw [← parseval (Lp.memLp p.2), ← (hasSum_repr_sq sineBasis p.2).tsum_eq]
    simp only [sineBasis_repr]
  rw [coordinates_apply, hv, hstrain]
  simp only [sq, energy, LinearIsometryEquiv.norm_map]
  exact ⟨trivial, by ring⟩

/-- This comparison also applies when just one state is a classical solution
and the other one is a terminal state of finite energy. The zero cosine
mode cancels because both displacement representatives vanish at the ends. -/
theorem sq_physical_sub {z w : X} {f g F G : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 π) (hf₀ : f 0 = 0) (hfπ : f π = 0)
    (hd : MemLp (deriv f) 2 stringMeasure) (hg : MemLp g 2 stringMeasure)
    (hz : ∀ n, freq n * coeff f n = z.1 n ∧ coeff g n = z.2 n)
    (hF : AbsolutelyContinuousOnInterval F 0 π) (hF₀ : F 0 = 0) (hFπ : F π = 0)
    (hD : MemLp (deriv F) 2 stringMeasure) (hG : MemLp G 2 stringMeasure)
    (hw : ∀ n, freq n * coeff F n = w.1 n ∧ coeff G n = w.2 n) :
    sq (z - w) = (∫ x in Ioo 0 π, (deriv f x - deriv F x) ^ 2) +
      (∫ x in Ioo 0 π, (g x - G x) ^ 2) := by
  have hc (n : ℕ) : cosCoeff (deriv f - deriv F) n =
      cosCoeff (deriv f) n - cosCoeff (deriv F) n := by
    simp only [cosCoeff, Pi.sub_apply, sub_mul]
    exact integral_sub (hd.integrable_mul (memLp_neumann n))
      (hD.integrable_mul (memLp_neumann n))
  have h₀ : cosCoeff (deriv f - deriv F) 0 = 0 := by
    rw [hc, cosCoeff_zero, cosCoeff_zero, hf.integral_deriv_eq_sub,
      hF.integral_deriv_eq_sub, hf₀, hfπ, hF₀, hFπ, sub_self]
  rw [sq, EnergySeq.norm_sq, EnergySeq.norm_sq]
  congr 1
  · apply HasSum.tsum_eq
    have ha := (hasSum_nat_add_iff' 1).mpr (hasSum_sq_cosCoeff (hd.sub hD))
    simp only [Finset.sum_range_one, h₀, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero] at ha
    refine ha.congr_fun fun n => ?_
    rw [hc, cosCoeff_deriv_of_ac hf hf₀ hfπ, cosCoeff_deriv_of_ac hF hF₀ hFπ,
      mode_half, mode_half, (hz n).1, (hw n).1]
    rfl
  · apply HasSum.tsum_eq
    refine (hasSum_sq_coeff (hg.sub hG)).congr_fun fun n => ?_
    have hv : coeff (g - G) n = coeff g n - coeff G n := by
      simp only [coeff, Pi.sub_apply, sub_mul]
      exact integral_sub (hg.integrable_mul (memLp_sine n)) (hG.integrable_mul (memLp_sine n))
    rw [hv, (hz n).2, (hw n).2]
    rfl

end Kirchhoff.Second

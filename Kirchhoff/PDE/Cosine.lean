module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Kirchhoff.PDE.Parseval
public import Kirchhoff.PDE.Power
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section

/-!
# The half-power and full Dirichlet domains of the string

The Neumann cosine system includes a normalized constant. Completeness follows
by taking the primitive of a function orthogonal to the system and using sine
completeness. The same argument identifies the spectral half-power domain with
the space of absolutely continuous Dirichlet representatives on the interval
having square-integrable derivative. A final Green formula identifies the full
operator with the negative of the second derivative with Dirichlet boundary data.
-/

noncomputable section

namespace Kirchhoff

open MeasureTheory Set
open scoped Real RealInnerProductSpace Topology

/-- The cosine system with its normalized constant restored at index zero. -/
def neumann : ℕ → ℝ → ℝ
  | 0 => fun _ => (√π)⁻¹
  | n + 1 => cosine n

/-- Real cosine coefficients. Positive frequencies have index `n + 1`. -/
def cosCoeff (g : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x in Ioo 0 π, g x * neumann n x

theorem cosCoeff_zero (g : ℝ → ℝ) :
    cosCoeff g 0 = (∫ x in (0 : ℝ)..π, g x) * (√π)⁻¹ := by
  rw [cosCoeff, neumann, integral_mul_const, intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_Ioc_eq_integral_Ioo]

theorem cosCoeff_zero_iff (g : ℝ → ℝ) :
    cosCoeff g 0 = 0 ↔ (∫ x in (0 : ℝ)..π, g x) = 0 := by
  rw [cosCoeff_zero, mul_eq_zero, or_iff_left (by positivity)]

theorem memLp_neumann (n : ℕ) : MemLp (neumann n) 2 stringMeasure := by
  cases n with
  | zero => exact memLp_const _
  | succ n => exact memLp_cosine n

theorem integral_neumann_mul_neumann (m n : ℕ) :
    (∫ x in Ioo 0 π, neumann m x * neumann n x) = if m = n then 1 else 0 := by
  cases m <;> cases n
  · rw [neumann, setIntegral_const, measureReal_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul, ite_eq_left rfl,
      ← sq, inv_pow, Real.sq_sqrt Real.pi_pos.le, mul_inv_cancel₀ Real.pi_ne_zero]
  · simp [neumann, integral_const_mul, integral_cosine]
  · simp [neumann, integral_mul_const, integral_cosine]
  · simp [neumann, integral_cosine_mul_cosine]

variable {f g : ℝ → ℝ}

theorem memLp_of_ac (hf : AbsolutelyContinuousOnInterval f 0 π) :
    MemLp f 2 stringMeasure := by
  have hs : Ioo 0 π ⊆ uIcc (0 : ℝ) π := by
    rw [uIcc_of_le Real.pi_pos.le]
    exact Ioo_subset_Icc_self
  obtain ⟨C, hC⟩ := hf.exists_bound
  apply MemLp.of_bound ((hf.continuousOn.mono hs).aestronglyMeasurable measurableSet_Ioo) C
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x (hs hx)

/-- The positive cosine modes of the derivative of a Dirichlet representative. -/
theorem cosCoeff_deriv_of_ac (hf : AbsolutelyContinuousOnInterval f 0 π)
    (h₀ : f 0 = 0) (hπ : f π = 0) (n : ℕ) :
    cosCoeff (deriv f) (n + 1) = mode (1 / 2) f n := by
  have hc : AbsolutelyContinuousOnInterval (cosine n) 0 π :=
    (contDiff_cosine n (k := 1)).contDiffOn.absolutelyContinuousOnInterval
  have h := hf.integral_mul_deriv_eq_deriv_mul hc
  simp only [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
    h₀, hπ, zero_mul, sub_zero, zero_sub, deriv_cosine, mul_neg, integral_neg,
    neg_inj] at h
  rw [cosCoeff, neumann, mode_half, coeff, ← h, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_left_comm _ _ _)

section Primitive

private theorem intervalIntegrable_of_memLp (hg : MemLp g 2 stringMeasure) :
    IntervalIntegrable g volume 0 π := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le, IntegrableOn,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact hg.integrable (by norm_num)

theorem primitive_ac (hg : MemLp g 2 stringMeasure) :
    AbsolutelyContinuousOnInterval (fun x => ∫ y in (0 : ℝ)..x, g y) 0 π :=
  (intervalIntegrable_of_memLp hg).absolutelyContinuousOnInterval_intervalIntegral (by simp)

theorem primitive_deriv_ae (hg : MemLp g 2 stringMeasure) :
    deriv (fun x => ∫ y in (0 : ℝ)..x, g y) =ᵐ[stringMeasure] g := by
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [(intervalIntegrable_of_memLp hg).ae_hasDerivAt_integral] with x h hx
  exact (h (by rw [uIcc_of_le Real.pi_pos.le]; exact Ioo_subset_Icc_self hx) 0 (by simp)).deriv

theorem cosCoeff_primitive (hg : MemLp g 2 stringMeasure)
    (hm : (∫ y in (0 : ℝ)..π, g y) = 0)
    (he : f =ᵐ[stringMeasure] (fun x => ∫ y in (0 : ℝ)..x, g y)) (n : ℕ) :
    cosCoeff g (n + 1) = mode (1 / 2) f n := by
  refine Eq.trans ?_ ((cosCoeff_deriv_of_ac (primitive_ac hg)
    intervalIntegral.integral_same hm n).trans ?_)
  · exact integral_congr_ae ((primitive_deriv_ae hg).symm.fun_mul Filter.EventuallyEq.rfl)
  · rw [mode_half, mode_half]
    exact congrArg (freq n * ·) (integral_congr_ae (he.symm.fun_mul Filter.EventuallyEq.rfl))

/-- If all cosine coefficients vanish, the primitive has both endpoints zero
and every sine coefficient zero. Its derivative therefore vanishes almost everywhere. -/
theorem cosCoeff_complete (hg : MemLp g 2 stringMeasure) (h : ∀ n, cosCoeff g n = 0) :
    g =ᵐ[stringMeasure] 0 := by
  let F := fun x => ∫ y in (0 : ℝ)..x, g y
  have hac : AbsolutelyContinuousOnInterval F 0 π := primitive_ac hg
  have hF : F =ᵐ[stringMeasure] 0 := by
    apply coeff_complete (memLp_of_ac hac)
    intro n
    have hz := (cosCoeff_primitive (f := F) hg ((cosCoeff_zero_iff g).mp (h 0))
      Filter.EventuallyEq.rfl n).symm.trans (h (n + 1))
    rw [mode_half] at hz
    exact (mul_eq_zero.mp hz).resolve_left (freq_ne_zero n)
  have hc : ContinuousOn F (Ioo 0 π) := hac.continuousOn.mono (by
    rw [uIcc_of_le Real.pi_pos.le]
    exact Ioo_subset_Icc_self)
  have he := Measure.eqOn_Ioo_of_ae_eq volume hF hc continuousOn_const
  refine (primitive_deriv_ae hg).symm.trans ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have he' : F =ᶠ[𝓝 x] 0 :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun _ hy => he hy
  exact he'.deriv_eq.trans (hasDerivAt_const x (0 : ℝ)).deriv

end Primitive

/-- The normalized cosines as real L² vectors, starting with the constant. -/
def neumannLp (n : ℕ) : Lp ℝ 2 stringMeasure := (memLp_neumann n).toLp (neumann n)

theorem neumannLp_ae (n : ℕ) : neumannLp n =ᵐ[stringMeasure] neumann n :=
  (memLp_neumann n).coeFn_toLp

theorem orthonormal_neumannLp : Orthonormal ℝ neumannLp := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [L2.inner_def, ← integral_neumann_mul_neumann m n]
  apply integral_congr_ae
  filter_upwards [neumannLp_ae m, neumannLp_ae n] with x hx hy
  rw [Real.inner_apply, hx, hy]

theorem inner_neumannLp (g : Lp ℝ 2 stringMeasure) (n : ℕ) :
    ⟪neumannLp n, g⟫ = cosCoeff g n := by
  rw [L2.inner_def, cosCoeff]
  apply integral_congr_ae
  filter_upwards [neumannLp_ae n] with x hx
  rw [Real.inner_apply, hx, mul_comm]

theorem neumann_orthogonal_eq_bot :
    (Submodule.span ℝ (range neumannLp))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  change g = 0
  apply Lp.ext
  refine Filter.EventuallyEq.trans (cosCoeff_complete (Lp.memLp g) ?_) (Lp.coeFn_zero ℝ _ _).symm
  intro n
  rw [← inner_neumannLp]
  exact (Submodule.mem_orthogonal _ _).mp hg _ (Submodule.subset_span (mem_range_self n))

/-- The normalized real cosine basis. -/
def cosineBasis : HilbertBasis ℕ ℝ (Lp ℝ 2 stringMeasure) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_neumannLp neumann_orthogonal_eq_bot

@[simp] theorem coe_cosineBasis : ⇑cosineBasis = neumannLp :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

theorem cosineBasis_repr (g : Lp ℝ 2 stringMeasure) (n : ℕ) :
    cosineBasis.repr g n = cosCoeff g n := by
  rw [HilbertBasis.repr_apply_apply, coe_cosineBasis, inner_neumannLp]

theorem cosineBasis_repr_toLp (hg : MemLp g 2 stringMeasure) (n : ℕ) :
    cosineBasis.repr (hg.toLp g) n = cosCoeff g n := by
  rw [cosineBasis_repr, cosCoeff, cosCoeff]
  exact integral_congr_ae (hg.coeFn_toLp.mul Filter.EventuallyEq.rfl)

theorem hasSum_sq_cosCoeff (hg : MemLp g 2 stringMeasure) :
    HasSum (fun n => cosCoeff g n ^ 2) (∫ x in Ioo 0 π, g x ^ 2) := by
  have hi : ⟪hg.toLp g, hg.toLp g⟫ = ∫ x in Ioo 0 π, g x ^ 2 := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [Real.inner_apply, hx, sq]
  rw [← hi]
  refine (cosineBasis.hasSum_inner_mul_inner _ _).congr_fun fun n => ?_
  rw [real_inner_comm (cosineBasis n) (hg.toLp g), ← HilbertBasis.repr_apply_apply,
    cosineBasis_repr_toLp hg, sq]

theorem cosine_parseval (hg : MemLp g 2 stringMeasure) :
    (∑' n, cosCoeff g n ^ 2) = ∫ x in Ioo 0 π, g x ^ 2 :=
  (hasSum_sq_cosCoeff hg).tsum_eq

theorem exists_cosCoeff {a : ℕ → ℝ} (ha : Summable (fun n => a n ^ 2)) :
    ∃ g : ℝ → ℝ, MemLp g 2 stringMeasure ∧ ∀ n, cosCoeff g n = a n := by
  let y : EnergySeq := ⟨a, mem_energySeq_iff.mpr ha⟩
  let x := cosineBasis.repr.symm y
  refine ⟨x, Lp.memLp x, fun n => ?_⟩
  rw [← cosineBasis_repr, show cosineBasis.repr x = y from cosineBasis.repr.apply_symm_apply y]
  rfl

/-- Sine coefficients determine L² representatives up to almost-everywhere equality. -/
theorem ae_eq_of_coeff_eq (hf : MemLp f 2 stringMeasure) (hg : MemLp g 2 stringMeasure)
    (h : ∀ n, coeff f n = coeff g n) : f =ᵐ[stringMeasure] g := by
  have eq : hf.toLp f = hg.toLp g := by
    apply sineBasis.repr.injective
    apply lp.ext
    funext n
    rw [sineBasis_repr_toLp, sineBasis_repr_toLp, h]
  have e := hf.coeFn_toLp
  rw [eq] at e
  exact e.symm.trans hg.coeFn_toLp

/-- Parseval for the derivative, expressed entirely in sine coordinates of its primitive. -/
theorem hasSum_half_primitive (hg : MemLp g 2 stringMeasure)
    (hm : (∫ y in (0 : ℝ)..π, g y) = 0)
    (he : f =ᵐ[stringMeasure] (fun x => ∫ y in (0 : ℝ)..x, g y)) :
    HasSum (fun n => mode (1 / 2) f n ^ 2) (∫ y in Ioo 0 π, g y ^ 2) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_sq_cosCoeff hg)
  simpa [cosCoeff_primitive hg hm he, (cosCoeff_zero_iff g).mpr hm] using h

theorem normSq_half_eq_integral (hg : MemLp g 2 stringMeasure)
    (hm : (∫ y in (0 : ℝ)..π, g y) = 0)
    (he : f =ᵐ[stringMeasure] (fun x => ∫ y in (0 : ℝ)..x, g y)) :
    normSq (1 / 2) f = ∫ y in Ioo 0 π, g y ^ 2 :=
  (hasSum_half_primitive hg hm he).tsum_eq

/-- The spectral half-power domain consists precisely of primitives of zero-mean
square-integrable functions, up to equality almost everywhere. -/
theorem inDomain_half_iff_primitive :
    InDomain (1 / 2) f ↔ ∃ g : ℝ → ℝ, MemLp g 2 stringMeasure ∧
      (∫ y in (0 : ℝ)..π, g y) = 0 ∧
      f =ᵐ[stringMeasure] (fun x => ∫ y in (0 : ℝ)..x, g y) := by
  constructor
  · rintro ⟨hf, hs⟩
    let a : ℕ → ℝ := fun n => Nat.casesOn n 0 (mode (1 / 2) f)
    have ha : Summable (fun n => a n ^ 2) := (summable_nat_add_iff 1).mp hs
    obtain ⟨g, hg, h⟩ := exists_cosCoeff ha
    have hm : (∫ y in (0 : ℝ)..π, g y) = 0 := (cosCoeff_zero_iff g).mp (h 0)
    refine ⟨g, hg, hm, ae_eq_of_coeff_eq hf (memLp_of_ac (primitive_ac hg)) ?_⟩
    intro n
    have e := (h (n + 1)).symm.trans (cosCoeff_primitive hg hm Filter.EventuallyEq.rfl n)
    change mode (1 / 2) f n = _ at e
    rw [mode_half, mode_half] at e
    exact mul_left_cancel₀ (freq_ne_zero n) e
  · rintro ⟨g, hg, hm, he⟩
    exact ⟨(memLp_of_ac (primitive_ac hg)).ae_eq he.symm, (hasSum_half_primitive hg hm he).summable⟩

/-- Taking the primitive of the derivative recovers an absolutely continuous
function that vanishes at the left endpoint. -/
theorem primitive_of_ac (hf : AbsolutelyContinuousOnInterval f 0 π) (h₀ : f 0 = 0) :
    EqOn f (fun x => ∫ y in (0 : ℝ)..x, deriv f y) (Icc 0 π) := by
  intro x hx
  have hu : x ∈ uIcc (0 : ℝ) π := (uIcc_of_le Real.pi_pos.le).symm ▸ hx
  have he := (hf.mono (uIcc_subset_uIcc_left hu)).integral_deriv_eq_sub
  simpa only [h₀, sub_zero] using he.symm

theorem strain_eq_normSq_of_ac (hf : AbsolutelyContinuousOnInterval f 0 π)
    (h₀ : f 0 = 0) (hπ : f π = 0) (hd : MemLp (deriv f) 2 stringMeasure) :
    strain f = normSq (1 / 2) f := by
  apply Eq.symm
  apply normSq_half_eq_integral hd (by rw [hf.integral_deriv_eq_sub, hπ, h₀, sub_zero])
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact primitive_of_ac hf h₀ (Ioo_subset_Icc_self hx)

/-- The one-dimensional zero-trace Sobolev space equals the spectral half domain.
The endpoint conditions apply to the absolutely continuous representative. -/
theorem inDomain_half_iff_ac :
    InDomain (1 / 2) f ↔ ∃ F : ℝ → ℝ, AbsolutelyContinuousOnInterval F 0 π ∧
      F 0 = 0 ∧ F π = 0 ∧ MemLp (deriv F) 2 stringMeasure ∧ f =ᵐ[stringMeasure] F := by
  rw [inDomain_half_iff_primitive]
  constructor
  · rintro ⟨g, hg, hm, he⟩
    exact ⟨_, primitive_ac hg, intervalIntegral.integral_same, hm,
      hg.ae_eq (primitive_deriv_ae hg).symm, he⟩
  · rintro ⟨F, hF, h₀, hπ, hd, he⟩
    refine ⟨deriv F, hd, by rw [hF.integral_deriv_eq_sub, hπ, h₀, sub_zero], he.trans ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact primitive_of_ac hF h₀ (Ioo_subset_Icc_self hx)

/-- The Poincaré inequality on this interval has constant one. This controls
the displacement term in the graph norm by the strain. -/
theorem poincare_dirichlet (hf : AbsolutelyContinuousOnInterval f 0 π)
    (h₀ : f 0 = 0) (hπ : f π = 0) (hd : MemLp (deriv f) 2 stringMeasure) :
    (∫ x in Ioo 0 π, f x ^ 2) ≤ strain f := by
  have hs : InDomain (1 / 2) f :=
    inDomain_half_iff_ac.mpr ⟨f, hf, h₀, hπ, hd, Filter.EventuallyEq.rfl⟩
  rw [strain_eq_normSq_of_ac hf h₀ hπ hd, ← parseval hs.1, normSq]
  refine (summable_sq_coeff hs.1).tsum_le_tsum ?_ hs.2
  intro n
  rw [mode_half, sq_le_sq, abs_mul, abs_of_pos (freq_pos n)]
  exact le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg n))

end Kirchhoff

namespace Kirchhoff.Dirichlet

open MeasureTheory Set
open scoped Real Topology

variable {f g h : ℝ → ℝ}

/-- A representative of the one-dimensional Dirichlet domain. The derivative
has an absolutely continuous representative on the closed interval. -/
def RegularPair (F G : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval F 0 π ∧ F 0 = 0 ∧ F π = 0 ∧
  AbsolutelyContinuousOnInterval G 0 π ∧
  ∀ x ∈ Ioo 0 π, HasDerivAt F (G x) x

theorem RegularPair.laplacian_eq (hp : RegularPair f g) {x : ℝ} (hx : x ∈ Ioo 0 π) :
    laplacian f x = -deriv g x := by
  have he : deriv f =ᶠ[𝓝 x] g :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy => (hp.2.2.2.2 y hy).deriv
  rw [laplacian, he.deriv_eq]

/-- Both derivatives in the differential expression exist almost everywhere. -/
theorem RegularPair.hasDerivAt_ae (hp : RegularPair f g) :
    ∀ᵐ x ∂stringMeasure, HasDerivAt f (g x) x ∧
      HasDerivAt (deriv f) (-(laplacian f x)) x := by
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [hp.2.2.2.1.ae_differentiableAt] with x hx hm
  have hmem : x ∈ uIcc (0 : ℝ) π := by
    rw [uIcc_of_le Real.pi_pos.le]
    exact Ioo_subset_Icc_self hm
  refine ⟨hp.2.2.2.2 x hm, ?_⟩
  rw [hp.laplacian_eq hm, neg_neg]
  apply (hx hmem).hasDerivAt.congr_of_eventuallyEq
  exact Filter.eventually_of_mem (Ioo_mem_nhds hm.1 hm.2) fun y hy => (hp.2.2.2.2 y hy).deriv

theorem RegularPair.coeff_laplacian (hp : RegularPair f g) (n : ℕ) :
    coeff (laplacian f) n = mode 1 f n := by
  obtain ⟨hf, h₀, hπ, hg, hd⟩ := hp
  have hs : AbsolutelyContinuousOnInterval (sine n) 0 π :=
    (contDiff_sine n (k := 1)).contDiffOn.absolutelyContinuousOnInterval
  have h := hg.integral_mul_deriv_eq_deriv_mul hs
  simp only [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
    sine_zero, sine_pi, mul_zero, sub_zero, zero_sub, deriv_sine] at h
  calc
    coeff (laplacian f) n = -(∫ x in Ioo 0 π, deriv g x * sine n x) := by
      rw [coeff, ← integral_neg]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      have he : RegularPair f g := ⟨hf, h₀, hπ, hg, hd⟩
      simp only [he.laplacian_eq hx, neg_mul]
    _ = freq n * cosCoeff (deriv f) (n + 1) := by
      rw [← h, cosCoeff, neumann, ← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      simp only [(hd x hx).deriv]
      rw [mul_left_comm]
    _ = mode 1 f n := by
      rw [cosCoeff_deriv_of_ac hf h₀ hπ, mode_half, mode, mul_one, Real.rpow_two, sq, mul_assoc]

/-- Derivative of the Green solution for a prescribed load. Subtracting the
primitive from its mean enforces the right Dirichlet endpoint. -/
def greenSlope (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..π, (∫ y in (0 : ℝ)..t, h y)) / π - ∫ y in (0 : ℝ)..x, h y

/-- The Dirichlet solution of the elliptic equation with load `h`. -/
def greenSolution (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, greenSlope h t

theorem greenSlope_ac (hh : MemLp h 2 stringMeasure) :
    AbsolutelyContinuousOnInterval (greenSlope h) 0 π := by
  let C := (∫ t in (0 : ℝ)..π, (∫ y in (0 : ℝ)..t, h y)) / π
  have hc : AbsolutelyContinuousOnInterval (fun _ => C) 0 π :=
    contDiffOn_const.absolutelyContinuousOnInterval
  exact hc.sub (primitive_ac hh)

theorem greenSolution_pi (hh : MemLp h 2 stringMeasure) : greenSolution h π = 0 := by
  rw [greenSolution]
  unfold greenSlope
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (primitive_ac hh).continuousOn.intervalIntegrable, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_div_cancel₀ _ Real.pi_ne_zero, sub_self]

theorem green_regular (hh : MemLp h 2 stringMeasure) :
    RegularPair (greenSolution h) (greenSlope h) := by
  have hac := greenSlope_ac hh
  refine ⟨primitive_ac (memLp_of_ac hac), intervalIntegral.integral_same,
    greenSolution_pi hh, hac, ?_⟩
  intro x hx
  have hc : ContinuousOn (greenSlope h) (Ioo 0 π) := hac.continuousOn.mono (by
    rw [uIcc_of_le Real.pi_pos.le]
    exact Ioo_subset_Icc_self)
  have hm : x ∈ uIcc (0 : ℝ) π := by
    rw [uIcc_of_le Real.pi_pos.le]
    exact Ioo_subset_Icc_self hx
  exact intervalIntegral.integral_hasDerivAt_right
    (hac.continuousOn.mono (uIcc_subset_uIcc_left hm)).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioo _ hx) (hc.continuousAt (Ioo_mem_nhds hx.1 hx.2))

theorem laplacian_green (hh : MemLp h 2 stringMeasure) :
    laplacian (greenSolution h) =ᵐ[stringMeasure] h := by
  have hi := intervalIntegrable_of_memLp hh
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [hi.ae_hasDerivAt_integral] with x hx hm
  have hc : x ∈ uIcc (0 : ℝ) π := by
    rw [uIcc_of_le Real.pi_pos.le]
    exact Ioo_subset_Icc_self hm
  have hs : HasDerivAt (greenSlope h) (-(h x)) x :=
    (hx hc 0 (by simp)).const_sub _
  rw [(green_regular hh).laplacian_eq hm, hs.deriv, neg_neg]

theorem green_coeff (hh : MemLp h 2 stringMeasure) (n : ℕ) :
    coeff h n = mode 1 (greenSolution h) n := by
  rw [← (green_regular hh).coeff_laplacian]
  exact integral_congr_ae ((laplacian_green hh).symm.fun_mul Filter.EventuallyEq.rfl)

/-- The graph of the spectral power one is exactly the graph of the
zero-endpoint differential operator with square-integrable second derivative. -/
theorem graph_iff_regular (hf : MemLp f 2 stringMeasure) (hh : MemLp h 2 stringMeasure) :
    (∀ n, coeff h n = mode 1 f n) ↔
      ∃ F G, RegularPair F G ∧ f =ᵐ[stringMeasure] F ∧ h =ᵐ[stringMeasure] laplacian F := by
  constructor
  · intro he
    refine ⟨_, _, green_regular hh, ?_, (laplacian_green hh).symm⟩
    apply ae_eq_of_coeff_eq hf (memLp_of_ac (green_regular hh).1)
    intro n
    exact mul_left_cancel₀ (Real.rpow_pos_of_pos (freq_pos n) (2 * 1)).ne'
      ((he n).symm.trans (green_coeff hh n))
  · rintro ⟨F, G, hp, hf', hh'⟩ n
    refine Eq.trans ?_ ((hp.coeff_laplacian n).trans ?_)
    · exact integral_congr_ae (hh'.fun_mul Filter.EventuallyEq.rfl)
    · exact congrArg (freq n ^ (2 * (1 : ℝ)) * ·)
        (integral_congr_ae (hf'.symm.fun_mul Filter.EventuallyEq.rfl))

/-- The interval characterization of the Dirichlet domain
`H²(0,π) ∩ H¹₀(0,π)`. No endpoint condition is imposed on the derivative. -/
theorem inDomain_one_iff_regular :
    InDomain 1 f ↔ ∃ F G, RegularPair F G ∧ f =ᵐ[stringMeasure] F ∧
      MemLp (laplacian F) 2 stringMeasure := by
  constructor
  · rintro ⟨hf, hs⟩
    obtain ⟨h, hh, he⟩ := exists_coeff hs
    obtain ⟨F, G, hp, hf', hh'⟩ := (graph_iff_regular hf hh).mp he
    exact ⟨F, G, hp, hf', hh.ae_eq hh'⟩
  · rintro ⟨F, G, hp, hf', hF⟩
    have hf := (memLp_of_ac hp.1).ae_eq hf'.symm
    have he := (graph_iff_regular hf hF).mpr ⟨F, G, hp, hf', Filter.EventuallyEq.rfl⟩
    exact ⟨hf, (summable_sq_coeff hF).congr (fun n => congrArg (· ^ 2) (he n))⟩

theorem normSq_one (hp : RegularPair f g) (h : MemLp (laplacian f) 2 stringMeasure) :
    normSq 1 f = ∫ x in Ioo 0 π, laplacian f x ^ 2 := by
  rw [normSq, ← parseval h]
  exact tsum_congr (fun n => congrArg (· ^ 2) (hp.coeff_laplacian n).symm)

end Kirchhoff.Dirichlet

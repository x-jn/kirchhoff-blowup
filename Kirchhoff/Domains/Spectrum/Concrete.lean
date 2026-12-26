module

public import Kirchhoff.Domains.Spectrum.Operator
public import Kirchhoff.Domains.Quasimode.Cover
public import Kirchhoff.Domains.Test.Energy

@[expose] public section

/-!
# The spectral hypotheses on bounded open sets

The upper coverage radius uses an interior cutoff. The lower bound on
all physical frequencies comes from Poincaré. The only use of a smooth
representative in the form identity is to identify the closed gradient
with the classical gradient on the open set.
-/

noncomputable section

namespace Kirchhoff.Domains

open MeasureTheory Filter
open scoped InnerProductSpace Gradient ContDiff

variable {d : ℕ} {Ω : Set (Space d)}

/-- Positivity in the ambient Hilbert space, expressed on the operator graph. -/
theorem dirichlet_nonnegative (ho : IsOpen Ω) :
    ∀ x y : H Ω, (x, y) ∈ (dirichletLaplacian Ω).graph → 0 ≤ ⟪y, x⟫_ℝ := by
  intro x y h
  obtain ⟨v, rfl, hv⟩ := (mem_dirichlet_graph ho).mp h
  rw [← hv v, V.energy, real_inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- The coefficient computed using the operator graph is the physical strain. -/
theorem dirichlet_inner_integral (ho : IsOpen Ω)
    {x y : H Ω} (h : (x, y) ∈ (dirichletLaplacian Ω).graph)
    {f : Space d → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (hx : (x : Space d → ℝ) =ᵐ[μ Ω] f) :
    ⟪y, x⟫_ℝ = ∫ p in Ω, ‖∇ f p‖ ^ 2 := by
  obtain ⟨v, rfl, hv⟩ := (mem_dirichlet_graph ho).mp h
  rw [← hv v]
  exact V.energy_self_integral ho v hf hx

namespace DirichletBasis

variable (B : DirichletBasis Ω)

theorem frequency_lower (hd : 0 < d) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ B.ν i := by
  obtain ⟨C, hC, h⟩ := V.poincare hd ho hb
  refine ⟨1 / C, one_div_pos.mpr hC, fun i => (div_le_iff₀ hC).mpr ?_⟩
  have hn := congrArg Real.sqrt (B.norm_sq_grad_mode i)
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (B.pos i).le] at hn
  have hp := h (B.mode i)
  rwa [B.rep, B.basis.orthonormal.1, hn, mul_comm] at hp

theorem inDomain_nonpos (hd : 0 < d) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {s : ℝ} (hs : s ≤ 0) (u : H Ω) : B.InDomain s u := by
  obtain ⟨c, hc, h⟩ := B.frequency_lower hd ho hb
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
    ((Coordinates.parseval B.basis u).summable.mul_left ((c ^ (2 * s)) ^ 2))
  intro i
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.rpow_pos_of_pos (B.pos i) _).le
      (Real.rpow_le_rpow_of_nonpos hc (h i)
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hs)) _) (sq_nonneg _)

theorem dInfinity_iff_all (hd : 0 < d) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : H Ω} : DInfinity u ↔ ∀ s : ℝ, B.InDomain s u := by
  constructor
  · intro h s
    rcases le_total 0 s with hs | hs
    · exact (B.dInfinity_iff_real ho).mp h s hs
    · exact B.inDomain_nonpos hd ho hb hs u
  · exact fun h => (B.dInfinity_iff_real ho).mpr fun s _ => h s

theorem half_integral (ho : IsOpen Ω) (v : V Ω) {f : Space d → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) (hv : (V.val v : Space d → ℝ) =ᵐ[μ Ω] f) :
    ‖B.applyPower (1/2) (V.val v)‖ ^ 2 = ∫ x in Ω, ‖∇ f x‖ ^ 2 := by
  rw [B.norm_sq_half ho, ← real_inner_self_eq_norm_sq]
  exact V.energy_self_integral ho v hf hv

end DirichletBasis

/-- A real spectral resolution and frequency coverage obtained directly
from the open, bounded, nonempty set. -/
theorem dirichlet_frequency_cover (hd : 0 < d) (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    ∃ (B : DirichletBasis Ω) (c : ℝ), 0 < c ∧ (∀ i, c ≤ B.ν i) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
        ∃ i, |B.ν i ^ 2 - r ^ 2| ≤ C * r ∧ |B.ν i - r| ≤ C := by
  let B := dirichletBasis hd ho hb
  obtain ⟨c, hc, hl⟩ := B.frequency_lower hd ho hb
  exact ⟨B, c, hc, hl, B.eigenvalue_cover hd ho hne⟩

end Kirchhoff.Domains

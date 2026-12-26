module

public import Kirchhoff.Domains.Spectrum.Basis
public import Kirchhoff.Domains.Spectrum.Coordinates

@[expose] public section

/-!
# Spectral powers of the Dirichlet operator

The multiplier is the square root frequency to power `2 * s`. Its domain
requires square summability after weighting. All identities with the
synthesis formula below are stated on that domain.
-/

noncomputable section

namespace Kirchhoff.Domains.DirichletBasis

open scoped InnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)} (B : DirichletBasis Ω)

/-- The graph of a real power in eigenfunction coordinates. -/
def IsPowerImage (s : ℝ) (u f : H Ω) : Prop :=
  ∀ i, ⟪B.basis i, f⟫_ℝ = B.ν i ^ (2 * s) * ⟪B.basis i, u⟫_ℝ

variable {s t : ℝ} {u f g : H Ω}

theorem power_coeff (h : B.InDomain s u) (i : B.ι) :
    ⟪B.basis i, B.applyPower s u⟫_ℝ = B.ν i ^ (2 * s) * ⟪B.basis i, u⟫_ℝ :=
  Coordinates.inner_tsum B.basis h i

theorem norm_sq_power (h : B.InDomain s u) :
    ‖B.applyPower s u‖ ^ 2 = ∑' i, (B.ν i ^ (2 * s) * ⟪B.basis i, u⟫_ℝ) ^ 2 :=
  Coordinates.norm_sq_tsum B.basis h

theorem isPowerImage_iff : B.IsPowerImage s u f ↔ B.InDomain s u ∧ B.applyPower s u = f := by
  constructor
  · intro hf
    have h : B.InDomain s u :=
      (Coordinates.parseval B.basis f).summable.congr fun i => congrArg (· ^ 2) (hf i)
    exact ⟨h, Coordinates.ext B.basis fun i => (B.power_coeff h i).trans (hf i).symm⟩
  · rintro ⟨h, rfl⟩
    exact B.power_coeff h

theorem inDomain_iff_exists : B.InDomain s u ↔ ∃ f, B.IsPowerImage s u f :=
  ⟨fun h => ⟨_, B.power_coeff h⟩, fun ⟨_, h⟩ => (B.isPowerImage_iff.mp h).1⟩

theorem power_zero_iff : B.IsPowerImage 0 u f ↔ u = f := by
  constructor
  · intro h
    exact Coordinates.ext B.basis fun i => by
      simpa only [mul_zero, Real.rpow_zero, one_mul] using (h i).symm
  · rintro rfl i
    rw [mul_zero, Real.rpow_zero, one_mul]

theorem inDomain_zero (u : H Ω) : B.InDomain 0 u :=
  (B.isPowerImage_iff.mp (B.power_zero_iff.mpr rfl)).1

theorem applyPower_zero (u : H Ω) : B.applyPower 0 u = u :=
  (B.isPowerImage_iff.mp (B.power_zero_iff.mpr rfl)).2

theorem inDomain_half_iff :
    B.InDomain (1 / 2) u ↔ Summable (fun i => (B.ν i * ⟪B.basis i, u⟫_ℝ) ^ 2) := by
  simp only [InDomain, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]

theorem power_one_iff :
    B.IsPowerImage 1 u f ↔ ∀ i, ⟪B.basis i, f⟫_ℝ = B.ν i ^ 2 * ⟪B.basis i, u⟫_ℝ := by
  simp only [IsPowerImage, mul_one, Real.rpow_two]

/-- Frequencies below one are covered by the unweighted Parseval sum. -/
theorem inDomain_mono (h : B.InDomain s u) (ht : 0 ≤ t) (hle : t ≤ s) : B.InDomain t u := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
    (((Coordinates.parseval B.basis u).summable).add h)
  intro i
  simp only [mul_pow]
  have hpos := (Real.rpow_pos_of_pos (B.pos i) (2 * t)).le
  rcases le_total (B.ν i) 1 with hi | hi
  · have hlow : B.ν i ^ (2 * t) ≤ 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge
        (B.pos i) hi (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht)
    exact le_add_of_le_of_nonneg
      (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hpos hlow))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  · have hhigh := Real.rpow_le_rpow_of_exponent_le hi
      (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2))
    exact le_add_of_nonneg_of_le (sq_nonneg _)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos hhigh _) (sq_nonneg _))

theorem inDomain_all_nat_iff :
    (∀ k : ℕ, B.InDomain k u) ↔ ∀ s : ℝ, 0 ≤ s → B.InDomain s u := by
  constructor
  · intro h s hs
    obtain ⟨n, hn⟩ := exists_nat_ge s
    exact B.inDomain_mono (h n) hs hn
  · exact fun h n => h _ (Nat.cast_nonneg n)

/-- Addition of exponents on the actual domain of the composition. -/
theorem power_add_iff (h : B.IsPowerImage s u f) :
    B.IsPowerImage (s + t) u g ↔ B.IsPowerImage t f g := by
  unfold IsPowerImage
  apply forall_congr'
  intro i
  rw [h i, mul_add, Real.rpow_add (B.pos i), mul_comm (B.ν i ^ (2 * s)), mul_assoc]

end Kirchhoff.Domains.DirichletBasis

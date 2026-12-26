module

public import Kirchhoff.Domains.Jets.Approximation

/-!
# Polynomial estimates in operator norm

Successive derivatives of a scalar field are obtained by differentiating
its first derivative. This gives a bound for each multilinear operator
norm from the finitely many coordinate bounds at the same order.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains.Embedding

open MeasureTheory Set
open scoped ContDiff

variable {d : ℕ} {I : Type} {A Ω : Set (Space d)} {ρ : I → ℝ} {u : I → H Ω}

/-- Insert one coordinate into the space of continuous covectors. -/
private def covector (i : Fin d) : ℝ →L[ℝ] Space d →L[ℝ] ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.proj i)

private theorem bound_succ {g : Space d → ℝ} {q : Fin d → Space d → ℝ}
    (hu : UniqueDiffOn ℝ A)
    (hg : ∀ x ∈ A, HasFDerivWithinAt g (vec (fun i => q i x)) A x)
    (hq : ∀ i, ContDiffOn ℝ ∞ (q i) A) (k : ℕ) (x : Space d) (hx : x ∈ A) :
    ‖iteratedFDerivWithin ℝ (k + 1) g A x‖ ≤
      ∑ i, ‖covector i‖ * ‖iteratedFDerivWithin ℝ k (q i) A x‖ := by
  have he : EqOn (fderivWithin ℝ g A) (fun y => ∑ i, q i y • EuclideanSpace.proj i) A :=
    fun y hy => (hg y hy).fderivWithin (hu y hy)
  have hq' (i : Fin d) : ContDiffWithinAt ℝ k (q i) A x :=
    contDiffWithinAt_infty.mp (hq i x hx) k
  rw [← norm_iteratedFDerivWithin_fderivWithin hu hx, iteratedFDerivWithin_congr he hx,
    iteratedFDerivWithin_fun_sum_apply (f := fun i y => q i y • EuclideanSpace.proj i)
      hu hx (fun i _ => (hq' i).smul_const _)]
  apply norm_sum_le_of_le
  intro i _
  rw [iteratedFDerivWithin_smul_const_apply (hq' i) hu hx]
  exact (covector i).norm_compContinuousMultilinearMap_le _

private theorem operator_estimates (hu : UniqueDiffOn ℝ A)
    {f : List (Fin d) → I → Space d → ℝ}
    (hf : ∀ w a, ∀ x ∈ A, HasFDerivWithinAt (f w a) (vec (fun i => f (i :: w) a x)) A x)
    (hb : ∀ w, ∃ C : ℝ, 0 ≤ C ∧ ∃ n : ℕ, ∀ a, ∀ x ∈ A,
      |f w a x| ≤ C * (1 + |ρ a|) ^ n) (k : ℕ) (w : List (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n : ℕ, ∀ a, ∀ x ∈ A,
      ‖iteratedFDerivWithin ℝ k (f w a) A x‖ ≤ C * (1 + |ρ a|) ^ n := by
  induction k generalizing w with
  | zero => simpa only [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] using hb w
  | succ k ih =>
    choose C hC n hn using fun i : Fin d => ih (i :: w)
    refine ⟨∑ i, ‖covector i‖ * C i, Finset.sum_nonneg (fun i _ =>
      mul_nonneg (norm_nonneg (covector i)) (hC i)), ∑ i, n i, ?_⟩
    intro a x hx
    have hs := jets_contDiffOn (fun w => f w a) (fun w => hf w a)
    refine (bound_succ (q := fun i => f (i :: w) a) hu (hf w a)
      (fun i => hs (i :: w)) k x hx).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [mul_assoc]
    have hle : n i ≤ ∑ j, n j :=
      Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) hi
    exact mul_le_mul_of_nonneg_left ((hn i a x hx).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) hle)
        (hC i))) (norm_nonneg (covector i))

/-- One choice of representatives serves every derivative order on the
closed domain. The constants and powers may depend on the order. -/
theorem JetsOn.represent (h : JetsOn ρ u univ) (hu : UniqueDiffOn ℝ (closure Ω)) :
    ∃ f : I → Space d → ℝ, (∀ a, (u a : Space d → ℝ) =ᵐ[μ Ω] f a) ∧
      (∀ a, ContDiffOn ℝ ∞ (f a) (closure Ω)) ∧
      ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ n : ℕ, ∀ a, ∀ x ∈ closure Ω,
        ‖iteratedFDerivWithin ℝ k (f a) (closure Ω) x‖ ≤ C * (1 + |ρ a|)^n := by
  obtain ⟨f, ha, hf, hb⟩ := h
  simp only [inter_univ] at hf hb
  refine ⟨f [], ?_, fun a => jets_contDiffOn (fun w => f w a) (fun w => hf w a) [],
    fun k => operator_estimates hu hf hb k []⟩
  intro a
  filter_upwards [ha a] with x hx
  exact (hx (mem_univ x)).symm

end Kirchhoff.Domains.Embedding

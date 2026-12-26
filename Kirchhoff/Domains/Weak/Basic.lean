module

public import Kirchhoff.Domains.Basic
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-!
# Coordinate differentiation on an open set

The test functions have compact support in the open set. Thus differentiating
a distribution here never differentiates the characteristic function of the
patch. Words of directions are ordered from the outermost derivative inwards.
-/

noncomputable section

namespace Kirchhoff.Domains.Weak

open TopologicalSpace
open scoped ContDiff Distributions

variable {d : ℕ} {U : Opens (Space d)} {a b : Space d → ℝ}

abbrev D (U : Opens (Space d)) := 𝓓'(U, ℝ)

/-- Distributional differentiation along a coordinate vector. -/
def der (i : Fin d) : D U →ₗ[ℝ] D U :=
  (Distribution.lineDerivCLM (Ω := U) (F := ℝ) (k := ⊤) (n := ⊤) (dir i)).toLinearMap

/-- Multiplication by a smooth scalar function, by transposition on tests. -/
def mul (a : Space d → ℝ) : D U →ₗ[ℝ] D U :=
  (Distribution.smulLeftCLM U ℝ ⊤ a).toLinearMap

def jet : List (Fin d) → D U →ₗ[ℝ] D U
  | [] => LinearMap.id
  | i :: w => (der i).comp (jet w)

@[simp] theorem jet_nil (u : D U) : jet [] u = u := rfl

theorem jet_cons (i : Fin d) (w : List (Fin d)) (u : D U) :
    jet (i :: w) u = der i (jet w u) := rfl

theorem jet_append (w w' : List (Fin d)) (u : D U) :
    jet (w ++ w') u = jet w (jet w' u) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [List.cons_append, jet_cons, ih, jet_cons]

theorem der_apply (i : Fin d) (u : D U) (φ : 𝓓(U, ℝ)) :
    der i u φ = -u (TestFunction.lineDerivCLM ℝ (dir i) φ) := rfl

theorem mul_apply (a : Space d → ℝ) (u : D U) (φ : 𝓓(U, ℝ)) :
    mul a u φ = u (TestFunction.smulLeftCLM U ℝ ⊤ a φ) := rfl

theorem test_der (i : Fin d) (φ : 𝓓(U, ℝ)) :
    ⇑(TestFunction.lineDerivCLM ℝ (dir i) φ : 𝓓(U, ℝ)) = partialD i φ := by
  funext x
  rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply, ite_eq_left le_top]
  rfl

theorem partialD_smooth (i : Fin d) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (partialD i a) :=
  (ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem partialD_twice (i j : Fin d) (ha : ContDiff ℝ ∞ a) (x : Space d) :
    partialD i (partialD j a) x = fderiv ℝ (fderiv ℝ a) x (dir i) (dir j) := by
  have h := (ha.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  unfold partialD
  rw [fderiv_clm_apply h (differentiableAt_const (dir j))]
  simp

theorem partialD_comm (i j : Fin d) (ha : ContDiff ℝ ∞ a) :
    partialD i (partialD j a) = partialD j (partialD i a) := by
  funext x
  rw [partialD_twice i j ha, partialD_twice j i ha]
  exact ha.contDiffAt.isSymmSndFDerivAt (by simp) (dir i) (dir j)

theorem der_comm (i j : Fin d) (u : D U) : der i (der j u) = der j (der i u) := by
  ext φ
  simp only [der_apply, neg_neg]
  apply congrArg u
  apply DFunLike.ext'
  rw [test_der, test_der, test_der, test_der, partialD_comm j i φ.contDiff]

theorem mul_const (c : ℝ) (u : D U) : mul (fun _ => c) u = c • u := by
  ext φ
  have h : TestFunction.smulLeftCLM U ℝ ⊤ (fun _ => c) φ = c • φ := by
    ext x
    rw [TestFunction.smulLeftCLM_apply_apply contDiff_const]
    rfl
  rw [mul_apply, h, map_smul]
  rfl

@[simp] theorem mul_one (u : D U) : mul 1 u = u :=
  (mul_const 1 u).trans (one_smul ℝ _)

@[simp] theorem mul_zero (u : D U) : mul 0 u = 0 :=
  (mul_const 0 u).trans (zero_smul ℝ _)

theorem mul_mul (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (u : D U) :
    mul a (mul b u) = mul (a * b) u := by
  rw [mul_comm a b]
  exact Distribution.smulLeftCLM_smulLeftCLM_apply hb ha u

theorem mul_add (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (u : D U) :
    mul (a + b) u = mul a u + mul b u := by
  change Distribution.smulLeftCLM U ℝ ⊤ (a + b) u = _
  rw [Distribution.smulLeftCLM_add ha hb]
  rfl

theorem mul_sub (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (u : D U) :
    mul (a - b) u = mul a u - mul b u := by
  change Distribution.smulLeftCLM U ℝ ⊤ (a - b) u = _
  rw [Distribution.smulLeftCLM_sub ha hb]
  rfl

theorem mul_neg (ha : ContDiff ℝ ∞ a) (u : D U) :
    mul (-a) u = -mul a u := by
  change Distribution.smulLeftCLM U ℝ ⊤ (-a) u = _
  rw [Distribution.smulLeftCLM_neg ha]
  rfl

theorem mul_sum {ι : Type*} (s : Finset ι) (f : ι → Space d → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (u : D U) :
    mul (∑ i ∈ s, f i) u = ∑ i ∈ s, mul (f i) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ContDiff ℝ ∞ (∑ j ∈ s, f j) := by
      simp_rw [show (∑ j ∈ s, f j) = fun x => ∑ j ∈ s, f j x from
        funext fun x => Finset.sum_apply x s f]
      exact ContDiff.sum fun j _ => hf j
    rw [Finset.sum_insert hi, Finset.sum_insert hi, mul_add (hf i) hs, ih]

/-- Product rule at the level of test functions. -/
theorem test_der_mul (i : Fin d) (ha : ContDiff ℝ ∞ a) (φ : 𝓓(U, ℝ)) :
    (TestFunction.lineDerivCLM ℝ (dir i) (TestFunction.smulLeftCLM U ℝ ⊤ a φ) : 𝓓(U, ℝ)) =
      TestFunction.smulLeftCLM U ℝ ⊤ (partialD i a) φ +
      TestFunction.smulLeftCLM U ℝ ⊤ a (TestFunction.lineDerivCLM ℝ (dir i) φ) := by
  ext x
  rw [test_der, TestFunction.smulLeftCLM_apply ha,
    show ∀ f g : 𝓓(U, ℝ), (f + g) x = f x + g x from fun _ _ => rfl,
    TestFunction.smulLeftCLM_apply_apply (partialD_smooth i ha),
    TestFunction.smulLeftCLM_apply_apply ha, test_der]
  simp only [partialD, smul_eq_mul]
  rw [fderiv_fun_mul (ha.differentiable (by simp) x)
    (φ.contDiff.differentiable (by simp) x)]
  simp [add_comm, mul_comm]

theorem der_mul (i : Fin d) (ha : ContDiff ℝ ∞ a) (u : D U) :
    der i (mul a u) = mul (partialD i a) u + mul a (der i u) := by
  ext φ
  rw [der_apply, mul_apply]
  change -u _ = mul (partialD i a) u φ + mul a (der i u) φ
  rw [mul_apply, mul_apply, der_apply, test_der_mul i ha, map_add]
  rw [neg_add, add_neg_cancel_left]

end Kirchhoff.Domains.Weak

module

public import Kirchhoff.Domains.Difference.Lift
public import Kirchhoff.Domains.Difference.Tests

/-!
# Localized tangential differences in the Dirichlet form domain

The gradient identities include the derivative of the shear, both derivatives
of the cutoff, and the signs dictated by the common denominator. Their
validity on the completed space follows by closedness at each fixed step.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains.Chart

open Filter MeasureTheory Set Difference
open scoped ContDiff Topology InnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)} {p : Space d}

private theorem ae_mul {b : Space d → ℝ} (hc : Continuous b) (hk : HasCompactSupport b)
    {u : Full d} {f : Space d → ℝ} (hu : u =ᵐ[volume] f) :
    mulOp b u =ᵐ[volume] fun x => b x * f x := by
  filter_upwards [mulOp_ae hc hk u, hu] with x hx hf
  rw [hx, hf]

private theorem ae_add {u v : Full d} {f g : Space d → ℝ}
    (hu : u =ᵐ[volume] f) (hv : v =ᵐ[volume] g) :
    (u + v : Full d) =ᵐ[volume] fun x => f x + g x :=
  (Lp.coeFn_add u v).trans (hu.add hv)

private theorem ae_sub {u v : Full d} {f g : Space d → ℝ}
    (hu : u =ᵐ[volume] f) (hv : v =ᵐ[volume] g) :
    (u - v : Full d) =ᵐ[volume] fun x => f x - g x :=
  (Lp.coeFn_sub u v).trans (hu.sub hv)

variable (c : Chart Ω p) (ho : IsOpen Ω) (k : Fin d) (h : ℝ)

def stepValue (u : V Ω) : Full d :=
  mulOp c.cutoff (c.delta k h (zeroExt ho (V.val u)))

def backValue (u : V Ω) : Full d :=
  c.deltaAdj k h (mulOp c.cutoff (zeroExt ho (V.val u)))

def stepGradient (u : V Ω) (j : Fin d) : Full d :=
  mulOp c.cutoff (c.delta k h (zeroExt ho (V.grad u j))) +
  mulOp (fun x => c.cutoff x * c.dq k j h x) (c.pull k h (zeroExt ho (V.grad u c.i))) +
  mulOp (partialD j c.cutoff) (c.delta k h (zeroExt ho (V.val u)))

def backGradient (u : V Ω) (j : Fin d) : Full d :=
  c.deltaAdj k h (mulOp c.cutoff (zeroExt ho (V.grad u j))) +
  c.deltaAdj k h (mulOp (partialD j c.cutoff) (zeroExt ho (V.val u))) -
  c.pull k (-h) (mulOp (fun x => c.cutoff x * c.dq k j h x) (zeroExt ho (V.grad u c.i)) +
    mulOp (fun x => partialD c.i c.cutoff x * c.dq k j h x) (zeroExt ho (V.val u)))

/-- The forward difference of a function vanishing on the boundary. -/
def step (u : V Ω) : V Ω :=
  liftFields ho (c.stepValue ho k h u) (c.stepGradient ho k h u)

/-- The adjoint difference includes the differentiated cutoff. -/
def back (u : V Ω) : V Ω :=
  liftFields ho (c.backValue ho k h u) (c.backGradient ho k h u)

private theorem cut_cont (j : Fin d) : Continuous (partialD j c.cutoff) :=
  ((c.smooth_cutoff.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiff_const (c := dir j))).continuous

private theorem cut_supp (j : Fin d) : HasCompactSupport (partialD j c.cutoff) :=
  c.compact_cutoff.fderiv_apply ℝ (dir j)

private theorem step_spec (hh : c.Safe k h) (u : V Ω) :
    zeroExt ho (V.val (c.step ho k h u)) = c.stepValue ho k h u ∧
    ∀ j, zeroExt ho (V.grad (c.step ho k h u) j) = c.stepGradient ho k h u j := by
  apply liftFields_spec
  · unfold stepValue delta V.val
    fun_prop
  · intro j
    unfold stepGradient delta V.val V.grad
    fun_prop
  intro φ
  refine ⟨c.stepTest hh φ, Lp.ext ?_, fun j => Lp.ext ?_⟩
  · refine ((c.stepTest hh φ).zeroExt_val ho).trans ?_
    exact (ae_mul c.smooth_cutoff.continuous c.compact_cutoff
      (c.delta_ae_of k h (φ.zeroExt_val ho))).symm
  · refine ((c.stepTest hh φ).zeroExt_grad ho j).trans ?_
    rw [funext (c.partialD_stepTest hh φ j)]
    exact (ae_add (ae_add
      (ae_mul c.smooth_cutoff.continuous c.compact_cutoff
        (c.delta_ae_of k h (φ.zeroExt_grad ho j)))
      (ae_mul (c.smooth_cutoff.continuous.mul (c.dq_continuous k j h))
        c.compact_cutoff.mul_right (c.pull_ae_of k h (φ.zeroExt_grad ho c.i))))
      (ae_mul (c.cut_cont j) (c.cut_supp j) (c.delta_ae_of k h (φ.zeroExt_val ho)))).symm

private theorem back_spec (hh : c.Safe k h) (u : V Ω) :
    zeroExt ho (V.val (c.back ho k h u)) = c.backValue ho k h u ∧
    ∀ j, zeroExt ho (V.grad (c.back ho k h u) j) = c.backGradient ho k h u j := by
  apply liftFields_spec
  · unfold backValue deltaAdj V.val
    fun_prop
  · intro j
    unfold backGradient deltaAdj V.val V.grad
    fun_prop
  intro φ
  refine ⟨c.backTest hh φ, Lp.ext ?_, fun j => Lp.ext ?_⟩
  · refine ((c.backTest hh φ).zeroExt_val ho).trans ?_
    exact (c.deltaAdj_ae_of k h
      (ae_mul c.smooth_cutoff.continuous c.compact_cutoff (φ.zeroExt_val ho))).symm
  · refine ((c.backTest hh φ).zeroExt_grad ho j).trans ?_
    rw [funext (c.partialD_backTest hh φ j)]
    exact (ae_sub (ae_add
      (c.deltaAdj_ae_of k h
        (ae_mul c.smooth_cutoff.continuous c.compact_cutoff (φ.zeroExt_grad ho j)))
      (c.deltaAdj_ae_of k h (ae_mul (c.cut_cont j) (c.cut_supp j) (φ.zeroExt_val ho))))
      (c.pull_ae_of k (-h) (ae_add
        (ae_mul (c.smooth_cutoff.continuous.mul (c.dq_continuous k j h))
          c.compact_cutoff.mul_right (φ.zeroExt_grad ho c.i))
        (ae_mul ((c.cut_cont c.i).mul (c.dq_continuous k j h))
          (c.cut_supp c.i).mul_right (φ.zeroExt_val ho))))).symm



theorem step_val {k : Fin d} (hk : k ≠ c.i) :
   ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ u : V Ω,
   zeroExt ho (V.val (c.step ho k h u)) = mulOp c.cutoff (c.delta k h (zeroExt ho (V.val u))) := by
  filter_upwards [c.eventually_safe hk] with h hh u
  exact (c.step_spec ho k h hh u).1

theorem back_val {k : Fin d} (hk : k ≠ c.i) :
   ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ u : V Ω,
   zeroExt ho (V.val (c.back ho k h u)) = c.deltaAdj k h (mulOp c.cutoff (zeroExt ho (V.val u))) := by
  filter_upwards [c.eventually_safe hk] with h hh u
  exact (c.back_spec ho k h hh u).1

theorem step_grad {k : Fin d} (hk : k ≠ c.i) :
   ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ (u : V Ω) (j : Fin d),
   zeroExt ho (V.grad (c.step ho k h u) j) =
   mulOp c.cutoff (c.delta k h (zeroExt ho (V.grad u j))) +
   mulOp (fun x => c.cutoff x * c.dq k j h x) (c.pull k h (zeroExt ho (V.grad u c.i))) +
   mulOp (partialD j c.cutoff) (c.delta k h (zeroExt ho (V.val u))) := by
  filter_upwards [c.eventually_safe hk] with h hh u
  exact (c.step_spec ho k h hh u).2

theorem back_grad {k : Fin d} (hk : k ≠ c.i) :
   ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ (u : V Ω) (j : Fin d),
   zeroExt ho (V.grad (c.back ho k h u) j) =
   c.deltaAdj k h (mulOp c.cutoff (zeroExt ho (V.grad u j))) +
   c.deltaAdj k h (mulOp (partialD j c.cutoff) (zeroExt ho (V.val u))) -
   c.pull k (-h) (mulOp (fun x => c.cutoff x * c.dq k j h x) (zeroExt ho (V.grad u c.i)) +
      mulOp (fun x => partialD c.i c.cutoff x * c.dq k j h x) (zeroExt ho (V.val u))) := by
  filter_upwards [c.eventually_safe hk] with h hh u
  exact (c.back_spec ho k h hh u).2

theorem step_adj {k : Fin d} (hk : k ≠ c.i) (u v : V Ω) :
   ∀ᶠ h in 𝓝[≠] (0 : ℝ), inner ℝ (V.val (c.step ho k h u)) (V.val v) =
   inner ℝ (V.val u) (V.val (c.back ho k h v)) := by
  filter_upwards [c.step_val ho hk, c.back_val ho hk] with h hs hb
  rw [← (zeroExt ho).inner_map_map, hs, mulOp_inner c.smooth_cutoff.continuous c.compact_cutoff,
    c.delta_inner, ← hb, (zeroExt ho).inner_map_map]

end Kirchhoff.Domains.Chart

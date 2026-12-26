module

public import Kirchhoff.Domains.Difference.Extension

/-!
# Passing a local graph identity from tests to the form domain

An input determines a scalar field and a tuple of proposed derivatives in
the full ambient Lebesgue space. If these assignments are continuous at
fixed step and represent tests for every test input, they represent a member
of the closed form domain for every input.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains.Difference

open MeasureTheory Set

variable {d : ℕ} {Ω : Set (Space d)}

/-- Restriction to the domain is a left inverse to zero extension. -/
def restrictFull (Ω : Set (Space d)) : Full d →L[ℝ] H Ω :=
  LinearMap.mkContinuous
    ({ toFun := fun u => ((Lp.memLp u).restrict Ω).toLp u
       map_add' := fun u v => by
         apply Lp.ext
         refine ((Lp.memLp (u + v)).restrict Ω).coeFn_toLp.trans ?_
         refine (Lp.coeFn_add u v).restrict.trans ?_
         refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
         exact ((Lp.memLp u).restrict Ω).coeFn_toLp.symm.add
           ((Lp.memLp v).restrict Ω).coeFn_toLp.symm
       map_smul' := fun a u => by
         apply Lp.ext
         refine ((Lp.memLp (a • u)).restrict Ω).coeFn_toLp.trans ?_
         refine (Lp.coeFn_smul a u).restrict.trans ?_
         refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
         filter_upwards [((Lp.memLp u).restrict Ω).coeFn_toLp] with x hx
         simp [hx] } : Full d →ₗ[ℝ] H Ω)
    1 (fun u => by
      change ‖((Lp.memLp u).restrict Ω).toLp u‖ ≤ 1 * ‖u‖
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_restrict_le _ _ _ _))

theorem restrictFull_ae (Ω : Set (Space d)) (u : Full d) :
    restrictFull Ω u =ᵐ[μ Ω] u :=
  ((Lp.memLp u).restrict Ω).coeFn_toLp

@[simp] theorem restrictFull_zeroExt (ho : IsOpen Ω) (u : H Ω) :
    restrictFull Ω (zeroExt ho u) = u :=
  Lp.ext ((restrictFull_ae _ _).trans (zeroExt_restrict _ _))

abbrev FullGraph (d : ℕ) := WithLp 2 (Full d × PiLp 2 (fun _ : Fin d => Full d))

def fields (f : Full d) (g : Fin d → Full d) : FullGraph d :=
  WithLp.toLp 2 (f, WithLp.toLp 2 g)

def embed (ho : IsOpen Ω) (u : V Ω) : FullGraph d :=
  fields (zeroExt ho (V.val u)) (fun i => zeroExt ho (V.grad u i))

theorem isometry_embed (ho : IsOpen Ω) : Isometry (embed ho) := by
  apply Isometry.of_dist_eq
  intro u v
  change dist (embed ho u) (embed ho v) = dist (u : Pair Ω) (v : Pair Ω)
  rw [WithLp.prod_dist_eq_of_L2, WithLp.prod_dist_eq_of_L2,
    PiLp.dist_sq_eq_of_L2, PiLp.dist_sq_eq_of_L2]
  change √(dist (zeroExt ho (V.val u)) (zeroExt ho (V.val v)) ^ 2 +
    ∑ i, dist (zeroExt ho (V.grad u i)) (zeroExt ho (V.grad v i)) ^ 2) =
    √(dist (V.val u) (V.val v) ^ 2 + ∑ i, dist (V.grad u i) (V.grad v i) ^ 2)
  simp only [(zeroExt ho).isometry.dist_eq]

/-- Recover the unique element on the range of the graph embedding.
Only parameters for which membership is proved are used below. -/
def liftFields (ho : IsOpen Ω) (f : Full d) (g : Fin d → Full d) : V Ω :=
  Function.invFun (embed ho) (fields f g)

theorem liftFields_spec (ho : IsOpen Ω) (f : V Ω → Full d) (g : V Ω → Fin d → Full d)
    (hf : Continuous f) (hg : ∀ i, Continuous (fun u => g u i))
    (ht : ∀ φ : Test Ω, ∃ ψ : Test Ω,
      zeroExt ho ψ.val = f φ.toV ∧ ∀ i, zeroExt ho (ψ.grad i) = g φ.toV i)
    (u : V Ω) :
    zeroExt ho (V.val (liftFields ho (f u) (g u))) = f u ∧
    ∀ i, zeroExt ho (V.grad (liftFields ho (f u) (g u)) i) = g u i := by
  have hc : Continuous (fun v => fields (f v) (g v)) :=
    (WithLp.prod_continuous_toLp 2 _ _).comp
      (hf.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi hg)))
  have hm : fields (f u) (g u) ∈ range (embed ho) := by
    refine (Test.denseRange_toV Ω).induction_on
      (p := fun v => fields (f v) (g v) ∈ range (embed ho)) u
      ((isometry_embed ho).isClosedEmbedding.isClosed_range.preimage hc) ?_
    intro φ
    obtain ⟨ψ, hψ, hψ'⟩ := ht φ
    exact ⟨ψ.toV, congrArg₂ fields hψ (funext hψ')⟩
  have he : embed ho (liftFields ho (f u) (g u)) = fields (f u) (g u) :=
    Function.invFun_eq hm
  exact ⟨congrArg (fun z : FullGraph d => z.fst) he,
    fun i => congrArg (fun z : FullGraph d => z.snd i) he⟩

end Kirchhoff.Domains.Difference

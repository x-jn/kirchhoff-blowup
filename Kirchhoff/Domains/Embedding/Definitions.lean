module

public import Kirchhoff.Domains.Basic

/-!
# Local averaging in an inward cone

A fixed compactly supported kernel is rescaled by the distance parameter
`s`. Its supports fit in the open set even when the center is perturbed by
an amount proportional to `s`. This permits estimates on straight segments
joining nearby points of a nonconvex closed domain.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains.Embedding

open MeasureTheory Set
open scoped ContDiff

variable {d : ℕ} {Ω : Set (Space d)}

/-- A real smooth compactly supported kernel. -/
structure Kernel (d : ℕ) where
  f : Space d → ℝ
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

/-- Differentiating in the averaging scale inserts a coordinate. -/
def Kernel.weight (φ : Kernel d) (i : Fin d) : Kernel d where
  f y := y i * φ.f y
  smooth := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.mul φ.smooth
  compact := φ.compact.mul_left (f := fun y : Space d => y i)

theorem Kernel.weight_support (φ : Kernel d) (i : Fin d) :
    tsupport (φ.weight i).f ⊆ tsupport φ.f :=
  tsupport_mul_subset_right (f := fun y : Space d => y i)

/-- Smooth averages of a real Lebesgue class on the open domain. -/
def Kernel.avg (φ : Kernel d) (u : H Ω) (s : ℝ) (x : Space d) : ℝ :=
  ∫ y, ((s ^ d)⁻¹ * φ.f (s⁻¹ • (y - x))) * u y ∂μ Ω

/-- A covector with specified coordinate components. -/
def vec (v : Fin d → ℝ) : Space d →L[ℝ] ℝ :=
  ∑ i, v i • EuclideanSpace.proj i

def Admissible (U : Set (Space d)) (φ : Kernel d) (s : ℝ) (z : Space d) : Prop :=
  ∀ w ∈ tsupport φ.f, z + s • w ∈ U

/-- Centers within distance `δ * s` of the patch. -/
def Tube (A : Set (Space d)) (δ s : ℝ) (z : Space d) : Prop :=
  ∃ x ∈ A, ‖z - x‖ ≤ δ * s

/-- A normalized averaging kernel pointing into the open set along a patch. -/
structure Cone (U A : Set (Space d)) where
  δ : ℝ
  pos : 0 < δ
  φ : Kernel d
  mass : (∫ w, φ.f w) = 1
  fits : ∀ {s : ℝ}, s ∈ Ioc 0 1 → ∀ {z}, Tube A δ s z → Admissible U φ s z

variable {I : Type}

/-- Smooth coordinate jets on the closure of the domain, localized in an
open set. The polynomial estimates hold uniformly on this patch. -/
def JetsOn (ρ : I → ℝ) (u : I → H Ω) (U : Set (Space d)) : Prop :=
  ∃ f : List (Fin d) → I → Space d → ℝ,
    (∀ a, ∀ᵐ x ∂μ Ω, x ∈ U → f [] a x = u a x) ∧
    (∀ w a, ∀ x ∈ closure Ω ∩ U,
      HasFDerivWithinAt (f w a) (vec (fun i => f (i :: w) a x)) (closure Ω ∩ U) x) ∧
    ∀ w, ∃ C : ℝ, 0 ≤ C ∧ ∃ n : ℕ, ∀ a, ∀ x ∈ closure Ω ∩ U,
      |f w a x| ≤ C * (1 + |ρ a|) ^ n

end Kirchhoff.Domains.Embedding

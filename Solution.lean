module

public import Kirchhoff

/-!
# The unforced Kirchhoff equation on the string and on smooth bounded domains

The library contains all proofs. The interval construction and the
spectral theorem share the finite matching argument. The geometric
result constructs the Dirichlet spectrum and the smooth representatives
before comparing with arbitrary smooth competing solutions.
-/

example : Kirchhoff.ClassicalBlowup := Kirchhoff.classical_blowup
example : Kirchhoff.StrengthenedBlowup (1/2000) (1001/2000) := Kirchhoff.strengthened_blowup

open Kirchhoff.Second

example : ApproximationAndObstruction := Kirchhoff.approximation_and_obstruction
example : Separation ∧ Nonuniform ∧ NoHolder := Kirchhoff.two_mode_separation

open Kirchhoff in
example {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (A : E →ₗ.[ℝ] E) (hA : IsSelfAdjoint A) (hpos : RealModes.Hilbert.Positive A)
    (b : ι → E) (ν : ι → ℝ) (hon : Orthonormal ℝ b)
    (heig : ∀ i, 0 < ν i ∧ (b i, ν i ^ 2 • b i) ∈ A.graph)
    (cover : ∃ C > 0, ∃ r₀ > 0, ∀ r : ℝ, r₀ ≤ r → ∃ i, |ν i - r| ≤ C) :
    RealModes.Hilbert.Blowup A :=
  spectral_blowup A hA hpos b ν hon heig cover

open Kirchhoff.Domains in
example {d : ℕ} {Ω : Set (Space d)}
    (hd : 0 < d) (hne : Ω.Nonempty) (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hreg : RegularBoundary Ω) : Blowup Ω :=
  Kirchhoff.domain_blowup hd hne ho hb hreg

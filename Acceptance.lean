module

import Kirchhoff

/-! Independent checks at the public import boundary. -/

example : Kirchhoff.ClassicalBlowup := Kirchhoff.classical_blowup
example : Kirchhoff.StrengthenedBlowup (1/2000) (1001/2000) := Kirchhoff.strengthened_blowup
example : Kirchhoff.Dirichlet.PhysicalBlowup := Kirchhoff.physical_blowup
example : Kirchhoff.BoundedLawBlowup := Kirchhoff.bounded_law_blowup

#check Kirchhoff.ClassicalBlowup
#print Kirchhoff.ClassicalBlowup
#print Kirchhoff.SmoothSolution
#check Kirchhoff.classical_blowup
#print Kirchhoff.classical_blowup
#print axioms Kirchhoff.classical_blowup

#check Kirchhoff.strengthened_blowup
#print Kirchhoff.strengthened_blowup
#print axioms Kirchhoff.strengthened_blowup

#check Kirchhoff.physical_blowup
#print Kirchhoff.physical_blowup
#print axioms Kirchhoff.physical_blowup

#check Kirchhoff.bounded_law_blowup
#print Kirchhoff.bounded_law_blowup
#print axioms Kirchhoff.bounded_law_blowup
#check Kirchhoff.boundedLaw_without_blowup
#print axioms Kirchhoff.boundedLaw_without_blowup

#check Kirchhoff.Certificate.allRows
#print axioms Kirchhoff.Certificate.allRows
#print axioms Kirchhoff.Certificate.certified_section
#print axioms Kirchhoff.Certificate.certified_windows
#print axioms Kirchhoff.Certificate.certified_contraction
#check Kirchhoff.Slow.Chain.Pattern.certified_connections
#print axioms Kirchhoff.Slow.Chain.Pattern.certified_connections

open Kirchhoff.Second

example : ApproximationAndObstruction := Kirchhoff.approximation_and_obstruction
example : Separation ∧ Nonuniform ∧ NoHolder := Kirchhoff.two_mode_separation
example : Separation := Kirchhoff.two_mode_separation.1
example : Nonuniform := Kirchhoff.two_mode_separation.2.1
example : NoHolder := Kirchhoff.two_mode_separation.2.2

#print Kirchhoff.StrengthenedBlowup
#print Kirchhoff.SmoothTrace
#print Kirchhoff.Second.X
#print Kirchhoff.Second.sq
#print Kirchhoff.Second.gap
#print Kirchhoff.Second.energy
#print Kirchhoff.Second.FiniteData
#print Kirchhoff.Second.Equation
#print Kirchhoff.Second.Weak
#print Kirchhoff.Second.Global
#print Kirchhoff.Second.Physical
#print Kirchhoff.Second.Variational
#print Kirchhoff.Second.HilbertWeak
#print Kirchhoff.Second.truncSeq
#print Kirchhoff.Second.trunc
#print Kirchhoff.Second.weight
#print Kirchhoff.Second.AllOrders
#print Kirchhoff.Second.SampleLimit
#print Kirchhoff.Second.Samples
#print Kirchhoff.Second.FiniteApproximation
#print Kirchhoff.Second.GlobalWeak
#print Kirchhoff.Second.Obstruction
#print Kirchhoff.Second.ApproximationAndObstruction
#print Kirchhoff.Second.Two
#print Kirchhoff.Second.weakGap
#print Kirchhoff.Second.Separation
#print Kirchhoff.Second.Nonuniform
#print Kirchhoff.Second.NoHolder

#check Kirchhoff.approximation_and_obstruction
#print Kirchhoff.approximation_and_obstruction
#print axioms Kirchhoff.approximation_and_obstruction
#check Kirchhoff.two_mode_separation
#print Kirchhoff.two_mode_separation
#print axioms Kirchhoff.two_mode_separation
#print axioms Kirchhoff.Second.weak_iff_variational
#print axioms Kirchhoff.Second.weak_iff_hilbertWeak
#print axioms Kirchhoff.Second.Global.hilbertWeak
#print axioms Kirchhoff.Second.Obstruction.increase_hilbert
#print axioms Kirchhoff.Second.Global.unique_weak
#print axioms Kirchhoff.Second.Global.smooth
#print axioms Kirchhoff.Second.Regular.relative_integral
#print axioms Kirchhoff.Second.Regular.stability
#print axioms Kirchhoff.Second.graph_sq_bounds
#print axioms Kirchhoff.Second.finite_approximation
#print axioms Kirchhoff.Second.obstruction
#print axioms Kirchhoff.Second.separated
#print axioms Kirchhoff.Second.Separation.nonuniform
#print axioms Kirchhoff.Second.Separation.noHolder

/-! The spectral theorem and the classical theorem on Euclidean domains. -/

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

#check @Kirchhoff.RealModes.modal_blowup
#check @Kirchhoff.spectral_blowup
#check @Kirchhoff.dirichlet_spectral_blowup
#check @Kirchhoff.domain_blowup
#print Kirchhoff.RealModes.RateBounds
#print Kirchhoff.RealModes.Hilbert.Positive
#print Kirchhoff.RealModes.Hilbert.Solution
#print Kirchhoff.RealModes.Hilbert.lifespans
#print Kirchhoff.RealModes.Hilbert.SmoothVector
#print Kirchhoff.RealModes.Hilbert.generator
#print Kirchhoff.RealModes.Hilbert.powerGraph
#print Kirchhoff.RealModes.Hilbert.HasPower
#print Kirchhoff.RealModes.Hilbert.Powers
#print Kirchhoff.RealModes.Hilbert.doubled
#print Kirchhoff.RealModes.Hilbert.higher
#print Kirchhoff.RealModes.Hilbert.Profile
#print Kirchhoff.RealModes.Hilbert.Blowup
#print Kirchhoff.Domains.Space
#print Kirchhoff.Domains.RegularBoundary
#print Kirchhoff.Domains.μ
#print Kirchhoff.Domains.H
#print Kirchhoff.Domains.Test
#print Kirchhoff.Domains.testGraph
#print Kirchhoff.Domains.V
#print Kirchhoff.Domains.V.energy
#print Kirchhoff.Domains.IsDirichletImage
#print Kirchhoff.Domains.DirichletIterate
#print Kirchhoff.Domains.DInfinity
#print Kirchhoff.Domains.dirichletLaplacian
#print Kirchhoff.Domains.DirichletBasis
#print Kirchhoff.Domains.DirichletBasis.InDomain
#print Kirchhoff.Domains.DirichletBasis.applyPower
#print Kirchhoff.Domains.partialD
#print Kirchhoff.Domains.negLap
#print Kirchhoff.Domains.strain
#print Kirchhoff.Domains.doubledEnergy
#print Kirchhoff.Domains.SmoothSolution
#print Kirchhoff.Domains.lifespans
#print Kirchhoff.Domains.Represents
#print Kirchhoff.Domains.SmoothData
#print Kirchhoff.Domains.higher
#print Kirchhoff.Domains.Profile
#print Kirchhoff.Domains.Blowup
#print axioms Kirchhoff.RealModes.modal_blowup
#print axioms Kirchhoff.RealModes.Hilbert.HasPower.agrees
#print axioms Kirchhoff.RealModes.Hilbert.HasPower.unique
#print axioms Kirchhoff.RealModes.Hilbert.HasPower.half
#print axioms Kirchhoff.RealModes.Hilbert.Profile.strain
#print axioms Kirchhoff.RealModes.Hilbert.supported
#print axioms Kirchhoff.spectral_blowup
#print axioms Kirchhoff.Domains.smoothBounded_iff_regular
#print axioms Kirchhoff.Domains.dirichlet_selfAdjoint
#print axioms Kirchhoff.Domains.dirichlet_positive
#print axioms Kirchhoff.Domains.dirichlet_resolvent_compact
#print axioms Kirchhoff.Domains.dirichlet_frequency_cover
#print axioms Kirchhoff.Domains.DirichletBasis.half_integral
#print axioms Kirchhoff.Domains.DirichletBasis.applyPower_congr
#print axioms Kirchhoff.Domains.DirichletBasis.exists_regular
#print axioms Kirchhoff.Domains.DirichletBasis.Regular.solution
#print axioms Kirchhoff.Domains.SmoothSolution.closedCylinder
#print axioms Kirchhoff.Domains.SmoothSolution.maximal
#print axioms Kirchhoff.dirichlet_spectral_blowup
#print axioms Kirchhoff.domain_blowup

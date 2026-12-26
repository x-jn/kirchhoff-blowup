module
public import Kirchhoff.RealModes.Grid
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace Kirchhoff.RealModes
open Set Filter
open scoped Topology

def Moment (ν : ℕ → ℝ) (σ : ℝ) (x v : ℕ → ℝ) : ℝ :=
  ∑' n, (ν n) ^ (4 * σ) * (x n ^ 2 + v n ^ 2)

structure Orbit (ν : ℕ → ℝ) where
  T : ℝ
  x : ℝ → ℕ → ℝ
  v : ℝ → ℕ → ℝ
  p : ℕ → ℝ
  q : ℕ → ℝ
  pos : 0 < T
  bounds : ∃ c > 0, ∃ C > 0, ∀ n, c * freq n ≤ ν n ∧ ν n ≤ C * freq n
  motion : Driven ν 1 T x v
  energy : ∀ t ∈ Ico 0 T, modalEnergy 1 x v t = modalEnergy 1 x v 0
  rapidP : RapidOn 1 (fun _ => p)
  rapidQ : RapidOn 1 (fun _ => q)
  limX : ∀ n, Tendsto (fun t => x t n) (𝓝[<] T) (𝓝 (p n))
  limV : ∀ n, Tendsto (fun t => v t n) (𝓝[<] T) (𝓝 (q n))
  gap : modalEnergy 1 (fun _ => p) (fun _ => q) 0 < modalEnergy 1 x v 0
  rate : ∀ σ : ℝ, 0 < σ → RateBounds T σ (fun t => Moment ν σ (x t) (v t))
  blowup : ∀ σ : ℝ, 0 < σ → Tendsto (fun t => Moment ν σ (x t) (v t)) (𝓝[<] T) atTop

end Kirchhoff.RealModes

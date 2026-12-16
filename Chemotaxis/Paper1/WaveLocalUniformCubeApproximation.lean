import Chemotaxis.Paper1.BrouwerCube
import Chemotaxis.Paper1.TravelingWaveEstimates

namespace Chemotaxis.Paper1

open Filter Topology
open Chemotaxis.Paper1.Freudenthal

noncomputable section

/-- Finite order-cube approximation data for producing local-uniform approximate
fixed points.  The finite map `Tfin N` is the projected wave map on a cube,
`lift N` turns a cube vector into a profile in the trap, and `residual_le`
converts a finite approximate fixed point into a local-uniform residual bound. -/
structure LocalUniformCubeApproxData
    (trap : (ℝ → ℝ) → Prop)
    (Tmap : (ℝ → ℝ) → ℝ → ℝ) where
  dim : ℕ → ℕ
  Tfin : ∀ N, (Fin (dim N) → ℝ) → Fin (dim N) → ℝ
  lift : ∀ N, (Fin (dim N) → ℝ) → ℝ → ℝ
  eps : ℕ → ℝ
  localError : ℕ → ℝ → ℝ
  eps_pos : ∀ N, 0 < eps N
  maps : ∀ N, Set.MapsTo (Tfin N) (unitCube (dim N)) (unitCube (dim N))
  cont : ∀ N, ContinuousOn (Tfin N) (unitCube (dim N))
  lift_trap : ∀ N a, a ∈ unitCube (dim N) → trap (lift N a)
  localError_nonneg : ∀ N R, 0 ≤ localError N R
  localError_tendsto :
    ∀ R > 0, Tendsto (fun N => localError N R) atTop (𝓝 0)
  residual_le :
    ∀ N a, a ∈ unitCube (dim N) →
      ‖Tfin N a - a‖ ≤ eps N →
        ∀ R > 0, ∀ x, x ∈ Set.Icc (-R) R →
          |Tmap (lift N a) x - lift N a x| ≤ localError N R

/-- Projected finite-cube data.  This is the concrete wiring shape:
`Tfin N = proj N ∘ Tmap ∘ lift N`.  The remaining fields are the finite
order-cube mapping, continuity, and local reconstruction-error estimates. -/
structure ProjectedCubeApproxData
    (trap : (ℝ → ℝ) → Prop)
    (Tmap : (ℝ → ℝ) → ℝ → ℝ) where
  dim : ℕ → ℕ
  proj : ∀ N, (ℝ → ℝ) → Fin (dim N) → ℝ
  lift : ∀ N, (Fin (dim N) → ℝ) → ℝ → ℝ
  eps : ℕ → ℝ
  localError : ℕ → ℝ → ℝ
  eps_pos : ∀ N, 0 < eps N
  proj_trap : ∀ N u, trap u → proj N u ∈ unitCube (dim N)
  maps : ∀ N, Set.MapsTo
    (fun a => proj N (Tmap (lift N a))) (unitCube (dim N)) (unitCube (dim N))
  cont : ∀ N, ContinuousOn
    (fun a => proj N (Tmap (lift N a))) (unitCube (dim N))
  lift_trap : ∀ N a, a ∈ unitCube (dim N) → trap (lift N a)
  localError_nonneg : ∀ N R, 0 ≤ localError N R
  localError_tendsto :
    ∀ R > 0, Tendsto (fun N => localError N R) atTop (𝓝 0)
  residual_le :
    ∀ N a, a ∈ unitCube (dim N) →
      ‖proj N (Tmap (lift N a)) - a‖ ≤ eps N →
        ∀ R > 0, ∀ x, x ∈ Set.Icc (-R) R →
          |Tmap (lift N a) x - lift N a x| ≤ localError N R

def ProjectedCubeApproxData.toLocalUniformCubeApproxData
    {trap : (ℝ → ℝ) → Prop} {Tmap : (ℝ → ℝ) → ℝ → ℝ}
    (H : ProjectedCubeApproxData trap Tmap) :
    LocalUniformCubeApproxData trap Tmap where
  dim := H.dim
  Tfin := fun N a => H.proj N (Tmap (H.lift N a))
  lift := H.lift
  eps := H.eps
  localError := H.localError
  eps_pos := H.eps_pos
  maps := H.maps
  cont := H.cont
  lift_trap := H.lift_trap
  localError_nonneg := H.localError_nonneg
  localError_tendsto := H.localError_tendsto
  residual_le := H.residual_le






end

end Chemotaxis.Paper1

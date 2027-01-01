/- The canonical chart selected after finite incoming corrected limits
has exactly the original chosen physical root weight and isolation.
No dependence on the subsequently selected chart radius remains. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryPhysicalWeight
@[expose] public section
noncomputable section
open GeneralMultibrot.RigidityGlobalTransfer
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartAfterFiniteLimits
open GeneralMultibrot.ActualPrimitiveBoundaryScalarWithCore
open GeneralMultibrot.ActualPrimitiveBoundaryPhysicalWeight
namespace GeneralMultibrot.ActualPrimitiveBoundaryBaseCanonicalTransfer
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem actual_boundary_base_canonical_transfer
    {d n:ℕ}(hd:2≤d){σ c₀ y:ℂ}(hy:y∈frontier (multibrotSet d))
    (W:BoundaryPhysicalWeight d n σ c₀ y)
    (hO:W.scalar.O=W.X)(hX0:(0:ℂ)∈W.X)
    (hIso:∀ᶠ c in 𝓝 c₀,W.scalar.eval (W.q c)=0→c=c₀)
    (S:CanonicalBoundaryChart d y W.scalar.H W.X (W.q c₀)):
    analyticOrderNatAt (fun c=>S.Ψ (tanRestrict S.sub (W.q c))) c₀=W.weight∧
      ∀ᶠ c in 𝓝 c₀,S.Ψ (tanRestrict S.sub (W.q c))=0→c=c₀:=by
  have hX:IsOpen W.X:=hO ▸ W.scalar.Oopen
  have hKX:W.scalar.H ''filledJuliaSet d y⊆W.X:=W.scalar.core.trans hO.subset
  have hBase:EqOn (fn (W.q c₀)) (conjugateIter d y W.scalar.H) W.X:=W.scalar.conj.mono hO.symm.subset
  let T:=canonical_boundary_scalar hd W.scalar.qc W.scalar.zero W.scalar.ae hX hKX hBase S
  have hOrder:=actual_boundary_scalar_same_core_order hd hy hX hX0 W.bounded W.analytic W.scalar T rfl
  obtain ⟨u,hu,hu0,hUnit⟩:=actual_boundary_scalars_same_core_unit hd hy hX hX0 W.bounded W.scalar T rfl
  refine ⟨hOrder,?_⟩
  filter_upwards[hIso,W.analytic.continuousAt.tendsto.eventually hUnit,
    W.analytic.continuousAt.tendsto.eventually (hu.continuousAt.eventually_ne hu0)] with c hi hEq hU hZ
  have hZ':T.eval (W.q c)=0:=hZ
  rw[hEq,mul_eq_zero] at hZ'
  exact hi (hZ'.resolve_left hU)
end GeneralMultibrot.ActualPrimitiveBoundaryBaseCanonicalTransfer

/- A physical boundary root weight retains the actual normalized
polynomial family, true marked little fill, and canonical local
scalar. Independent choices have literally equal analytic order. -/
module
public import GeneralMultibrot.ActualPrimitiveOriginalBoundaryWeightOverlap
public import GeneralMultibrot.ActualPrimitiveFiniteBoundaryCoreSeedWeights
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveBoundaryScalarWithCore
open GeneralMultibrot.ActualPrimitiveBoundaryScalarActualCore
open GeneralMultibrot.ActualPrimitiveOriginalBoundaryWeightOverlap
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualPrimitiveCenterRadius
namespace GeneralMultibrot.ActualPrimitiveBoundaryPhysicalWeight
set_option autoImplicit false
set_option maxHeartbeats 6000000

structure BoundaryPhysicalWeight (d n:ℕ)(σ c y:ℂ) where
  X:Set ℂ
  bounded:IsBounded X
  q:ℂ→Tan d X
  analytic:AnalyticAt ℂ q c
  actual:∀ᶠ z in 𝓝 c,EqOn (fn (q z)) (normalizedReturn d (n+1) (coeffScale d n σ) z) (closure X)
  scalar:BoundaryScalar d y X (q c)
  R:MarkedReturnData d (n+1) c
  memM:c∈multibrotSet d
  scale:coeffScale d n σ c≠0
  core:(fun z:ℂ=>coeffScale d n σ c*z) ''littleFill R.L=scalar.H ''filledJuliaSet d y

def BoundaryPhysicalWeight.weight {d n:ℕ}{σ c y:ℂ}(A:BoundaryPhysicalWeight d n σ c y):ℕ:=
  analyticOrderNatAt (A.scalar.eval∘A.q) c

theorem actual_boundary_physical_weight_unique
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1){σ c y:ℂ}
    (hσ:σ^(d-1)=(d:ℂ)^n)(hy:y∈frontier (multibrotSet d))
    (S T:BoundaryPhysicalWeight d n σ c y):
    T.weight=S.weight:=by
  have hyM:y∈multibrotSet d:=(isClosed_multibrotSet d).frontier_subset hy
  have hRet:EqOn (fn (S.q c)) (normalizedReturn d (n+1) (coeffScale d n σ) c) S.X:=
    S.actual.self_of_nhds.mono subset_closure
  have hCore:=actual_boundary_scalar_actual_core_equal hd hp hyM S.memM S.scale hRet
    S.scalar T.scalar S.R T.R S.core T.core
  exact actual_original_boundary_weight_overlap hd hy hσ S.scale S.bounded T.bounded S.actual T.actual
    S.scalar T.scalar hCore

theorem actual_boundary_physical_weight_from_scalar
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1){σ c y:ℂ}(hy:y∈multibrotSet d)
    {g:ℂ→ℂ}{K U:Set ℂ}(A:ModelChart g K U)
    (L:ℝ)(Up:Set ℂ)(a:ℂ)
    (hWeak:c∈closure (A.openClass d (n+1) (coeffScale d n σ) L Up a))
    {X:Set ℂ}(hXb:IsBounded X){q:ℂ→Tan d X}(hq:AnalyticAt ℂ q c)
    (hRet:∀ᶠ z in 𝓝 c,EqOn (fn (q z)) (normalizedReturn d (n+1) (coeffScale d n σ) z) (closure X))
    (S:BoundaryScalar d y X (q c))(hKQ:S.H ''filledJuliaSet d y⊆A.Q):
    ∃B:BoundaryPhysicalWeight d n σ c y,
      B.weight=analyticOrderNatAt (S.eval∘q) c:=by
  obtain ⟨W⟩:=actual_model_chart_weak_of_closure hd hp A (coeffScale d n σ)
    (coeff_scale_continuous d n σ) L Up hWeak
  obtain ⟨R,hM,hCore⟩:=actual_boundary_scalar_actual_core hd hp A σ L Up a c hWeak
    hy (hRet.self_of_nhds.mono subset_closure) S hKQ
  exact ⟨{
    X:=X,bounded:=hXb,q:=q,analytic:=hq,actual:=hRet,scalar:=S,
    R:=R,memM:=hM,scale:=W.scale,core:=hCore},rfl⟩
end GeneralMultibrot.ActualPrimitiveBoundaryPhysicalWeight

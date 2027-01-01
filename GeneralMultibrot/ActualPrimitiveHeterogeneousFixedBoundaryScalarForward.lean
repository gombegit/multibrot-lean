/- A true strict representative of the finite atlas gives all local
canonical scalar zeros in the literal finite physical union graph. -/
module
public import GeneralMultibrot.ActualPrimitiveHeterogeneousFixedBoundaryScalarReverse
public import GeneralMultibrot.ActualPrimitiveProjectorZeroEligibleGraph
public import GeneralMultibrot.ActualPrimitiveActualMovedVectorZerosInAtlasUnion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartAfterFiniteLimits
open GeneralMultibrot.ActualPrimitiveHeterogeneousRoomAtlasGraph
open GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
open GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualPrimitiveOOOpen
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveProjectorZeroEligibleGraph
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry (coeffScale coeff_scale_continuous)
namespace GeneralMultibrot.ActualPrimitiveHeterogeneousFixedBoundaryScalarForward
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_heterogeneous_fixed_boundary_scalar_forward
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1){I:Type*}
    (A:I→RoomEntry)(σ a:ℂ)(L:ℝ){i:I}
    (hCap:(A i).cap/2<L)
    (ha:‖(normalizedCriticalPolynomial d n σ).eval a‖<L)
    (hU:IsOpen (domain (normalizedCriticalPolynomial d n σ) L a))
    {c₀ y:ℂ}{Y:Set ℂ}(hY:y∈Y)(hy:y∈multibrotSet d)
    (hStrict:c₀∈roomOO d n (A i) σ a L)
    {H:ℂ≃ₜℂ}{X:Set ℂ}{q:ℂ→Tan d X}(hq:ContinuousAt q c₀)
    (hActual:∀ᶠ c in 𝓝 c₀,EqOn (fn (q c)) (normalizedReturn d (n+1) (coeffScale d n σ) c) X)
    (hXQ:X⊆(A i).X.Q)
    (S:CanonicalBoundaryChart d y H X (q c₀)):
    ∀ᶠ c in 𝓝 c₀,S.Ψ (tanRestrict S.sub (q c))=0→(c,y)∈roomAtlasGraph d n A σ a L Y:=by
  let r:ℂ→Tan d (cap d y H S.s):=fun c=>tanRestrict S.sub (q c)
  have hr:ContinuousAt r c₀:=(tanRestrict S.sub).continuous.continuousAt.comp hq
  have hPhysOpen:IsOpen (roomOO d n (A i) σ a L):=
    (actual_model_openClass_isOpen (A i).X d (n+1) (coeffScale d n σ)
      (coeff_scale_continuous d n σ) (A i).cap (A i).Up (A i).upCompact a).inter hU
  have hc:0<S.c:=S.aPos.trans (S.lower.trans (S.aH.trans (S.hB.trans S.bC)))
  have he:0<S.e:=(div_pos hc (by positivity)).trans S.cde
  have hRet:∀ᶠ c in 𝓝 c₀,EqOn (fn (r c))
    (normalizedReturn d (n+1) (coeffScale d n σ) c) (closure (cap d y H S.s)):=by
    filter_upwards[hActual] with c hA
    intro z hz
    rw[show fn (r c) z=fn (q c) z from fn_tanRestrict_eq S.sub (q c) hz]
    exact hA (S.closureSub hz)
  have hLower:=actual_local_projector_zeros_eligible hd hp (A i).X σ (A i).cap (A i).Up
    (A i).upCompact a c₀ hStrict.1 hY hy r hr hc he S.P (S.sub.trans hXQ) hRet
  filter_upwards[hLower,hr.tendsto.eventually S.fixed,hPhysOpen.mem_nhds hStrict] with c hL hF hP hZero
  exact mem_iUnion.2 ⟨i,hL (hF.1 hZero),subset_closure hP⟩
end GeneralMultibrot.ActualPrimitiveHeterogeneousFixedBoundaryScalarForward

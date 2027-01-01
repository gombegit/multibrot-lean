/- All finitely selected incoming boundary diagonal roots receive
precisely their previously selected physical canonical weights. The
comparison uses actual weak chart eligibility and marked-core
uniqueness, then the common-source analytic unit. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryPhysicalWeight
public import GeneralMultibrot.ActualPrimitiveActualMovedVectorZerosInAtlasUnion
@[expose] public section
noncomputable section
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartAfterFiniteLimits
open GeneralMultibrot.ActualPrimitiveCommonMovedBoundaryFamily
open GeneralMultibrot.ActualPrimitiveCommonMovedScalarData
open GeneralMultibrot.ActualPrimitiveFiniteBoundaryCoreSeedWeights
open GeneralMultibrot.ActualPrimitiveBoundaryPhysicalWeight
open GeneralMultibrot.ActualPrimitiveBoundaryScalarWithCore
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap (normalizedReturn)
open GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveExteriorMating
namespace GeneralMultibrot.ActualPrimitiveFiniteActualBoundaryWeightComparison
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem actual_finite_actual_boundary_weight_comparison
    {I:Type*}[Finite I]{d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {σ:ℂ}(hσ:σ^(d-1)=(d:ℂ)^n){y:ℂ}(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    {X:Set ℂ}{q₀:Tan d X}
    {S:CanonicalBoundaryChart d y H X q₀}{labels:ℕ→ℂ}
    (hl:∀j,labels j∈frontier (multibrotSet d))(hll:Tendsto labels atTop (𝓝 y))
    (M:CommonMovedFamily hd S labels)
    {g:ℂ→ℂ}{K U:Set ℂ}(A:ModelChart g K U)(L:ℝ)(Up:Set ℂ)(a:ℂ)
    (hXQ:X⊆A.Q)
    {c₀:ℂ}{q:ℂ→Tan d (cap d y H S.s)}
    (hq:AnalyticAt ℂ q c₀)(hq₀:q c₀=tanRestrict S.sub q₀)
    (hRet:∀ᶠ z in 𝓝 c₀,EqOn (fn (q z)) (normalizedReturn d (n+1) (coeffScale d n σ) z)
      (closure (cap d y H S.s)))
    {c:I→ℕ→ℂ}(hc:∀i,Tendsto (c i) atTop (𝓝 c₀))
    (hWeak:∀ᶠ j in atTop,∀i:I,c i j∈closure (A.openClass d (n+1) (coeffScale d n σ) L Up a))
    (W:∀j i,BoundaryPhysicalWeight d n σ (c i j) (labels j))
    (hDiag:∀ᶠ j in atTop,∀i:I,
      M.g j (q (c i j))=tanRestrict S.P.sub (q (c i j))∧
      ∀z,S.c/(d:ℝ)<greenPotential d (labels j) z→
        S.P.Φ (q (c i j)) (H (cross d hd (labels j) y z))=
          M.u (j,q (c i j))*(M.D (j,q (c i j)) (M.R j z)-M.D (j,q (c i j)) (M.R j 0))):
    ∀ᶠ j in atTop,∀i:I,
      analyticOrderNatAt (fun z=>moved_scalar M j (q z)) (c i j)=(W j i).weight:=by
  classical
  obtain ⟨hVo,_,hVb,_,_,hV0⟩:=actual_mated_open_cap hd hy H S.sPos
  letI:CompleteSpace (Tan d (cap d y H S.s)):=complete (by omega) hVo (hH0 ▸ hV0)
  have hNear:∀ᶠ j in atTop,∀i:I,AnalyticAt ℂ q (c i j)∧
      ∀ᶠ z in 𝓝 (c i j),EqOn (fn (q z)) (normalizedReturn d (n+1) (coeffScale d n σ) z)
        (closure (cap d y H S.s)):=by
    apply eventually_all.2
    intro i
    exact (hc i).eventually (hq.eventually_analyticAt.and (eventually_eventually_nhds.2 hRet))
  refine actual_finite_boundary_core_seed_weights hd hy hH hH0 hl hll M hq hq₀ hc hDiag ?_
  filter_upwards[hNear,hWeak] with j hj hW i B hO
  have hKQ:B.H ''filledJuliaSet d (labels j)⊆A.Q:=by
    apply B.core.trans
    rw[hO]
    exact S.P.sub.trans (S.sub.trans hXQ)
  have hM:labels j∈multibrotSet d:=(isClosed_multibrotSet d).frontier_subset (hl j)
  obtain ⟨T,hOrder⟩:=actual_boundary_physical_weight_from_scalar hd hp hM A L Up a
    (hW i) hVb (hj i).1 (hj i).2 B hKQ
  exact hOrder.symm.trans (actual_boundary_physical_weight_unique hd hp hσ (hl j) (W j i) T)
end GeneralMultibrot.ActualPrimitiveFiniteActualBoundaryWeightComparison

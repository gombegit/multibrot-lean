/- Uniform lower bracket for the complete scalar-zero set of the
SAME common moved family on a fixed physical disk. A hypothetical bad
root has a subsequence tending to the only original zero. Its actual
vector-zero chart yields high equality and exactly the canonical
physical root order. No cross-family moving scalar equality is used. -/
module
public import GeneralMultibrot.ActualPrimitiveMovedFixedDiagonalHigh
public import GeneralMultibrot.ActualPrimitiveFiniteActualBoundaryWeightComparison
public import GeneralMultibrot.ActualPrimitiveGlobalLinkedVectorZeros
public import GeneralMultibrot.ActualPrimitiveReindexCommonMovedFamily
public import GeneralMultibrot.ActualPrimitiveCofinalAllRoots
@[expose] public section
noncomputable section
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartAfterFiniteLimits
open GeneralMultibrot.ActualPrimitiveCommonMovedBoundaryFamily
open GeneralMultibrot.ActualPrimitiveCommonMovedScalarData
open GeneralMultibrot.ActualPrimitiveReindexCommonMovedFamily
open GeneralMultibrot.ActualPrimitiveMovedFixedDiagonalHigh
open GeneralMultibrot.ActualPrimitiveFiniteActualBoundaryWeightComparison
open GeneralMultibrot.ActualPrimitiveBoundaryPhysicalWeight
open GeneralMultibrot.ActualPrimitiveCofinalAllRoots
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveExteriorMating
open GeneralMultibrot.ActualPrimitiveGlobalLinkedGraph
open GeneralMultibrot.ActualPrimitiveWeakModelChart
namespace GeneralMultibrot.ActualPrimitiveGlobalLinkedBoundaryLowerOrders
set_option autoImplicit false
set_option maxHeartbeats 7000000

theorem actual_global_linked_boundary_lower_orders
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {g:ℂ→ℂ}{K U:Set ℂ}(Xmodel:ModelChart g K U)(σ a:ℂ)(L:ℝ)(Up:Set ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)
    {Y:Set ℂ}
    {y:ℂ}(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    {X:Set ℂ}{q₀:Tan d X}{S:CanonicalBoundaryChart d y H X q₀}{labels:ℕ→ℂ}
    (hl:∀j,labels j∈frontier (multibrotSet d))(hll:Tendsto labels atTop (𝓝 y))
    (M:CommonMovedFamily hd S labels)(hXQ:X⊆Xmodel.Q)
    {c₀:ℂ}{q:ℂ→Tan d (cap d y H S.s)}(hq:AnalyticAt ℂ q c₀)
    (hq₀:q c₀=tanRestrict S.sub q₀)
    (hRet:∀ᶠ z in 𝓝 c₀,EqOn (fn (q z)) (GeneralMultibrot.ActualPrimitiveWeakFixedTrap.normalizedReturn d (n+1) (coeffScale d n σ) z)
      (closure (cap d y H S.s)))
    {r ρ:ℝ}(hρr:ρ≤M.r)
    (hRoom:∀c∈closedBall c₀ r,q c∈ball (tanRestrict S.sub q₀) ρ)
    (hCont:ContinuousOn (S.Ψ∘q) (closedBall c₀ r))
    (hOnly:∀w∈closedBall c₀ r,(S.Ψ∘q) w=0→w=c₀)
    (hConv:TendstoUniformlyOn (fun j c=>moved_scalar M j (q c)) (S.Ψ∘q)
      atTop (closedBall c₀ r))
    (hVector:∀ᶠ j in atTop,∀p∈ball (tanRestrict S.sub q₀) ρ,
      moved_scalar M j p=0↔M.g j p=tanRestrict S.P.sub p)
    (hElig:∀ᶠ j in (atTop:Filter ℕ)×ˢ𝓝 c₀,
      M.g j.1 (q j.2)=tanRestrict S.P.sub (q j.2)→
      (j.2,labels j.1)∈GlobalLinkedGraph d (n+1) a Y)
    (hWeak:∀ᶠ z in 𝓝 c₀,z∈closure (Xmodel.openClass d (n+1)
      (coeffScale d n σ) L Up a))
    (m:ℂ→ℂ→ℕ)
    (W:∀j c,(c,labels j)∈GlobalLinkedGraph d (n+1) a Y→
      BoundaryPhysicalWeight d n σ c (labels j))
    (hW:∀j c h,(W j c h).weight=m (labels j) c):
    ∀ᶠ j in atTop,∀c∈closedBall c₀ r,moved_scalar M j (q c)=0→
      (c,labels j)∈GlobalLinkedGraph d (n+1) a Y∧
        analyticOrderNatAt (fun z=>moved_scalar M j (q z)) c=m (labels j) c:=by
  apply actual_cofinal_all_scalar_roots hCont hOnly hConv
  intro φ hφ w hw hRoots
  have hRoom':∀j,q (w j)∈ball (tanRestrict S.sub q₀) M.r:=
    fun j=>ball_subset_ball hρr (hRoom _ (hRoots j).1)
  have hFix:∀ᶠ j in atTop,M.g (φ j) (q (w j))=tanRestrict S.P.sub (q (w j)):=by
    filter_upwards[hφ.tendsto_atTop.eventually hVector] with j hj
    exact (hj _ (hRoom _ (hRoots j).1)).1 (hRoots j).2
  have hIndex:Tendsto (fun j=>(φ j,w j)) atTop (atTop×ˢ𝓝 c₀):=
    hφ.tendsto_atTop.prodMk hw
  have hGood:∀ᶠ j in atTop,(w j,labels (φ j))∈GlobalLinkedGraph d (n+1) a Y:=by
    filter_upwards[hIndex.eventually hElig,hFix] with j hj hF
    exact hj hF
  obtain ⟨N,hN⟩:=eventually_atTop.1 (hFix.and hGood)
  let τ:ℕ→ℕ:=fun j=>j+N
  have hτ:StrictMono τ:=fun i j hij=>Nat.add_lt_add_right hij _
  let ν:=φ∘τ
  have hν:StrictMono ν:=hφ.comp hτ
  let M':=reindex_common_moved_family M ν hν
  let u:Unit→ℕ→ℂ:=fun _ j=>w (τ j)
  have hu:∀_:Unit,Tendsto (u ()) atTop (𝓝 c₀):=fun _=>hw.comp hτ.tendsto_atTop
  have hQLim:Tendsto (fun j=>q (w (τ j))) atTop (𝓝 (tanRestrict S.sub q₀)):=by
    rw[←hq₀];exact hq.continuousAt.tendsto.comp (hw.comp hτ.tendsto_atTop)
  have hHigh:=actual_moved_fixed_diagonal_high hd hy hH hH0 (fun j=>(isClosed_multibrotSet d).frontier_subset (hl (ν j)))
    (hll.comp hν.tendsto_atTop) M' (fun j=>hRoom' (τ j)) hQLim (fun j=>(hN _ (by dsimp[τ];omega)).1)
  let WW(j:ℕ)(_ :Unit):BoundaryPhysicalWeight d n σ (w (τ j)) (labels (ν j)):=
    W (ν j) (w (τ j)) (hN _ (by dsimp[τ];omega)).2
  have hWeak':∀ᶠ j in atTop,∀_:Unit,w (τ j)∈closure (Xmodel.openClass d (n+1)
      (coeffScale d n σ) L Up a):=
    ((hw.comp hτ.tendsto_atTop).eventually hWeak).mono fun j hj _=>hj
  have hDiag:∀ᶠ j in atTop,∀_:Unit,
      M'.g j (q (w (τ j)))=tanRestrict S.P.sub (q (w (τ j)))∧
      ∀z,S.c/(d:ℝ)<greenPotential d (labels (ν j)) z→
      S.P.Φ (q (w (τ j))) (H (cross d hd (labels (ν j)) y z))=
        M'.u (j,q (w (τ j)))*(M'.D (j,q (w (τ j))) (M'.R j z)-M'.D (j,q (w (τ j))) (M'.R j 0)):=
    hHigh.mono fun j hj _=>⟨(hN _ (by dsimp[τ];omega)).1,hj⟩
  have hOrd:=actual_finite_actual_boundary_weight_comparison hd hp hσ hy hH hH0
    (fun j=>hl (ν j)) (hll.comp hν.tendsto_atTop) M'
    Xmodel L Up a hXQ hq hq₀ hRet (c:=u) (fun _=>hu ()) hWeak' WW hDiag
  refine ⟨τ,hτ,?_⟩
  filter_upwards[hOrd] with j hj
  exact ⟨(hN _ (by dsimp[τ];omega)).2,
    (hj ()).trans (hW (ν j) (w (τ j)) (hN _ (by dsimp[τ];omega)).2)⟩
end GeneralMultibrot.ActualPrimitiveGlobalLinkedBoundaryLowerOrders

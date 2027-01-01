/- Actual common moved scalar yields locally uniform physical
analytic functions on a fixed positive disk, independently of
whether lower (all scalar roots) or upper (selected graph roots)
is used. The base canonical scalar keeps its true order. -/
module
public import GeneralMultibrot.ActualPrimitiveCommonMovedScalarData
public import GeneralMultibrot.ActualPrimitiveMovingPhysicalLocalCensus
public import GeneralMultibrot.ActualPrimitiveMovingLabelScalarCompactLimit
@[expose] public section
noncomputable section
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartAfterFiniteLimits
open GeneralMultibrot.ActualPrimitiveCommonMovedBoundaryFamily
open GeneralMultibrot.ActualPrimitiveCommonMovedScalarData
open GeneralMultibrot.ActualPrimitiveMovingPhysicalLocalCensus
open GeneralMultibrot.ActualPrimitiveMovingLabelScalarCompactLimit
open GeneralMultibrot.ActualPrimitiveFixedLabelMultiplicity
namespace GeneralMultibrot.ActualPrimitiveMovedPhysicalScalarDisc
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_moved_physical_scalar_disc
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}(hH0:H 0=0){X:Set ℂ}{q₀:Tan d X}
    {S:CanonicalBoundaryChart d y H X q₀}{labels:ℕ→ℂ}(M:CommonMovedFamily hd S labels)
    {c₀:ℂ}{q:ℂ→Tan d (cap d y H S.s)}(hq:AnalyticAt ℂ q c₀)
    (hq₀:q c₀=tanRestrict S.sub q₀)
    (hIso:∀ᶠ c in 𝓝 c₀,S.Ψ (q c)=0→c=c₀)
    {s:ℝ}(hs:0<s)(hsr:s≤M.r)
    {P:ℂ→Prop}(hP:∀ᶠ c in 𝓝 c₀,P c):
    ∃r>0,
      (∀c∈closedBall c₀ r,q c∈ball (tanRestrict S.sub q₀) s∧P c)∧
      AnalyticOnNhd ℂ (S.Ψ∘q) (closedBall c₀ r)∧
      (∀c∈closedBall c₀ r,(S.Ψ∘q) c=0→c=c₀)∧
      (∀j,AnalyticOnNhd ℂ (fun c=>moved_scalar M j (q c)) (closedBall c₀ r))∧
      TendstoUniformlyOn (fun j c=>moved_scalar M j (q c)) (S.Ψ∘q) atTop (closedBall c₀ r):=by
  obtain ⟨hVo,_,_,_,_,hV0⟩:=actual_mated_open_cap hd hy H S.sPos
  letI:CompleteSpace (Tan d (cap d y H S.s)):=complete (by omega) hVo (hH0 ▸ hV0)
  obtain ⟨B,hB,hBase,hR,hF,hBound,hPt,v,hv⟩:=actual_common_moved_scalar_data hd hy hH0 M
  have hNear:∀ᶠ c in 𝓝 c₀,q c∈ball (tanRestrict S.sub q₀) s:=by
    apply hq.continuousAt.tendsto.eventually_mem
    rw[hq₀];exact ball_mem_nhds _ hs
  obtain ⟨R,hRpos,hRoom⟩:=Metric.eventually_nhds_iff_ball.1
    (hq.eventually_analyticAt.and (hNear.and (hP.and hIso)))
  let r:=R/2
  have hr:0<r:=half_pos hRpos
  have hSmall:closedBall c₀ r⊆ball c₀ R:=closedBall_subset_ball (half_lt_self hRpos)
  have hFa(j:ℕ):AnalyticOnNhd ℂ (fun c=>moved_scalar M j (q c)) (ball c₀ R):=by
    intro c hc
    exact (hF j _ (ball_subset_ball hsr (hRoom c hc).2.1)).comp (hRoom c hc).1
  have hBaseA:AnalyticOnNhd ℂ (S.Ψ∘q) (ball c₀ R):=by
    intro c hc
    exact (hBase _ (ball_subset_ball hsr (hRoom c hc).2.1)).comp (hRoom c hc).1
  have hConv:=actual_bounded_pointwise_scalar_compact isOpen_ball
    (isCompact_closedBall c₀ r) hSmall hB
    (Eventually.of_forall fun j=>⟨(hFa j).differentiableOn,
      fun c hc=>hBound j _ (ball_subset_ball hsr (hRoom c hc).2.1)⟩)
    hBaseA.differentiableOn (fun c hc=>hPt _ (ball_subset_ball hsr (hRoom c hc).2.1))
  exact ⟨r,hr,fun c hc=>⟨(hRoom c (hSmall hc)).2.1,(hRoom c (hSmall hc)).2.2.1⟩,
    hBaseA.mono hSmall,fun c hc=> (hRoom c (hSmall hc)).2.2.2,
    fun j=>(hFa j).mono hSmall,hConv⟩
end GeneralMultibrot.ActualPrimitiveMovedPhysicalScalarDisc

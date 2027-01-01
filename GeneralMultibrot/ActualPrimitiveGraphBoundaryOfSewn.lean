module
public import GeneralMultibrot.ActualPrimitiveMarkedModelBoundary
public import GeneralMultibrot.ActualPrimitivePhysicalBoundarySewnLabel
public import GeneralMultibrot.ActualPrimitiveMovingTargetGlobalCharts
public import GeneralMultibrot.ActualPrimitiveCommonCharacteristicRayCollar
public import GeneralMultibrot.ActualPrimitiveGivenChartMarkNormalize
public import GeneralMultibrot.ActualPrimitiveDHNormalizedCoefficientGraph
public import GeneralMultibrot.ActualPrimitiveSewnPhysicalChart
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.RigidityGlobalTransfer GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualPrimitiveGivenChartMarkNormalize GeneralMultibrot.ActualPrimitiveDHNormalizedModelUnique
open GeneralMultibrot.ActualPrimitiveDHNormalizedCoefficientGraph GeneralMultibrot.ActualPrimitiveSewnPhysicalChart
open GeneralMultibrot.ActualPrimitiveMarkedModelBoundary
namespace GeneralMultibrot.ActualPrimitiveGraphBoundaryOfSewn
set_option maxHeartbeats 2500000

theorem actual_marked_graph_boundary_of_reference {d p:ℕ}(hd:2≤d)(hp:0<p)
    {c a b y:ℂ}(hc:c∈multibrotSet d)(R:MarkedReturnData d p c)
    {A B:ℝ}(hAP:(phaseAngle A)^(d^p)=phaseAngle A)
    (hy:y∈criticalIter d c ''littleFill R.L)(hRep:1<‖cycleMultiplier d c y p‖)
    (hLand:A∈landingAngles d hd c y)
    (hFill:littleFill R.L={z:ℂ|∀j:ℕ,((criticalIter d c)^[p*j+1]) z∈closure (narrowPuzzle hd c p A B)})
    {S:ℂ≃ₜℂ}{ψ:ℂ→ℂ}(G:PhysicalChart R a S ψ)
    {r:ℝ}(hr:0<r)
    (hRay:∀t∈Ioo 0 r,rayPt (fun q=>globalChi d hd q.1 q.2) c
      ((phaseAngle A)^(d^(p-1))) t∈R.L.U)
    (hGraph:coefficientGraph (p:=p) hd A B c b)(ha:a∈frontier (multibrotSet d)):
    b∈frontier (multibrotSet d):=by
  obtain ⟨v,W,hv,hP,_,_,_,_,_,_,M,hM⟩:=actual_given_chart_mark_normalization hd hp hc G.parameter R hy hLand hAP
    G.qc G.zero R.L.Uopen (littleFill_subset_U _) Subset.rfl G.conjugate G.fill G.hybrid hr hRay
  have hB:coefficientGraph (p:=p) hd A B c M.a:=⟨y,hRep,hLand,R,hy,hFill,M,rfl⟩
  have he:b=M.a:=coefficientGraph_singleValued hd hp hGraph hB
  have hv0:v≠0:=norm_ne_zero_iff.1 (by rw[hv];norm_num)
  rw[he,hM]
  apply (actual_rotation_multibrot_frontier hv0 hP (v⁻¹*a)).1
  rwa [mul_inv_cancel_left₀ hv0]

end GeneralMultibrot.ActualPrimitiveGraphBoundaryOfSewn

open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPrimitiveFixedRootSewnSequence
open GeneralMultibrot.ActualPrimitiveMovingPhysicalSubsequence
open GeneralMultibrot.ActualPrimitiveMovingTargetGlobalCharts
open GeneralMultibrot.ActualPrimitiveCommonCharacteristicRayCollar
namespace GeneralMultibrot.ActualPrimitiveGraphBoundaryOfSewn

/-- The same literal sewn reference is normalized using the original
characteristic physical access. Its graph label has the same boundary
status; no continuity of varying hybrid classes is assumed. -/
theorem actual_graph_boundary_of_same_shrunken_sewn
    {d p:ℕ}(hd:2≤d)(hp:0<p){c b q:ℂ}(hc:c∈multibrotSet d)
    (R₀:MarkedReturnData d p c){A B:ℝ}(hAP:(phaseAngle A)^(d^p)=phaseAngle A)
    (hq:q∈criticalIter d c ''littleFill R₀.L)
    (hPer:ExactPeriodicPoint d c q p)(hRep:1<‖cycleMultiplier d c q p‖)
    (hLand:A∈landingAngles d hd c q)
    (hFill:littleFill R₀.L={z:ℂ|∀j:ℕ,((criticalIter d c)^[p*j+1]) z∈closure (narrowPuzzle hd c p A B)})
    (hGraph:coefficientGraph (p:=p) hd A B c b)
    (D₁:DiskCoordinates R₀.L.U 0)(D₂:DiskCoordinates R₀.L.V (orbitPoint d c 0 p))
    {ω:ℂ}(hω:‖ω‖=1)
    (hPow:∀w∈ball (0:ℂ) 1,D₂.ψ (orbitPoint d c (D₁.φ w) p)=ω*w^d)
    {s r ρ₀ ρ:ℝ}(hs:s∈Ioo (0:ℝ) 1)(hr:1<r)(hsr:s*r<1)
    (hρ:ρ₀<ρ)(hρ0:0<ρ)(hρs:ρ<s^d)
    (hBound:∀w∈closure R₀.L.U,‖D₂.ψ w‖≤ρ₀)
    {k:ℝ}{«λ» α:ℂ}(hα:α≠0)
    (Q₀:SewnFor d (fun w=>D₂.ψ (D₁.φ ((s:ℂ)*w))) s ρ k ω «λ» α)
    (hBoundary:Q₀.D.c∈frontier (multibrotSet d)):
    b∈frontier (multibrotSet d):=by
  obtain ⟨hm,hi,hMap,hm0,hPower,R,hU,hV,hEq⟩:=
    actual_shrunken_reference_return hd hp R₀ D₁ D₂ hω hPow hs hr hsr hρ hρ0 hρs hBound
  let t:ℝ:=(s^d+1)/2
  have hsD:s^d∈Ioo (0:ℝ) 1:=⟨pow_pos hs.1 _,pow_lt_one₀ hs.1.le hs.2 (by omega:d≠0)⟩
  have ht:t∈Ioo (s^d) 1:=by dsimp[t];constructor <;> linarith[hsD.2]
  have ht':t∈Ioo (0:ℝ) 1:=⟨hsD.1.trans ht.1,ht.2⟩
  have hfc:∀j:ℕ,orbitPoint d ((fun _ : ℕ=>c) j) 0 p∈R₀.L.V:=by
    intro j
    exact R₀.L.maps (littleFill_subset_U R₀.L R₀.zero)
  obtain ⟨Δ,hΔ,⟨T,β,hT,hTK,hTForm⟩,_⟩:=
    actual_moving_target_global_charts R₀.L.Vopen R₀.bounded D₂
      (show Tendsto (fun _ : ℕ=>c) atTop (𝓝 c) from tendsto_const_nhds) hfc ht'
  obtain ⟨⟨G⟩,_⟩:=actual_sewn_physical_chart hd hp R D₂ hs ht hρs hω hα
    (hMap.mono_left (ball_subset_ball hr.le)) hU hV hm0 hPower Q₀ hT hTForm
  have hqR:q∈criticalIter d c ''littleFill R.L:=by rwa[hEq]
  have hz:(criticalIter d c)^[p-1] q∈R.L.U:=by
    apply littleFill_subset_U R.L
    obtain ⟨w,hw,hwq⟩:=hqR
    rw[←hwq,←iterate_succ_apply,show (p-1).succ=p by omega]
    exact littleFill_return_invariant R.L hw
  obtain ⟨δ,hδ,hRoom⟩:=Metric.mem_nhds_iff.1 (R.L.Uopen.mem_nhds hz)
  obtain ⟨rRay,hrRay,hRay,_⟩:=actual_common_central_characteristic_ray_tail hd hp
    (c:=fun _ : ℕ=>c) (fun _=>hc) hc tendsto_const_nhds hPer hRep hLand hAP
    (V:=fun _=>R.L.U) R.L.Uopen hz hδ (Eventually.of_forall (fun _=>hRoom))
  exact actual_marked_graph_boundary_of_reference hd hp hc R hAP hqR hRep hLand (hEq.trans hFill)
    G hrRay hRay hGraph hBoundary

end GeneralMultibrot.ActualPrimitiveGraphBoundaryOfSewn

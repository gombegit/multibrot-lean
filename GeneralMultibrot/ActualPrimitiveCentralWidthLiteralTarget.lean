/- Uniform physical primitive central height gives exact target and
source collars, retaining the true shrinking Green cutoff as well
as the source-to-filled-set modulus. -/
module
public import GeneralMultibrot.ActualPrimitiveCentralWidth
public import GeneralMultibrot.ActualPrimitiveCentralFunnelLiteralTarget
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualReturnDegree
open GeneralMultibrot.ActualPrimitiveCycleNeighborhoods GeneralMultibrot.ActualPrimitiveIterateHoleCover
open GeneralMultibrot.PrimitiveActualCycleDiagram GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.PrimitiveCommonHoleCharts GeneralMultibrot.PrimitivePhysicalLocalDegreeWidth
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualPrimitiveCentralFunnel GeneralMultibrot.ActualPrimitiveFixedHeightCollar
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualPrimitiveCentralWidth GeneralMultibrot.ActualPrimitiveCentralFunnelLiteralTarget
namespace GeneralMultibrot.ActualPrimitiveCentralWidthLiteralTarget
set_option maxHeartbeats 3500000

theorem actual_central_width_to_apriori_literal_target {d p:ℕ}[NeZero p](hd:2≤d)(hp:2≤p){c:ℂ}
    (R:MarkedReturnData d p c){O:Set ℂ}
    (M:PolynomialPhaseNeighborhoods d p c O (fun i:Fin p=>(criticalIter d c)^[i.val] ''littleFill R.L))
    (L:PhysicalHoles O (fun i:Fin p=>(criticalIter d c)^[i.val] ''littleFill R.L))
    (hOb:IsBounded O)(hOs:IsSimplyConnected O)
    (hConn:∀i:Fin p,IsPreconnected ((criticalIter d c)^[i.val] ''littleFill R.L))
    (hFull:∀i:Fin p,IsPreconnected (((criticalIter d c)^[i.val] ''littleFill R.L)ᶜ))
    (hNon:∀i:Fin p,((criticalIter d c)^[i.val] ''littleFill R.L).Nontrivial)
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys (physicalDomain O (fun i:Fin p=>(criticalIter d c)^[i.val] ''littleFill R.L))
      (physicalF O (fun i:Fin p=>(criticalIter d c)^[i.val] ''littleFill R.L)) P h)
    {φ θ:ℂ→ℂ}(E:ExteriorPair (littleFill R.L) φ θ)
    (A:UniversalEnd (physicalDomain O (fun i:Fin p=>(criticalIter d c)^[i.val] ''littleFill R.L))
      (𝓝ˢ (littleFill R.L)) θ (P (some (phase 0))) (h (some (phase 0))))
    {s:ℝ}(hs:0<s)(hSmall:4*s≤h (some (phase 0))):
    ∃R':MarkedReturnData d p c,littleFill R'.L=littleFill R.L∧
      TauCeti.IsJordanDomain R'.L.U∧TauCeti.IsJordanDomain R'.L.V∧
      R'.L.V=littleFill R.L∪P (some (phase 0)) ''S s∧R'.L.V⊆O∧
      ∃C₀:RingCoordinates R'.L.U (littleFill R.L),C₀.h=s/(d:ℝ)∧
      ∃C:RingCoordinates R'.L.V (littleFill R.L),C.h=s∧
      ∃ C':RingCoordinates R'.L.V (closure R'.L.U),
        s*((d:ℝ)-1)*Real.exp (-(2*(d:ℝ)/s))/(2*(d:ℝ))≤C'.h:=by
  let K:=fun i:Fin p=>(criticalIter d c)^[i.val] ''littleFill R.L
  let A₀:=littleFill R.L
  let Y:=physicalDomain O K
  let F:=(criticalIter d c)^[p]
  let X:=F⁻¹'Y
  have hA:K (phase 0)=A₀:=by simp [K,A₀,phase_val]
  have hAc:IsCompact A₀:=littleFill_isCompact R.L
  have hAco:IsPreconnected A₀:=hA ▸ hConn (phase 0)
  have hAf:IsPreconnected A₀ᶜ:=hA ▸ hFull (phase 0)
  have hAn:A₀.Nontrivial:=hA ▸ hNon (phase 0)
  have hY:Y⊆A₀ᶜ:=by intro z hz h;exact hz.2 (mem_iUnion.2 ⟨phase 0,hA.symm ▸ h⟩)
  obtain ⟨hXo,hXb,hXc,hXY,hDer,hCov⟩:=actual_iterate_hole_cover hd M L hOb hOs hConn hFull hNon p
  obtain ⟨W,V,hWo,hWb,hAW,hWconf,hWX,hV,hCount⟩:=actual_central_local_fibers hd hp R M
  obtain ⟨Q,k,B,_⟩:=actual_marked_hole_chart E hAc hAf hXo hXb hXc (hXY.trans hY)
    ⟨W,hWo,hAW,hWX⟩
  have hFk:MapsTo F A₀ A₀:=fun _ hz=>littleFill_return_invariant R.L hz
  have hFd:Differentiable ℂ F:=LittleCycleDynamics.iterate_holo d c p
  have hW:=actual_local_degree_width B A hXo hFd.continuous hFd.differentiableOn hDer
    (show MapsTo F X Y from fun _ hz=>hz) hCov hFk (hWo.mem_nhdsSet.2 hAW) hWb hWconf hV hCount
  have hWidth:h (some (phase 0))=(d:ℝ)*k:=by
    have hh:=H.pos (some (phase 0))
    have hk:=B.af.h_pos
    field_simp [hh.ne',hk.ne'] at hW
    nlinarith
  have hNo:∀ i : ℕ, 0 < i → i ≤ p → criticalOrbit d c i ∉ Y:=by
    have hOrbit:∀ j:ℕ,criticalOrbit d c j∈⋃i,K i:=by
      intro j
      induction j with
      |zero=>exact mem_iUnion.2 ⟨phase 0,M.zero⟩
      |succ j ih=>
        obtain ⟨i,hi⟩:=mem_iUnion.1 ih
        exact mem_iUnion.2 ⟨next i,by rw [criticalOrbit_succ];exact M.Kmap i hi⟩
    exact fun j _ _ hj=>hj.2 (hOrbit j)
  obtain ⟨R',hEq,hUJ,hVJ,hVEq,hVsub,hUsub,C₀,hC₀,C,hC,C',hC'⟩:=
    actual_central_funnel_return_apriori_literal_target hd (by omega) R rfl hAc hAco hAf hAn hY L.openDomain hNo E A B hXY hCov hDer hWidth
      (fun _ hz _ hw he=>actual_sys_half_fibers H _ hz hw he) hs hSmall
  have hAO:A₀⊆O:=by rw [←hA];exact L.sub (phase 0)
  have hVO:R'.L.V⊆O:=hVsub.trans (union_subset hAO (fun _ hz=>hz.1))
  exact ⟨R',hEq,hUJ,hVJ,hVEq,hVO,C₀,hC₀,C,hC,C',hC'⟩


end GeneralMultibrot.ActualPrimitiveCentralWidthLiteralTarget

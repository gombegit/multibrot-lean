/- Actual central width to true polynomial-like collar for an arbitrary
primitive degree-d marked return. The normalizing degree is counted from
physical polynomial fibers over the entire selected core, never assumed.
All annular widths refer to the literal punctured physical domain. -/
module
public import GeneralMultibrot.ActualPrimitiveCentralFunnel
public import GeneralMultibrot.ActualPrimitiveIterateHoleCover
public import GeneralMultibrot.PrimitivePhysicalLocalDegreeWidth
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
namespace GeneralMultibrot.ActualPrimitiveCentralWidth
set_option maxHeartbeats 3500000

/-- Genuine isolated central physical return sheets, restricted to a
true neighborhood of the original critical little fill. -/
theorem actual_central_local_fibers {d p:ℕ}[NeZero p](hd:2≤d)(hp:2≤p){c:ℂ}
    (R:MarkedReturnData d p c){O:Set ℂ}
    (M:PolynomialPhaseNeighborhoods d p c O (fun i:Fin p=>(criticalIter d c)^[i.val] ''littleFill R.L)):
    let A:=littleFill R.L
    let K:=fun i:Fin p=>(criticalIter d c)^[i.val] '' A
    let Y:=physicalDomain O K
    let F:=(criticalIter d c)^[p]
    let X:=F⁻¹'Y
    ∃W V:Set ℂ,IsOpen W∧IsBounded W∧A⊆W∧closure W∩F⁻¹' A⊆A∧W\A⊆X∧V∈𝓝ˢ A∧
      ∀w∈V∩Y,{z:ℂ|z∈W∩X∧F z=w}.ncard=d:=by
  let A:=littleFill R.L
  let K:=fun i:Fin p=>(criticalIter d c)^[i.val] '' A
  let Y:=physicalDomain O K
  let F:=(criticalIter d c)^[p]
  let X:=F⁻¹'Y
  have hA:K (phase 0)=A:=by simp [K,phase_val]
  let V₀:=M.V (phase 0)
  let V:=R.L.V∩V₀
  let W:=R.L.U∩F⁻¹'V₀
  have hU:A⊆R.L.U:=littleFill_subset_U R.L
  have hAV:A⊆R.L.V:=hU.trans (subset_closure.trans R.L.closureIn)
  have hAV₀:A⊆V₀:=by rw [←hA];exact M.Ksub _
  have hFA:MapsTo F A A:=fun _ hz=>littleFill_return_invariant R.L hz
  have hAW:A⊆W:=fun z hz=>⟨hU hz,hAV₀ (hFA hz)⟩
  have hWo:IsOpen W:=R.L.Uopen.inter ((M.Vopen _).preimage (return_continuous d c p))
  have hWb:IsBounded W:=R.L.compactClosure.isBounded.subset (inter_subset_left.trans subset_closure)
  have hCore:closure W∩F⁻¹' A⊆A:=by
    intro z hz
    have hCl:z∈closure R.L.U:=closure_mono inter_subset_left hz.1
    have hzU:z∈R.L.U:=by
      by_contra hn
      exact R.L.frontierAvoid z (R.L.Uopen.frontier_eq.symm ▸ ⟨hCl,hn⟩) (hAV hz.2)
    intro j
    cases j with
    |zero=>simpa using hzU
    |succ j=>rw [iterate_succ_apply];exact hz.2 j
  have hWX:W\A⊆X:=by
    intro z hz
    change F z∈Y
    refine ⟨M.Vsub _ hz.1.2,?_⟩
    intro hU'
    obtain ⟨i,hi⟩:=mem_iUnion.1 hU'
    have hi0:i=phase 0:=by
      by_contra hn
      exact disjoint_left.1 (M.Vdisj _ _ hn) (M.Ksub i hi) hz.1.2
    subst i
    exact hz.2 (hCore ⟨subset_closure hz.1,hA ▸ hi⟩)
  have hV:V∈𝓝ˢ A:=(R.L.Vopen.inter (M.Vopen _)).mem_nhdsSet.2 (subset_inter hAV hAV₀)
  refine ⟨W,V,hWo,hWb,hAW,hCore,hWX,hV,?_⟩
  intro w hw
  have hF0:F 0∈R.L.V:=R.L.maps (hU R.zero)
  have hw0:w≠F 0:=by
    intro he
    have h0: F 0∈K (phase 0):=hA.symm ▸ hFA R.zero
    exact hw.2.2 (mem_iUnion.2 ⟨_,he.symm ▸ h0⟩)
  have hFibEq:{z:ℂ|z∈W∩X∧F z=w}={z:ℂ|z∈R.L.U∧F z=w}:=by
    ext z
    constructor
    · rintro ⟨hz,hzF⟩;exact ⟨hz.1.1,hzF⟩
    · rintro ⟨hz,hzF⟩
      exact ⟨⟨⟨hz,show F z∈V₀ from hzF.symm ▸ hw.1.2⟩,show F z∈Y from hzF.symm ▸ hw.2⟩,hzF⟩
  rw [hFibEq,←Nat.card_coe_set_eq,R.component]
  exact critical_return_fiber_natCard hd c (by omega) R.L.Vopen R.connected R.bounded R.full hF0
    (R.component ▸ R.skip) hw.1.1 hw0

/-- The actual central canonical marked peripheral height directly
produces a uniform physical return collar with the exact same filled set.
All the physical return/cover/local-degree hypotheses are derived from
the previous genuine primitive-cycle neighborhood system. -/
theorem actual_central_width_to_apriori {d p:ℕ}[NeZero p](hd:2≤d)(hp:2≤p){c:ℂ}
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
      ∃C:RingCoordinates R'.L.V (littleFill R.L),s≤C.h∧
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
  exact actual_central_funnel_return_apriori hd (by omega) R rfl hAc hAco hAf hAn hY L.openDomain hNo E A B hXY hCov hDer hWidth
    (fun _ hz _ hw he=>actual_sys_half_fibers H _ hz hw he) hs hSmall


/-- The previously verified target-to-fill bound is retained as a
compatibility consequence of the stronger true PL modulus. -/
theorem actual_central_width_to_collar {d p:ℕ}[NeZero p](hd:2≤d)(hp:2≤p){c:ℂ}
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
    ∃R':MarkedReturnData d p c,littleFill R'.L=littleFill R.L∧∃C:RingCoordinates R'.L.V (littleFill R.L),s≤C.h:=by
  obtain ⟨R',hR',C,hC,_,_⟩:=actual_central_width_to_apriori hd hp R M L hOb hOs hConn hFull hNon H E A hs hSmall
  exact ⟨R',hR',C,hC⟩

end GeneralMultibrot.ActualPrimitiveCentralWidth

/- Uniform original primitive collars, all absolute phases separated:
the one canonical measured diagram for the identity correction
constructs pulled phase collars and exact original annular heights.
Their targets coincide as literal low strip images and their
sources coincide as the actual critical inverse component.
No normalized-radius assumption on the initial phase-safe source. -/
module
public import GeneralMultibrot.ActualPrimitiveIdentityOriginalCycle
public import GeneralMultibrot.ActualPrimitiveCentralWidthLiteralTarget
public import GeneralMultibrot.ActualPrimitiveCycleNeighborhoodsIn
public import GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
public import GeneralMultibrot.ActualPrimitivePseudoOuterBound
public import GeneralMultibrot.ActualPrimitivePseudoRecoveredDomain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Classical BigOperators
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitiveCycleIndex GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveNearClassActualCycle
open GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitivePseudoCycleMarkData
open GeneralMultibrot.ActualPrimitivePseudoCompleteDiagram
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveCorrectedPhaseFrames
open GeneralMultibrot.ActualPrimitiveAllPhaseFunnelGeometry
open GeneralMultibrot.ActualPrimitiveFunnelPhysicalRoom
open GeneralMultibrot.ActualPrimitivePseudoOuterBound
open GeneralMultibrot.ActualPrimitiveIdentityOriginalCycle
open GeneralMultibrot.ActualPrimitivePseudoRecoveredDomain
open GeneralMultibrot.ActualPrimitiveCycleNeighborhoodsIn
open GeneralMultibrot.ActualPrimitiveCentralWidthLiteralTarget
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.RigidityLocalQC
namespace GeneralMultibrot.ActualPrimitiveUniformOriginalPhaseSafe
set_option maxHeartbeats 5000000

theorem actual_uniform_original_phase_safe_from_measured_height {d:ℕ}(hd:2≤d)
    {ν:ℝ}(hν:0<ν)(hWidth:CorrectedMeasuredHeightBound d ν):
    ∃s:ℝ,0<s∧∀{p:ℕ}(hp:2≤p){c a:ℂ}(hc:c∈multibrotSet d)
      (R:MarkedReturnData d p c)
      (hSep:∀i<p,∀j<p,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L)
        ((criticalIter d c)^[j] ''littleFill R.L))
      (hLink:∀W:Set ℂ,IsOpen W→littleFill R.L⊆W→Linked d p c W a),
      ∃R':MarkedReturnData d p c,littleFill R'.L=littleFill R.L∧
        TauCeti.IsJordanDomain R'.L.U∧TauCeti.IsJordanDomain R'.L.V∧
        R'.L.V⊆ball (0:ℂ) 8∧
        (∀i:ℕ,0 < i → i<p→Disjoint ((criticalIter d c)^[i] ''R'.L.U) R'.L.V)∧
        ∃C₀:RingCoordinates R'.L.U (littleFill R.L),C₀.h=s/(d:ℝ)∧
        ∃C:RingCoordinates R'.L.V (littleFill R.L),C.h=s∧
        ∃C':RingCoordinates R'.L.V (closure R'.L.U),
          s*((d:ℝ)-1)*Real.exp (-(2*(d:ℝ)/s))/(2*(d:ℝ))≤C'.h:=by
  obtain ⟨s,γ,t,ε₀,hs,hγ,hγs,ht,htd,hε₀,hε04,hsmall,hFrames⟩:=actual_corrected_phase_frames hd hν
  let b:ℝ:=1/16
  let e:ℝ:=min ε₀ (1/1000:ℝ)
  have hb:0<b:=by norm_num[b]
  have he:0<e:=lt_min hε₀ (by norm_num)
  have he4:e≤1/4:=(min_le_left _ _).trans hε04
  have he1000:e≤1/1000:=min_le_right _ _
  refine ⟨s,hs,?_⟩
  intro p hp c a hc R hSep hLink
  letI:NeZero p:=⟨by omega⟩
  let hp0:0<p:=by omega
  let i₀:Fin p:=⟨0,hp0⟩
  obtain ⟨D,T,hφ,hQ,hC⟩:=actual_primitive_original_identity_cycle hd hp0 R
    (fun i hi hip=>by simpa using hSep 0 hp0 i hip (by omega)) (b:=b) he.le (by linarith)
  let A:=(fun z:ℂ=>(1:ℂ)*z) ''littleFill R.L
  let F:=criticalIter d c∘T.φ
  let O:=ball (0:ℂ) 8
  let Kᵢ:=fun i:Fin p=>F^[i.val] ''A
  let K:=fun i:Fin p=>(criticalIter d c)^[i.val] ''littleFill R.L
  let Y:=physicalDomain O Kᵢ
  have hA:A=littleFill R.L:=by simp[A]
  have hFid:F=criticalIter d c:=by funext z;simp[F,hφ]
  have hKphys:Kᵢ=K:=by funext i;rw[show Kᵢ i=F^[i.val] ''A from rfl,hA,hFid]
  have hA0:(0:ℂ)∈A:=hA.symm ▸ R.zero
  have hAeq:Kᵢ i₀=A:=by simp[Kᵢ,i₀]
  have hLinked:∀W:Set ℂ,IsOpen W→A⊆W→Linked d p c W a:=by simpa[hA] using hLink
  obtain ⟨M⟩:=actual_pseudo_cycle_mark_data hd hp T.fix hA0
    (fun i=>T.phaseCompact i.val) (fun i=>T.phaseConnected i.val)
    (fun i=>T.phaseFull i.val i.isLt) (fun i=>T.phaseNontrivial i.val i.isLt)
    (fun i j hij=>T.phaseDisjoint i.val i.isLt j.val j.isLt (Fin.val_ne_of_ne hij))
    T.returnEq T.complete
  obtain ⟨β,hβ⟩:=qc_smallPerturbation T.smooth (fun z=>(T.derivative z).trans he4)
  have hQC:IsQCAnalytic T.φ β:=by
    convert hβ using 1
    funext z;exact T.eq z
  have hc2:‖c‖≤2:=mem_closedBall_zero_iff.1 (multibrotSet_subset_closedBall hd hc)
  have hK4:∀i:Fin p,Kᵢ i⊆closedBall (0:ℂ) 4:=by
    intro i
    rw[hKphys]
    rintro z ⟨w,hw,rfl⟩
    have hF: (criticalIter d c)^[i.val] w∈filledJuliaSet d c:=
      LittleReturnGeometry.littleCycle_subset_filled hp0 R.L
        (LittleReturnGeometry.mem_littleCycle.2 ⟨i.val,i.isLt,w,hw,rfl⟩)
    exact closedBall_subset_closedBall (by linarith) (filledJuliaSet_subset_closedBall hd c hF)
  have hC4:T.C⊆closedBall (0:ℂ) 4:=by rw[hC];exact empty_subset _
  obtain ⟨_,_,hInv⟩:=actual_near_class_cycle_outer_bound hd hp0 D T R.zero he4
  have hPre:F⁻¹'O⊆O:=(preimage_mono ball_subset_closedBall).trans hInv
  have hKO:∀i:Fin p,Kᵢ i⊆O:=fun i=>(hK4 i).trans (closedBall_subset_ball (by norm_num))
  have hOo:IsOpen O:=isOpen_ball
  have hOb:IsBounded O:=isBounded_ball
  have hOc:IsConnected O:=(convex_ball _ _).isConnected (nonempty_ball.2 (by norm_num))
  have hOs:IsSimplyConnected O:=(convex_ball _ _).isSimplyConnected (nonempty_ball.2 (by norm_num))
  have hOf:IsPreconnected Oᶜ:=bounded_simplyConnected_full hOo hOs hOb
  have hAllFull:IsPreconnected (⋃i:Fin p,Kᵢ i)ᶜ:=by
    let Lall:PhysicalHoles (univ:Set ℂ) Kᵢ:=⟨hp,isOpen_univ,M.compact,fun _=>subset_univ _,fun i j h=>M.disjoint h⟩
    have heq:(⋃i,Kᵢ i)ᶜ=physicalDomain univ Kᵢ:=by ext z;simp[physicalDomain]
    rw[heq]
    exact physical_domain_preconnected Lall (convex_univ.isSimplyConnected univ_nonempty) M.connected M.full M.nontriv
  let GoalAt (r₀:ℝ) : Prop :=
    let F:=criticalIter d c∘T.φ
    let K:=fun i:Fin p=>F^[i.val] '' A
    let κ:ℝ:=(1+e)^2/(1-2*e)
      ∃L:PhysicalHoles (ball (0:ℂ) r₀) K,
      ∃(P:Option (Fin p)→ℂ→ℂ)(h:Option (Fin p)→ℝ)
      (H:Sys (physicalDomain (ball (0:ℂ) r₀) K) (physicalF (ball (0:ℂ) r₀) K) P h)
      (φ' θ:Fin p→ℂ→ℂ)(m:ℕ)(a:Fin m→Arc P h)(M:MeasuredCanonicalFamily H a)
      (A':Arcs p (κ^2) ((1/h (some (phase 0)))/κ) (1/h none) 53)
      (b:A'.Arc→Arc P h)(idx:A'.Arc→Fin m)(forward:A'.Arc→Bool),
      EndExhaustion (U:=ball (0:ℂ) r₀) (K:=K) P h∧
      (∀i,ExteriorPair (K i) (φ' i) (θ i))∧
      (∀i,UniversalEnd (physicalDomain (ball (0:ℂ) r₀) K) (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i)))∧
      (1/h none≤(2*Real.pi)/Real.log 2)∧
      (∀i,((1/h (some (phase 0)))/κ)/(d:ℝ)≤A'.lw i)∧
      (∀α,b α=if forward α then a (idx α) else (a (idx α)).rev H.pos)∧
      (∀α,idx (A'.rev α)=idx α∧forward (A'.rev α)= !(forward α))∧
      (∀α,A'.X α=M.X (idx α)∧A'.X α=(b α).wid-2)∧
      (∀α,(b α).e=some (phase (A'.asrc α)))∧
      (∀α,(b α).f=some (phase (A'.atgt α)))∧
      (∀i,A'.lw i=1/h (some (phase i)))∧
      (∀u:Arc P h,u.e≠none→u.f≠none→2<u.wid→∃α,u.Eqv (b α)∧A'.X α=u.wid-2)∧
      (∀α β,α≠β→¬(b α).Eqv (b β))∧
      A'.horiz=∑j,if (a j).e=none∨(a j).f=none then 0 else M.X j
  have hDiag : GoalAt (2 * 4) :=
    actual_pseudo_complete_measured_diagram_at_radius hd hp D M hQC T.fix T.compact T.source
      T.smooth T.eq T.off he.le he1000 T.derivative 4 (by norm_num)
      hK4 hC4 (by rw[show (2:ℝ)*4=8 by norm_num];exact hPre)
  rw [show (2:ℝ)*4=8 by norm_num] at hDiag
  unfold GoalAt at hDiag
  obtain ⟨L,P,h,H,φ',θ,m,arcs,C,A',mark,idx,forward,Ex,E',B',hOut,hLower,hRep,hRev,hMass,hSrc,hTgt,hLw,hComp,hDistinct,hSum⟩:=hDiag
  have hHeight:=hWidth hp hb (by norm_num[b]) he he1000 D T hLinked L H (φ':=φ') (θ:=θ) (m:=m) (arcs:=arcs) C A' mark idx forward
    Ex E' B' hOut hLower hRep hRev hMass hSrc hTgt hLw hComp hDistinct hSum
  have hFr:∀i:Fin p,Nonempty (PhaseFrame (K:=Kᵢ i) (P:=P (some i₀)) (P':=P (some i))
      (h:=h (some i₀)) (a:=if i.val=0 then s-γ/2 else h (some i)/2) (t:=t) (s:=s)
      (F^[p-i.val]) (θ i) (if i.val=0 then d else 1)):=
    hFrames hp0 D M hQC T.fix T.compact.isClosed T.source T.smooth T.eq T.off
      he.le (min_le_left _ _) T.derivative hOo hOb hOc hOf hKO hPre hAllFull hHeight E' B'
  let Cᵢ:=fun i:Fin p=>Classical.choice (hFr i)
  have hY:∀i:Fin p,Y⊆(Kᵢ i)ᶜ:=fun i z hz hi=>hz.2 (mem_iUnion.2 ⟨i,hi⟩)
  have hCycle:∀i:Fin p,F^[i.val] ''Kᵢ i₀=Kᵢ i:=by intro i;rw[hAeq]
  have hRet:∀i:Fin p,MapsTo (F^[p-i.val]) (Kᵢ i) (Kᵢ i₀):=by
    intro i z hz
    obtain ⟨w,hw,rfl⟩:=hz
    change F^[p-i.val] (F^[i.val] w)∈Kᵢ i₀
    rw[←iterate_add_apply,Nat.sub_add_cancel i.isLt.le,hAeq]
    have hret : (F^[p]) '' A=A:=T.returnEq
    rw [←hret]
    exact mem_image_of_mem _ hw
  have hFc:Continuous F:=(by unfold criticalIter;fun_prop:Continuous (criticalIter d c)).comp T.φ.continuous
  have hsh:s<h (some i₀)/2:=by linarith
  obtain ⟨U,V,hU,hV,hVEq,hVfr,hKU,hMap,hFrV,hLow,hInner,hFib,hImgs,hPhase⟩:=
    actual_all_phase_funnel_geometry hd hp0 hFc H E' B' M.compact M.connected
      (fun i=>(M.nontriv i).nonempty) hY (fun i j hij=>M.disjoint hij) hCycle hRet
      hs hsh (by linarith:0<s-γ/2) (by linarith) ht Cᵢ
  have hUcl:closure (U i₀)⊆V:=by
    rw[hVEq]
    exact hLow.trans (union_subset_union_right _ (image_mono (fun z hz=>⟨hz.1,hz.2.trans (by linarith)⟩)))
  have hMap₀:MapsTo (F^[p]) (U i₀) V:=by simpa[i₀] using hMap i₀
  have hFr₀:∀z∈frontier (U i₀),F^[p] z∉V:=by
    intro z hz hFz
    have he':F^[p] z∈frontier V:=by simpa[i₀] using hFrV i₀ hz
    exact he'.2 (hV.isOpen.interior_eq.symm▸hFz)
  have hCsub:T.C⊆U i₀:=by rw[hC];exact empty_subset _
  obtain ⟨D',hDU,hDV,hDE,_,_⟩:=actual_pseudo_recovered_domain hp0
    (hKU i₀ (show (0:ℂ)∈Kᵢ i₀ by rw [hAeq];exact hA0)) hCsub T.off (hU i₀).isOpen
    (hU i₀).isConnected.isPreconnected hV.isOpen hUcl hPhase hMap₀ hFr₀
  -- The ORIGINAL analytic central funnel on this same measured Sys
  -- has exactly the same target, hence exactly the same component.
  have hKO':∀i:Fin p,K i⊆O:=hKphys ▸ hKO
  have hPre':(criticalIter d c)⁻¹'O⊆O:=hFid ▸ hPre
  obtain ⟨⟨N⟩,L',_,_,hConn,hFull,hNon⟩:=actual_primitive_cycle_neighborhoods_in hd hp hc
    R.L R.component R.connected R.bounded R.full R.skip R.zero
    (fun i j hij=>hSep i.val i.isLt j.val j.isLt (Fin.val_ne_of_ne hij)) hOo hOs hOb hKO' hPre'
  let H':Sys (physicalDomain O K) (physicalF O K) P h:=hKphys ▸ H
  have hK0:Kᵢ i₀=littleFill R.L:=hAeq.trans hA
  have hE0:ExteriorPair (littleFill R.L) (φ' i₀) (θ i₀):=hK0 ▸ E' i₀
  have hB0':UniversalEnd (physicalDomain O Kᵢ) (𝓝ˢ (littleFill R.L))
      (θ i₀) (P (some i₀)) (h (some i₀)):=hK0 ▸ B' i₀
  have hB0:UniversalEnd (physicalDomain O K) (𝓝ˢ (littleFill R.L))
      (θ i₀) (P (some i₀)) (h (some i₀)):=hKphys ▸ hB0' 
  have hi:PrimitivePhysicalCyclicScale.phase (0:ZMod p)=i₀:=by
    change phase (0:ZMod p)=i₀
    exact Fin.ext (by simp[i₀,GeneralMultibrot.ActualPrimitiveCycleIndex.phase_val])
  obtain ⟨R',hFill,hUJ,hVJ,hVTarget,hVO,C₀,hC₀,C₁,hC₁,C₂,hC₂⟩:=
    actual_central_width_to_apriori_literal_target hd hp R N L' hOb hOs hConn hFull hNon H'
      hE0 (by simpa[hi] using hB0) hs (by rw[hi];linarith)
  have hVV:R'.L.V=V:=by
    rw[hVTarget,hVEq,hi]
    exact congrArg (fun K : Set ℂ => K ∪ P (some i₀) '' S s) hK0.symm
  have hUeq:R'.L.U=D'.E:=by rw[R'.component,hDE,hDV,hVV]
  refine ⟨R',hFill,hUJ,hVJ,hVO,?_,C₀,hC₀,C₁,hC₁,C₂,hC₂⟩
  intro i hi' hip
  rw[hUeq,hVV,←hDV]
  exact D'.phase i hi' hip

end GeneralMultibrot.ActualPrimitiveUniformOriginalPhaseSafe

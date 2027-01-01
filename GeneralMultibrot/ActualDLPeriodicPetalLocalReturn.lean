/- Genuine local period return around every actual periodic petal,
with its precise degree-d ordinary boundary map in any already
chosen global one-hole chart. The d true strip attachment marks
form the complete fibre of its fixed ordinary anchor. This gives
the local μ,L and all mark fibre data used by actual two-slot wave
calibration, not a power-law assumption on ordinary angles. -/
module
public import GeneralMultibrot.ActualDLPeriodicPetalMarkerReturn
public import GeneralMultibrot.ActualDLLowGermCompleteMarkFibre
public import GeneralMultibrot.ActualDLExactRelativeRingCover
public import GeneralMultibrot.ActualDLSameHoleAmbientTransport
public import GeneralMultibrot.ActualRawStripRelativeFiber
public import GeneralMultibrot.ActualDLPhysicalFatComponents
@[expose] public section
noncomputable section
open Set Topology Filter Function Complex Bornology
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDLPhysicalFatComponents GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualDLInverseCollars GeneralMultibrot.ActualDLExactRelativeRingCover
open GeneralMultibrot.ActualDLPeriodicPetalMarkerReturn GeneralMultibrot.ActualDLLowGermCompleteMarkFibre
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualDLAllInversePetals
open GeneralMultibrot.ActualRawStripRelativeFiber GeneralMultibrot.ActualDLReturnMarkerPhase
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualCompleteRawStrip
namespace GeneralMultibrot.ActualDLPeriodicPetalLocalReturn
set_option maxHeartbeats 2200000

/-- True local period return collar of an actual petal, with exact
compact regular fiber cardinal d derived from the actual strip
boundary-fiber census. Arbitrary requested outer neighborhoods. -/
theorem actual_periodic_petal_degree_collar {d n:ℕ}{hd:2≤d}{c y:ℂ}{A B:ℝ}
    (P:MarkedReturnData d n c)(G:Level (n:=n) hd c y A B (criticalIter d c ''littleFill P.L))
    (hY:(criticalIter d c)^[n] y=y)(i:Fin n)
    {X Y:Set ℂ}(hX:IsOpen X)(hY':IsOpen Y)
    (hN:((criticalIter d c)^[i.val+1] ''littleFill P.L).Nontrivial)
    (hQX:((criticalIter d c)^[i.val+1] ''littleFill P.L)⊆X)
    (hQY:((criticalIter d c)^[i.val+1] ''littleFill P.L)⊆Y):
    let Q:=((criticalIter d c)^[i.val+1] ''littleFill P.L)
    ∃I:InverseCollar d n c Q Q X Y,
      IsCompact Q∧IsConnected Q∧IsPreconnected Qᶜ∧
      (criticalIter d c)^[i.val] y∈Q∧(criticalIter d c)^[i.val] y∉criticalValueSet d c n∧
      {z:ℂ|z∈Q∧(criticalIter d c)^[n] z=(criticalIter d c)^[i.val] y}.ncard=d:=by
  let f:=criticalIter d c
  let Q:=f^[i.val+1] ''littleFill P.L
  let w:=f^[i.val] y
  have hRet:=actual_return_image_little_fill hd P.L P.component P.connected P.bounded P.zero
  obtain ⟨hKc,hKp,hKf,_⟩:=actual_little_fill_geometry hd G.pos P.L P.component P.bounded P.full P.skip P.zero
  obtain ⟨hQC,hQp,hQF⟩:=actual_arbitrary_phase_compact_full hd G.pos P.L hKc hKp hKf P.zero hRet (i.val+1)
  have hWQ:w∈Q:=by
    have hy:=G.oldPoint
    change y∈f ''littleFill P.L at hy
    obtain ⟨v,hv,rfl⟩:=hy
    exact ⟨v,hv,by rw[iterate_succ_apply]⟩
  have hwFix:f^[n] w=w:=by dsimp[w];rw[←iterate_add_apply,Nat.add_comm n,iterate_add_apply,hY]
  have hwReg:w∉criticalValueSet d c n:=by
    rw[not_mem_criticalValueSet_iff]
    intro k _ _ he
    have hh:f^[n-i.val] w=y:=by dsimp[w];rw[←iterate_add_apply,Nat.sub_add_cancel i.isLt.le,hY]
    have hh':f^[n-i.val] (criticalOrbit d c k)=y:=he ▸ hh
    exact G.avoidOrbit (n-i.val+k-1) (by
      change f^[n-i.val+k-1] c=y
      have hc0:f 0=c:=by change (0:ℂ)^d+c=c;rw[zero_pow (by omega:d≠0),zero_add]
      rw[←hc0,←iterate_succ_apply,show (n-i.val+k-1).succ=n-i.val+k by omega,iterate_add_apply]
      exact hh')
  have hComp:=actual_periodic_little_phase_iterated_component hd G.pos P.L hKp hRet n (i.val+1) w hWQ
  have he:f^[i.val+1+n] ''littleFill P.L=Q:=by rw[iterate_add,image_comp,hRet]
  rw[he] at hComp
  obtain ⟨I⟩:=actual_inverse_collar_exists hd c hQC hQp.isPreconnected hQF hN (show f^[n] w∈Q from hwFix.symm ▸ hWQ) hX hY'
    (hComp ▸ hQX) hQY
  have hQEq:f^[i.val] ''(f ''littleFill P.L)=Q:=by rw[image_image];rfl
  have hGm:MarkedStrip hd c (n-i.val) y A B 1 Q (G.W i):=hQEq ▸ G.M i
  have hFib:=marked_strip_full_relative_fiber hd G.pos i.isLt P.L P.component P.connected P.bounded P.full P.skip P.zero G.oldPoint hGm
  have hCard:{z:ℂ|z∈Q∧f^[n] z=w}.ncard=d:=by
    rw[←hFib,Set.ncard_range_of_injective hGm.injective_x,Nat.card_fin]
  let I':InverseCollar d n c Q Q X Y:=Eq.mpr (congrArg (fun S=>InverseCollar d n c S Q X Y) hComp) I
  exact ⟨I',hQC,hQp,hQF,hWQ,hwReg,hCard⟩

/-- Genuine low ordinary fixed-mark return on the already chosen
original ring A(U,Q). The full d directions of the true strip
carry its complete fibre and exhaust all physical contacts of the
actual old pruned tree T outside Q. -/
theorem actual_periodic_petal_global_mark_return {d n:ℕ}{hd:2≤d}{c y:ℂ}{A B:ℝ}
    (hc:c∈multibrotSet d)(P:MarkedReturnData d n c)
    (G:Level (n:=n) hd c y A B (criticalIter d c ''littleFill P.L))
    (hY:(criticalIter d c)^[n] y=y)(hAP:(phaseAngle A)^(d^n)=phaseAngle A)(i:Fin n)
    {U T:Set ℂ}(hU:IsOpen U)
    (hN:((criticalIter d c)^[i.val+1] ''littleFill P.L).Nontrivial)
    (hQU:((criticalIter d c)^[i.val+1] ''littleFill P.L)⊆U)
    (hQG:((criticalIter d c)^[i.val+1] ''littleFill P.L)⊆filledJuliaSet d c)
    (hTG:T⊆filledJuliaSet d c)(hTW:T∩G.W i⊆((criticalIter d c)^[i.val] ''(criticalIter d c ''littleFill P.L)))
    (C:RingCoordinates U ((criticalIter d c)^[i.val+1] ''littleFill P.L))
    (RC:ReflectedOrdinaryEnd C.theta C.P C.h):
    let Q:=((criticalIter d c)^[i.val+1] ''littleFill P.L)
    let F:=(criticalIter d c)^[n]
    ∃g:ℝ→ℝ,∃L:ℂ→ℂ,∃a₀:ℝ,∃l:ℤ,∃p:Fin d→ℂ,
      Continuous g∧StrictMono g∧Surjective g∧(∀x,g (x+1)=g x+(d:ℝ))∧g a₀=a₀+l∧
      (∀x:ℝ,Tendsto L (𝓝[S C.h] (x:ℂ)) (𝓝[S C.h] (g x:ℂ)))∧
      (∀x:ℝ,∀ᶠ z in 𝓝[S C.h] (x:ℂ),C.P (L z)=F (C.P z))∧
      Injective p∧(∀j,‖p j‖=1)∧
      (∀u∈closure (C.theta ''(T\Q)),‖u‖=1→u∈range p)∧
      ∀x:ℝ,RC.axisPhase x∈range p↔∃j:ℤ,g x=a₀+j:=by
  let Q:=((criticalIter d c)^[i.val+1] ''littleFill P.L)
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  obtain ⟨I,hQC,hQP,hQF,hwQ,hwReg,hCard⟩:=actual_periodic_petal_degree_collar P G hY i hU hU hN hQU hQU
  obtain ⟨A₀⟩:=actual_ring_coordinates_exists I.openU I.simplyU I.boundedU hQC hQP.isPreconnected hQF hN I.containsK
  obtain ⟨B₀⟩:=actual_ring_coordinates_exists I.openV I.simplyV I.boundedV hQC hQP.isPreconnected hQF hN I.containsL
  obtain ⟨Ret⟩:=actual_inverse_collar_wave_return hd I hQC hQC A₀ B₀ (by omega:0<d) hwQ hwReg hCard
  obtain ⟨Es⟩:=actual_same_hole_ambient_transport A₀ C I.subU
  obtain ⟨Et⟩:=actual_same_hole_ambient_transport B₀ C I.subV
  obtain ⟨g,hgc,hgm,hgs,hgp,_,L,hG⟩:=actual_global_ordinary_return I.openU I.containsK A₀ C B₀ C Es Et
    Ret.Fm Ret.Fe (by omega:0<d) Ret.νc Ret.νm Ret.νp Ret.νL
  have hQEq:((criticalIter d c)^[i.val] ''(criticalIter d c ''littleFill P.L))=((criticalIter d c)^[i.val+1] ''littleFill P.L):=by rw[image_image];rfl
  let θ:ℂ→ℂ:=C.theta
  let φ:ℂ→ℂ:=C.phi
  have hE:ExteriorPair ((criticalIter d c)^[i.val] ''(criticalIter d c ''littleFill P.L)) φ θ:=by
    rw[hQEq];exact C.exteriorPair
  obtain ⟨p,j₀,R,hpi,hpn,hR,hTgt⟩:=actual_periodic_petal_fixed_ordinary_marks hc G hY hAP i
    (hQEq.symm ▸ hQC) (hQEq.symm ▸ hQG) hTG hTW hE
  have hNear:∀j,∀ᶠ t in 𝓝[>] (0:ℝ),completedRay hd c (R j).A (R j).x t∈U\Q:=by
    intro j
    have hX:(R j).x∈Q:=by
      change (R j).x∈((criticalIter d c)^[i.val+1] ''littleFill P.L)
      rw[←hQEq,(hR j).1]
      have he:(G.M i).x j∈range (G.M i).x:=mem_range_self _
      rw[(G.M i).filled_fiber] at he
      exact he.1
    exact actual_completed_ray_near_collar hc hQG hU hQU (R j) hX
  obtain ⟨a₀,_,⟨l,hl⟩,hFibre⟩:=actual_low_germ_complete_mark_fibre (by omega:0<d) C RC hgm hgp
    (fun x=>(hG x).1) (fun x=>(hG x).2) p hpi hpn j₀ (fun j=>completedRay hd c (R j).A (R j).x)
    hNear (fun j=>(hR j).2.1) (fun j=>(hR j).2.2)
  exact ⟨g,L,a₀,l,p,hgc,hgm,hgs,hgp,hl,fun x=>(hG x).1,fun x=>(hG x).2,hpi,hpn,by change ∀u∈closure (θ ''(T\((criticalIter d c)^[i.val+1] ''littleFill P.L))),‖u‖=1→u∈range p;rw[←hQEq];exact hTgt,hFibre⟩

end GeneralMultibrot.ActualDLPeriodicPetalLocalReturn

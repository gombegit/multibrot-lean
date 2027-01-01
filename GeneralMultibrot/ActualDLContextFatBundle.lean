/-
All actual physical fat-chain data for a chosen positive old
phase, in ONE common normalized chart and ONE actual child
little return. The model windows, original full inverse
components, exact absolute target petals and physical marked
sectors are chosen together for every s, not recertified
independently for the two H4 depths.
-/
module
public import GeneralMultibrot.ActualDLContextGeometryCohort
public import GeneralMultibrot.ActualDLReferenceModelWindows
public import GeneralMultibrot.ActualDLModelWindowChain
@[expose] public section
noncomputable section
open Set Function Topology Filter Complex
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLPhysicalMarkContext
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDLContextPhysicalFatChain GeneralMultibrot.ActualDLContextChainAttachments
open GeneralMultibrot.ActualDLContextChildBushImage GeneralMultibrot.ActualDLModelWindowChain
open GeneralMultibrot.ActualDLPhysicalFatWindowContacts GeneralMultibrot.ActualDLPreimageAttachment
open GeneralMultibrot.ActualDLRelativeTargetPhaseIndices GeneralMultibrot.ActualDLPhysicalFatComponents
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDLPhysicalMarkerPairs (MarkedSector)
namespace GeneralMultibrot.ActualDLContextFatBundle
set_option maxHeartbeats 2600000

def targetPetal {d p q:ℕ}{hd:2≤d}{c a:ℂ}(C:Context d p q hd c a)(N:MarkedReturnData d (p*q) c)(j:ℕ):Set ℂ:=
    (criticalIter d c)^[(q-1+j)*p+C.i.val+1] ''littleFill N.L

structure FatBundle {d p q:ℕ}{hd:2≤d}{c a y:ℂ}
    (C:Context d p q hd c a)(N:MarkedReturnData d (p*q) c)(L:MarkedReturnData d q a)
    (β:ℂ) where
  α:ℂ
  αId:α=C.J C.b
  αFix:criticalIter d a α=α
  αPer:ExactPeriodicPoint d a α 1
  αRep:1<‖cycleMultiplier d a α 1‖
  αK:α∈littleFill L.L
  A:ℝ
  B:ℝ
  neg:A<0
  pos:0<B
  V:ℕ→RaySector hd a
  Vzero:(V 0).x=α
  angleA:∀t,(V t).A=A/(d:ℝ)^t
  angleB:∀t,(V t).B=B/(d:ℝ)^t
  step:∀t,criticalIter d a (V (t+1)).x=(V t).x
  βmem:∀t,β∈(V t).reg
  noCritical:∀t,a∉(V t).reg
  notCritical:∀t,(V t).x≠a
  different:∀t,(V t).x≠(V (t+1)).x
  openNested:∀t,0<t→(V t).reg⊆(V 1).reg
  firstMem:(V 1).x∈⋃j:Fin q,(criticalIter d a)^[j.val] ''littleFill L.L
  firstDisjoint:Disjoint (⋃j:Fin q,(criticalIter d a)^[j.val] ''littleFill L.L) (V 1).reg
  firstContact:closure (V 1).reg∩(⋃j:Fin q,(criticalIter d a)^[j.val] ''littleFill L.L)={(V 1).x}
  noncut:∀s,(V (s+1)).x∈connectedComponentIn (((criticalIter d a)^[s])⁻¹'(⋃j:Fin q,(criticalIter d a)^[j.val] ''littleFill L.L)) α∧
    IsPreconnected (connectedComponentIn (((criticalIter d a)^[s])⁻¹'(⋃j:Fin q,(criticalIter d a)^[j.val] ''littleFill L.L)) α\{(V (s+1)).x})
  firstNe:(V 1).x≠α
  firstLittle:(V 1).x∈littleFill L.L
  R:ℕ→Set ℂ
  Rzero:R 0=littleFill L.L
  Rgeo:∀t,IsCompact (R t)∧IsConnected (R t)∧IsPreconnected (R t)ᶜ∧(R t).Nontrivial
  Rtouch:∀t,R t∩R (t+1)={(V (t+1)).x}
  Rdisjoint:∀s t,s+2≤t→Disjoint (R s) (R t)
  Rstep:∀t,criticalIter d a '' R (t+1)=R t
  Rcritical:∀t,a∉R t
  Rcomp:∀t s,t≤s→∀z∈R t,R t=connectedComponentIn (((criticalIter d a)^[s])⁻¹'((criticalIter d a)^[s-t] ''littleFill L.L)) z
  Vnest:∀t,closure (V (t+1)).reg∩filledJuliaSet d a⊆closure (V t).reg∩filledJuliaSet d a
  Rwin:∀s t,t≤s→R s⊆closure (V t).reg∩filledJuliaSet d a
  Rcontact:∀t,R t∩(closure (V (t+1)).reg∩filledJuliaSet d a)={(V (t+1)).x}
  Rbehind:∀s t,s+2≤t→Disjoint (R s) (closure (V t).reg∩filledJuliaSet d a)
  Rbush:∀t,0<t→(⋃j:Fin q,(criticalIter d a)^[j.val] ''littleFill L.L)∩R t⊆{(V t).x}
  physicalP:∀t,let P:=C.H.symm ''R t;IsCompact P∧IsConnected P∧IsPreconnected Pᶜ∧P.Nontrivial∧P⊆C.K
  physicalQ:∀j,let Q:=targetPetal C N j;IsCompact Q∧IsConnected Q∧IsPreconnected Qᶜ∧Q.Nontrivial∧Q⊆C.K∧
    C.H ''Q=(criticalIter d a)^[j] ''littleFill L.L
  physicalComp:∀t s,t≤s→∀z∈C.H.symm ''R t,C.H.symm ''R t=connectedComponentIn
    (((criticalIter d c)^[p*s])⁻¹'targetPetal C N (s-t)) z
  physicalImage:∀t s,t≤s→((criticalIter d c)^[p*s]) ''(C.H.symm ''R t)=targetPetal C N (s-t)
  physicalAttached:∀t,AttachedMarked hd c y (C.H.symm ''R t)∧Attached hd c (C.H.symm ''R t)
  W:∀t,MarkedSector C t (V t)
  Wclosed:∀t,C.H ''(C.K∩closure (W t).S.reg)=filledJuliaSet d a∩closure (V t).reg
  Wne:∀t,(W t).S.x≠(W (t+1)).S.x
  bushImage:C.H ''actualFlower N.L C.i=⋃j:Fin q,(criticalIter d a)^[j.val] ''littleFill L.L

theorem actual_context_fat_bundle {d p q:ℕ}{hd:2≤d}{c a y β:ℂ}
    (C:Context d p q hd c a)(hq:2≤q)(ha:a∈RepellingInfinite d)
    (N:MarkedReturnData d (p*q) c)(hN:littleFill N.L⊆littleFill C.P.L)
    (L:MarkedReturnData d q a)(hL:C.J ''littleFill N.L=littleFill L.L)
    {A B U V:ℝ}
    (G:Level (n:=p*q) hd c y A B (criticalIter d c ''littleFill N.L))
    (hPer:ExactPeriodicPoint d c y p)(hMu:cycleMultiplier d c y p≠0)(hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (Gl:Level (n:=q) hd a (C.J C.b) U V (criticalIter d a ''littleFill L.L))
    (hα:criticalIter d a (C.J C.b)=C.J C.b)
    (hβ:criticalIter d a β=β)(hβ0:(0:ℝ)∈landingAngles d hd a β)(hβne:β≠C.J C.b)
    (hUP:(phaseAngle U)^(d^q)=phaseAngle U)(hUM:∀k:ℕ,0<k→(phaseAngle U)^(d^k)=phaseAngle U→q≤k):
    Nonempty (FatBundle (y:=y) C N L β):=by
  obtain ⟨U',V',Vs,hU,hV,hV0,hAL,hBL,hStep,hβmem,hVne,hCf,_,hOpen,hBase,hBD,hBC,hNC,H,R,
    hR',hV',hαEx,hαRep,hαK,hHx,hxF,hxNe,hxK,_,_,_,hRgeo,hTouch,hDis,hRstep,_,_,_,_,hComp,hNest,hWin,hCon,hSep,hBush,hNo,hDiff⟩:=
    actual_H4_model_reference_windows hd hq ha hα hβ hβ0 hβne L Gl hUP hUM
  have hRG(t:ℕ):R t⊆filledJuliaSet d a:=fun z hz=>(hWin t t le_rfl hz).2
  have hRn(t:ℕ):(R t).Nontrivial:=(hRgeo t).2.2.2
  have hR₀:R 0=littleFill L.L:=by rw[hR'];simp
  obtain ⟨hP,hQ,hPc,hPi⟩:=actual_context_fat_chain_components C N hN L.L L.component L.connected L.bounded L.zero hL R hRG hRn hComp
  have hAtt:=actual_context_fat_chain_attached_from_actual_level C N G hPer hMu hAP hN L.L L.component L.connected L.bounded L.zero hL R hRG hRn hComp
  obtain ⟨Ws,hWc,hWne⟩:=actual_model_beta_window_chain_transfer C Vs hU hV hV0 hAL hBL hStep hDiff
  have hBsh:= (actual_context_child_bush_image C N L.L (fun j=>(hQ j).2.2.2.2.2)).2.1
  exact ⟨⟨C.J C.b,rfl,hα,hαEx,hαRep,hαK,U',V',hU,hV,Vs,hV0,hAL,hBL,hStep,hβmem,hCf,hVne,hDiff,
    hOpen,hBase,hBD,hBC,hNC,hxNe,hxK,R,hR₀,hRgeo,hTouch,hDis,hRstep,hNo,hComp,hNest,hWin,hCon,hSep,hBush,
    hP,hQ,hPc,hPi,hAtt,Ws,hWc,hWne,hBsh⟩⟩

end GeneralMultibrot.ActualDLContextFatBundle

/-
Actual normalized middle thin obstacle for a real two-stage
satellite inside the parent model. Its source is the complete
inverse component of the entire next physical bush, not a clipped
petal or symbolic cylinder. The reduced older return q is kept
separate from its q*k iterate and the fat-chain index t.
-/
module
public import GeneralMultibrot.ActualDLNormalizedThinBush
public import GeneralMultibrot.ActualDLRelativeBushPullback
public import GeneralMultibrot.ActualDLThinNeighborTransport
public import GeneralMultibrot.ActualDLPhysicalFullModelComponent
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualDLNormalizedThinBush GeneralMultibrot.ActualDLRelativeBushPullback
open GeneralMultibrot.ActualDLThinNeighborTransport GeneralMultibrot.ActualDLPhysicalFullModelComponent
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDLIteratedAttachment GeneralMultibrot.ActualDLPreimageAttachment
open GeneralMultibrot.ActualDLPhysicalFatComponents GeneralMultibrot.ActualDLAllInversePetals
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalBoettcher
namespace GeneralMultibrot.ActualDLModelThinComponents
set_option maxHeartbeats 2400000

/-- Actual thin middle obstacle at arbitrary positive chain index t
and positive reduced older-return depth k. This gives in particular
the two source thin obstacles at q and 2q when the long chosen s
is a multiple of q and exceeds 3q+5. -/
theorem actual_model_thin_obstacle {d q r k t:ℕ}(hd:2≤d)(hq:2≤q)(hr:2≤r)(hk:0<k)(ht:0<t)
    {c b a x y y':ℂ}(hc:c∈multibrotSet d)(hb:b∈multibrotSet d)
    (P:MarkedReturnData d q c)(C:MarkedReturnData d (q*r) c)
    (hSub:littleFill C.L⊆littleFill P.L)
    (J:ℂ≃ₜℂ)(hConj:∀z∈P.L.U,J ((criticalIter d c)^[q] z)=criticalIter d b (J z))
    (hImg:J ''littleFill P.L=filledJuliaSet d b)
    (L:LittleReturn d b r)
    (hLU:L.U=connectedComponentIn (((criticalIter d b)^[r])⁻¹' L.V) 0)
    (hLVc:IsPreconnected L.V)(hLVb:Bornology.IsBounded L.V)(hLVf:IsPreconnected L.Vᶜ)
    (hLSkip:∀z∈L.U,∀j:ℕ,0<j→j<r→(criticalIter d b)^[j] z≠0)
    (hL0:(0:ℂ)∈littleFill L)(hChildImg:J ''littleFill C.L=littleFill L)
    {A B D E:ℝ}
    (G:Level (n:=q*r) hd c y A B (criticalIter d c ''littleFill C.L))
    (N:Level (n:=r) hd b y' D E (criticalIter d b ''littleFill L))
    (hPer:ExactPeriodicPoint d c y q)(hMu:cycleMultiplier d c y q≠0)
    (hAP:(phaseAngle A)^(d^(q*r))=phaseAngle A)
    (hNper:ExactPeriodicPoint d b y' 1)(hNrep:1<‖cycleMultiplier d b y' 1‖)
    (hNP:(phaseAngle D)^(d^r)=phaseAngle D)
    (hNM : ∀ j : ℕ, 0 < j → (phaseAngle D)^(d^j) = phaseAngle D → r ≤ j)
    (haK:a∈littleFill P.L)(hxK:x∈littleFill P.L)
    (haFix:criticalIter d c a=a)(hx:criticalIter d c x=a)(hxa:x≠a)(haN:J a≠y')
    {R:ℕ→Set ℂ}{w:ℕ→ℂ}
    (hR0:R 0=littleFill P.L)
    (hRC:∀s,IsCompact (R s)∧IsConnected (R s))
    (hRN:∀s,(R s).Nontrivial)(hRG:∀s,R s⊆filledJuliaSet d c)
    (hF:∀s,criticalIter d c ''R (s+1)=R s)(hNo:∀s,c∉R s)
    (hTouch:∀s,R s∩R (s+1)={w s})(hw0:w 0=x):
    let Q:=⋃i:Fin r,(criticalIter d c)^[q*i.val] ''littleFill C.L
    ∃W:Set ℂ,W⊆R t∧IsCompact W∧IsConnected W∧IsPreconnected Wᶜ∧W.Nontrivial∧
      AttachedMarked hd c y W∧
      (∀z∈W,W=connectedComponentIn (((criticalIter d c)^[t+q*k])⁻¹'Q) z)∧
      ∃S T:RaySector hd c,S.x≠T.x∧S.x∈W∧T.x∈W∧R (t-1)⊆S.reg∧R (t+1)⊆T.reg∧
        Disjoint W S.reg∧Disjoint W T.reg∧closure S.reg∩W={S.x}∧closure T.reg∩W={T.x}∧
        Disjoint (R (t-1)) W∧Disjoint (R (t+1)) W:=by
  let f:=criticalIter d c
  let g:=criticalIter d b
  let K:=littleFill P.L
  let Q:=⋃i:Fin r,f^[q*i.val] ''littleFill C.L
  let Bmod:=⋃i:Fin r,g^[i.val] ''littleFill L
  let Emod:=g^[k] ⁻¹'Bmod
  let Ephys:=K∩J⁻¹'Emod
  have hq0:0<q:=by omega
  have hr0:0<r:=by omega
  have hNMu:cycleMultiplier d b y' 1≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hNrep).ne')
  have hBgeo:=actual_normalized_complete_satellite_bush hd hr hb hNper hNrep L hLU hLVc hLVb hLVf hLSkip hL0 N hNP hNM
  obtain ⟨hBc,hBp,hBf,hBn,hBG,hBM,hBb,hBA,hBNo⟩:=hBgeo
  change f a=a at haFix
  change f x=a at hx
  have hβFix:g (J a)=J a:=by
    change criticalIter d b (J a)=J a
    rw[←hConj a (littleFill_subset_U P.L haK)];exact congrArg J (Function.iterate_fixed haFix q)
  have hxPre:f^[q] x=a:=by
    calc
      f^[q] x=f^[q-1] (f x):=by rw[←iterate_succ_apply,show (q-1).succ=q by omega]
      _=a:=by rw[hx,Function.iterate_fixed haFix]
  have hX:g (J x)=J a:=by
    change criticalIter d b (J x)=J a
    rw[←hConj x (littleFill_subset_U P.L hxK)];exact congrArg J hxPre
  have hβG:J a∈filledJuliaSet d b:=hImg ▸ mem_image_of_mem _ haK
  have hβNo:J a∉Bmod:=hBNo _ hβFix haN
  have hβX:J a≠J x:=fun he=>hxa (J.injective he).symm
  have hThin:=actual_thin_bush_distinct_beta_contacts hb N.avoidOrbit hr0 hNper hNMu N.gap.1 hNP hBc hBp hBf hBn hBG hBM hBb hBA
    hβG hβFix hβNo hX hβX k hk
  obtain ⟨hEmc,hEmp,hEmf,hEmn,hEmG,hEmA,S',T',hST',hSa,hTx,hS',hT',hSD',hTD',hSCl',hTCl'⟩:=hThin
  have hBmodel:IsCompact Bmod∧IsConnected Bmod∧IsPreconnected Bmodᶜ:=⟨hBc,hBp,hBf⟩
  obtain ⟨hQK,hQImg,hQC,hQP,hQf,hQn,hQG,hQA⟩:=actual_zero_relative_bush hd hq0 hr hc P C hSub J hConj hImg L hChildImg G hPer hMu hAP hBmodel
  obtain ⟨hKc,hKp,hKf,_⟩:=actual_little_fill_geometry hd hq0 P.L P.component P.bounded P.full P.skip P.zero
  have hRet:=actual_return_image_little_fill hd P.L P.component P.connected P.bounded P.zero
  have hInv:MapsTo (f^[q]) K K:=fun _ hz=>littleFill_return_invariant P.L hz
  have hOld:∀z∈K,K=connectedComponentIn ((f^[q*k])⁻¹'K) z:=by
    intro z hz
    have h:=actual_periodic_little_phase_iterated_component hd hq0 P.L hKp hRet (q*k) 0 z (by simpa using hz)
    simpa only[iterate_zero,image_id,zero_add,actual_return_cycle_image P.L hRet] using h
  have hMcomp:∀z∈Emod,Emod=connectedComponentIn ((g^[k])⁻¹'(J ''Q)) z:=by
    intro z hz
    rw[hQImg]
    exact (hEmp.isPreconnected.connectedComponentIn hz).symm
  obtain ⟨hEK,hEImg,hEc,hEp,hEf,hEn,hEcomp⟩:=actual_full_model_component_pullback hd hKc hQK hQC hQf
    J.continuous.continuousOn J.injective.injOn hImg hInv (fun z hz=>hConj z (littleFill_subset_U P.L hz)) hOld hEmG hEmn hMcomp
  have hJ0R:J ''R 0⊆filledJuliaSet d b:=by rw[hR0,hImg]
  have hE0:Ephys⊆R 0:=hR0.symm ▸ hEK
  have hRFull:IsPreconnected (R 0)ᶜ:=hR0.symm ▸ hKf
  let W:=R t∩(f^[t])⁻¹'Ephys
  have hOut:=actual_thin_neighbor_transport (t:=t) hc hb hRC hRN hRG hF hNo hRFull hTouch hw0 hx ht hE0 hEc hEp hEf hEn hEcomp
    hQC hQP hQf hQn hQG hQA G.avoidOrbit G.pos hPer hMu G.gap.1 hAP J hJ0R hEImg S' T' hS' hT' hST'
    hSD' hTD' hSCl' hTCl' hSa hTx
  exact ⟨W,inter_subset_left,hOut⟩

end GeneralMultibrot.ActualDLModelThinComponents

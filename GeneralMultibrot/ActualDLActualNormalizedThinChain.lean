/-
Actual second normalized return derived from the genuine first
model's two nested little returns. The entire central third-level
bouquet and every requested middle thin inverse component follow
without an assumed second hybrid chart or intrinsic point period.
-/
module
public import GeneralMultibrot.ActualDLFullNormalizedParentChart
public import GeneralMultibrot.ActualDLRelativeModelLevel
public import GeneralMultibrot.ActualDLModelThinComponents
public import GeneralMultibrot.ActualGRModelPhaseTransport
@[expose] public section
noncomputable section
open Set Function Topology Complex
open GeneralMultibrot.ActualDLFullNormalizedParentChart GeneralMultibrot.ActualDLRelativeModelLevel
open GeneralMultibrot.ActualDLModelThinComponents GeneralMultibrot.ActualDLNormalizedThinBush
open GeneralMultibrot.ActualDLRelativeBushPullback GeneralMultibrot.ActualDLStageGeometry
open GeneralMultibrot.ActualDLPreimageAttachment GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualGRModelPhaseTransport GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualRawPhaseCapture GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualDLActualNormalizedThinChain
set_option maxHeartbeats 2500000

theorem actual_normalized_thin_chain_from_returns {d q r:ℕ}(hd:2≤d)(hq:2≤q)(hr:2≤r)
    {c a x y:ℂ}(hc:c∈RepellingInfinite d)
    (P₀:MarkedReturnData d q c)(C:MarkedReturnData d (q*r) c)
    (hSub:littleFill C.L⊆littleFill P₀.L){A B:ℝ}
    (G:Level (n:=q*r) hd c y A B (criticalIter d c ''littleFill C.L))
    (hPer:ExactPeriodicPoint d c y q)
    (hAP:(phaseAngle A)^(d^(q*r))=phaseAngle A)
    (hAM:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→q*r≤j)
    (haK:a∈littleFill P₀.L)(hxK:x∈littleFill P₀.L)
    (haFix:criticalIter d c a=a)(hx:criticalIter d c x=a)(hxa:x≠a)
    {R:ℕ→Set ℂ}{w:ℕ→ℂ}
    (hR0:R 0=littleFill P₀.L)
    (hRC:∀s,IsCompact (R s)∧IsConnected (R s))
    (hRN:∀s,(R s).Nontrivial)(hRG:∀s,R s⊆filledJuliaSet d c)
    (hF:∀s,criticalIter d c ''R (s+1)=R s)(hNo:∀s,c∉R s)
    (hTouch:∀s,R s∩R (s+1)={w s})(hw0:w 0=x):
    let Q:=⋃i:Fin r,(criticalIter d c)^[q*i.val] ''littleFill C.L
    (Q⊆littleFill P₀.L∧IsCompact Q∧IsConnected Q∧IsPreconnected Qᶜ∧Q.Nontrivial∧Q⊆filledJuliaSet d c∧AttachedMarked hd c y Q)∧
    ∀k t:ℕ,0<k→0<t→
      ∃W:Set ℂ,W⊆R t∧IsCompact W∧IsConnected W∧IsPreconnected Wᶜ∧W.Nontrivial∧
        AttachedMarked hd c y W∧
        (∀z∈W,W=connectedComponentIn (((criticalIter d c)^[t+q*k])⁻¹'Q) z)∧
        ∃S T:RaySector hd c,S.x≠T.x∧S.x∈W∧T.x∈W∧R (t-1)⊆S.reg∧R (t+1)⊆T.reg∧
          Disjoint W S.reg∧Disjoint W T.reg∧closure S.reg∩W={S.x}∧closure T.reg∩W={T.x}∧
          Disjoint (R (t-1)) W∧Disjoint (R (t+1)) W:=by
  let f:=criticalIter d c
  have hq0:0<q:=by omega
  have hr0:0<r:=by omega
  obtain ⟨P,b,J,α,hP,hb,hJ0,hConj,hImg,hα,hSlope⟩:=actual_full_parent_chart_exists hd hq0 hc P₀
  have hSub':littleFill C.L⊆littleFill P.L:=hP.symm ▸ hSub
  obtain ⟨D,E,L,hLU,hLVc,hLVb,hLVf,hLSkip,hL0,hLImg,⟨N⟩,hNP,hNM,_⟩:=
    actual_relative_model_level hd hq0 hr hc hb P C hSub' J hJ0 hConj hImg G hPer hAP hAM
  let y₀:=f^[q-1] y
  have hyF:f y₀=y:=by
    change f (f^[q-1] y)=y
    rw[←iterate_succ_apply' f,show (q-1).succ=q by omega]
    exact hPer.periodic.2
  have hy₀C:y₀∈littleFill C.L:=by
    have hFull:=actual_first_phase_fill_full_preimage hd G.pos C.L C.component C.zero
    rw[←hFull]
    change f y₀∈f ''littleFill C.L
    rw[hyF];exact G.oldPoint
  have hy₀P:y₀∈littleFill P.L:=hSub' hy₀C
  have hy₀Per:ExactPeriodicPoint d c y₀ q:=exact_periodic_shift hPer (q-1)
  have hy₀Ex:ExactPeriodicPoint d c y₀ (q*1):=by simpa using hy₀Per
  have hNper:ExactPeriodicPoint d b (J y₀) 1:=actual_model_exact_point_period hq0 one_pos P hy₀P hy₀Ex J hConj
  have hNrep:1<‖cycleMultiplier d b (J y₀) 1‖:=hb.2.1 _ _ hNper.periodic
  have hMu:cycleMultiplier d c y q≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans (hc.2.1 _ _ hPer.periodic)).ne')
  have haN:J a≠J y₀:=by
    intro h
    have he:a=y₀:=J.injective h
    have hh:IsPeriodicPt f 1 y₀:=by change f^[1] y₀=y₀;rw[←he,iterate_one];exact haFix
    have hm:=hh.minimalPeriod_le one_pos
    rw[hy₀Per.2] at hm
    omega
  have hBgeo:=actual_normalized_complete_satellite_bush hd hr hb.1 hNper hNrep L hLU hLVc hLVb hLVf hLSkip hL0 N hNP hNM
  obtain ⟨hBc,hBp,hBf,_,_,_,_,_,_⟩:=hBgeo
  obtain ⟨hQK,hQImg,hQC,hQp,hQf,hQn,hQG,hQA⟩:=actual_zero_relative_bush hd hq0 hr hc.1 P C hSub' J hConj hImg
    L hLImg.symm G hPer hMu hAP ⟨hBc,hBp,hBf⟩
  refine ⟨⟨hP ▸ hQK,hQC,hQp,hQf,hQn,hQG,hQA⟩,?_⟩
  intro k t hk ht
  exact actual_model_thin_obstacle hd hq hr hk ht hc.1 hb.1 P C hSub' J hConj hImg L hLU hLVc hLVb hLVf hLSkip hL0
    hLImg.symm G N hPer hMu hAP hNper hNrep hNP hNM (hP.symm ▸ haK) (hP.symm ▸ hxK) haFix hx hxa haN
    (hR0.trans hP.symm) hRC hRN hRG hF hNo hTouch hw0

end GeneralMultibrot.ActualDLActualNormalizedThinChain

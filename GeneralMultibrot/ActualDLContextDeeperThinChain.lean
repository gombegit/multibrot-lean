/-
Derive the genuine third-level thin inverse obstacle geometry
in the SAME first normalized old-phase Context, from two
actual nested satellite child returns and the physical model
fat chain. The second normalization is constructed internally;
the full physical refined target flower is exactly the selected
central middle-petal bouquet.
-/
module
public import GeneralMultibrot.ActualDLActualNormalizedThinChain
public import GeneralMultibrot.ActualDLDeeperRelativeLevel
public import GeneralMultibrot.ActualDLPositiveRelativeBush
public import GeneralMultibrot.ActualDLContextPhysicalThinObstacle
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.ActualDLActualNormalizedThinChain GeneralMultibrot.ActualDLDeeperRelativeLevel
open GeneralMultibrot.ActualDLPositiveRelativeBush GeneralMultibrot.ActualDLContextPhysicalThinObstacle
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLPhysicalFatWindowContacts
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDLPreimageAttachment GeneralMultibrot.ActualGRModelPhaseTransport
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualRawPhaseCapture
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalBoettcher
namespace GeneralMultibrot.ActualDLContextDeeperThinChain
set_option maxHeartbeats 2800000

theorem actual_context_deeper_thin_chain {d p q r:ℕ}{hd:2≤d}{c a α x y:ℂ}
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    (C:Context d p q hd c a)(hc:c∈RepellingInfinite d)(ha:a∈RepellingInfinite d)
    (hq:2≤q)(hr:2≤r)
    (N:MarkedReturnData d (p*q) c)(Z:MarkedReturnData d (p*(q*r)) c)
    (hN:littleFill N.L⊆littleFill C.P.L)(hZ:littleFill Z.L⊆littleFill N.L)
    (L:MarkedReturnData d q a)(hL:C.J ''littleFill N.L=littleFill L.L)
    {A B:ℝ}(G:Level (n:=p*(q*r)) hd c y A B (criticalIter d c ''littleFill Z.L))
    (hPer:ExactPeriodicPoint d c y (p*q))
    (hAP:(phaseAngle A)^(d^(p*(q*r)))=phaseAngle A)
    (hAM:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p*(q*r)≤j)
    (hαK:α∈littleFill L.L)(hxK:x∈littleFill L.L)
    (hαFix:criticalIter d a α=α)(hx:criticalIter d a x=α)(hxne:x≠α)
    {R:ℕ→Set ℂ}{w:ℕ→ℂ}
    (hR0:R 0=littleFill L.L)(hRC:∀s,IsCompact (R s)∧IsConnected (R s))
    (hRN:∀s,(R s).Nontrivial)(hRG:∀s,R s⊆filledJuliaSet d a)
    (hF:∀s,criticalIter d a ''R (s+1)=R s)(hNo:∀s,a∉R s)
    (hTouch:∀s,R s∩R (s+1)={w s})(hw0:w 0=x):
    let Q:=⋃j:Fin r,(criticalIter d c)^[(q*r-1+q*j.val)*p+C.i.val+1] ''littleFill Z.L
    let P:ℕ→Set ℂ:=fun t=>C.H.symm ''R t
    (Q⊆C.K∧IsCompact Q∧IsConnected Q∧IsPreconnected Qᶜ∧Q.Nontrivial∧Q⊆filledJuliaSet d c∧AttachedMarked hd c y Q)∧
    ∀k t:ℕ,0<k→0<t→
      ∃W:Set ℂ,W⊆P t∧W⊆C.K∧IsCompact W∧IsConnected W∧IsPreconnected Wᶜ∧W.Nontrivial∧
        AttachedMarked hd c y W∧
        (∀z∈W,W=connectedComponentIn (((criticalIter d c)^[p*(t+q*k)])⁻¹'Q) z)∧
        ∃S T:RaySector hd c,S.x≠T.x∧S.x∈W∧T.x∈W∧P (t-1)⊆S.reg∧P (t+1)⊆T.reg∧
          Disjoint W S.reg∧Disjoint W T.reg∧closure S.reg∩W={S.x}∧closure T.reg∩W={T.x}∧
          Disjoint (P (t-1)) W∧Disjoint (P (t+1)) W:=by
  let f:=criticalIter d c
  let g:=criticalIter d a
  let z₀:=f^[p-1] y
  have hq0:0<q:=by omega
  have hr0:0<r:=by omega
  obtain ⟨Z',A',B',hZ',⟨G'⟩,hAP',hAM',_⟩:=
    actual_deeper_relative_model_level hd C.hp hq0 hr E hE hc ha C.P N Z hN hZ C.J C.J0 C.conj C.img G hPer hAP hAM
  have hz₀:z₀∈littleFill C.P.L:=by
    obtain ⟨u,hu,he⟩:=G.oldPoint
    have huP: u∈littleFill C.P.L:=hN (hZ hu)
    change f^[p-1] y∈littleFill C.P.L
    rw[←he,←iterate_succ_apply,show (p-1).succ=p by have:=C.hp;omega]
    exact littleFill_return_invariant C.P.L huP
  have hzPer:ExactPeriodicPoint d c z₀ (p*q):=exact_periodic_shift hPer (p-1)
  have hPer':ExactPeriodicPoint d a (C.J z₀) q:=actual_model_exact_point_period C.hp hq0 C.P hz₀ hzPer C.J C.conj
  have hZL:littleFill Z'.L⊆littleFill L.L:=by
    rw[hZ',←hL]
    exact image_mono hZ
  obtain ⟨hQmod,hThin⟩:=
    actual_normalized_thin_chain_from_returns hd hq hr ha L Z' hZL G' hPer' hAP' hAM' hαK hxK hαFix hx hxne
      hR0 hRC hRN hRG hF hNo hTouch hw0
  have hMu:cycleMultiplier d c y (p*q)≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans (hc.2.1 _ _ hPer.periodic)).ne')
  obtain ⟨hQK,hQImg₀,hQc,hQp,hQf,hQn,hQG,hQA⟩:=
    actual_positive_relative_bush hd C.hp hq0 hr0 hc.1 C.P Z (hZ.trans hN) C.J C.conj C.img Z'.L
      Z'.component Z'.connected Z'.bounded Z'.zero hZ'.symm G hPer hMu hAP hQmod.2.2.1 C.i
  let Q:=⋃j:Fin r,f^[(q*r-1+q*j.val)*p+C.i.val+1] ''littleFill Z.L
  let Qmod:=⋃j:Fin r,g^[q*j.val] ''littleFill Z'.L
  have hQImg:C.H ''Q=Qmod:=(Set.image_congr (fun z hz=>C.eq (C.Ksub (hQK hz)))).trans hQImg₀
  refine ⟨⟨hQK,hQc,hQp,hQf,hQn,hQG,hQA⟩,?_⟩
  intro k t hk ht
  obtain ⟨W,hWR,hWc,hWp,hWf,hWn,hWA,hWcomp,S',T',hne,hS,hT,hMinus,hPlus,hDS,hDT,hCS,hCT,_,_⟩:=hThin k t hk ht
  have ht₀:t-1+1=t:=by omega
  have hI:R (t-1)∩R t={w (t-1)}:=by simpa only[ht₀] using hTouch (t-1)
  have hI':R (t+1)∩R t={w t}:=by rw[inter_comm,hTouch]
  obtain ⟨hWP,hWK,hWImg,hWc',hWp',hWf',hWn',hWA',hWcomp',hSides⟩:=
    actual_context_thin_obstacle C hQK hQc hQp hQf hQn hQA G.avoidOrbit G.pos hPer hMu G.gap.1 hAP
      hWR hWn (hWR.trans (hRG t)) (by rw[hQImg];exact hWcomp) (hRG t) (hRG (t-1)) (hRG (t+1))
      (hRC t).1 (hRC t).2 (hRC (t-1)).1 (hRC (t-1)).2 (hRC (t+1)).1 (hRC (t+1)).2
      hI hI' S' T' hne hS hT hMinus hPlus hDS hDT hCS hCT
  exact ⟨C.H.symm ''W,hWP,hWK,hWc',hWp',hWf',hWn',hWA',hWcomp',hSides⟩

end GeneralMultibrot.ActualDLContextDeeperThinChain

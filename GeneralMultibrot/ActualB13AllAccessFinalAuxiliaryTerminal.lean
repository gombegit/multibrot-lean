/-  At Side depth s an access κ<p(s+1) arrives at the parent
divider by its recursively retained reference, then follows
the actual unrotated final β_sκ to the CHILD divider, and
finally the SAME stable terminal landing connector as true E.
No extra high connector or next-stage grid is inserted. -/
module
public import GeneralMultibrot.ActualB13PairedAllAccessAuxiliaryReference
public import GeneralMultibrot.ActualB13AuxiliaryReferenceAttachSameFixedTerminal
public import GeneralMultibrot.ActualB13AllAccessCanonicalRotation
public import GeneralMultibrot.ActualB13CalibratedForwardArmCmp
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalBoettcher (globalChi)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 6500000

theorem actual_all_access_final_auxiliary_terminal
    {d:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb Hphys m H C Hlink C' Cx:ℝ}
    {Ta:Tower hd a bound Ba}{Tb:Tower hd b bound Bb}{ha:a∈RepellingInfinite d}{hb:b∈RepellingInfinite d}
    {Va:RetainedB8Tower Ta ha Hphys m H C}{Vb:RetainedB8Tower Tb hb Hphys m H C}
    {XA:RetainedB8Cross Va Hlink C' Cx}{XB:RetainedB8Cross Vb Hlink C' Cx}
    (Sa:StableRankTerminalFamily Va)(Sb:StableRankTerminalFamily Vb)
    {EmaxA KshiftA EmaxB KshiftB:ℝ}(s:ℕ)
    (RA:CommonAngleNativeRankStage XA EmaxA KshiftA s (Sa.seedAngle s))
    (RB:CommonAngleNativeRankStage XB EmaxB KshiftB s (Sb.seedAngle s))
    (hp:Ta.p (s+1)=Tb.p (s+1))
    (hPhase:phaseAngle (Sa.seedAngle s)=phaseAngle (Sb.seedAngle s))
    (κ:Fin (Ta.p (s+1)))
    (z:ℤ)(hA:(Tb.cell (s+1)).A=(Ta.cell (s+1)).A+z)
    (hB:(Tb.cell (s+1)).B=(Ta.cell (s+1)).B+z)
    (hRanks:∀k,RB.census.Uall k=RA.census.Uall k+z∧RB.census.Vall k=RA.census.Vall k+z)
    {δ B:ℝ}(hδ:0<δ)(F:ℂ≃ₜℂ)
    (hF:MapsTo F (finitePostcritical d a (Ta.p (s+1)))ᶜ (finitePostcritical d b (Ta.p (s+1)))ᶜ)
    (hOuter:∀t≥δ,∀θ:ℝ,F (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))
    {ι:Type}(X Y:ι→ℂ)(Θ:ι→ℝ)(L R:Fin d→ι)(u:ι)
    (hL:∀k,X (L k)=(criticalIter d a)^[κ.val] (RA.census.v k)∧
      Y (L k)=(criticalIter d b)^[κ.val] (RB.census.v k)∧
      phaseAngle ((d:ℝ)^κ.val*RA.census.Uall k)=phaseAngle (Θ (L k)))
    (hR:∀k,X (R k)=(criticalIter d a)^[κ.val] (RA.census.w k)∧
      Y (R k)=(criticalIter d b)^[κ.val] (RB.census.w k)∧
      phaseAngle ((d:ℝ)^κ.val*RA.census.Vall k)=phaseAngle (Θ (R k)))
    (hSeed:X u=(criticalIter d a)^[κ.val] (Ta.cell (s+2)).y∧
      Y u=(criticalIter d b)^[κ.val] (Tb.cell (s+2)).y∧
      phaseAngle ((d:ℝ)^κ.val*Sa.seedAngle s)=phaseAngle (Θ u))
    (hArm:∀v:ι,∀θ:ℝ,phaseAngle θ=phaseAngle (Θ v)→
      Lnd (finitePostcritical d b (Ta.p (s+1)))ᶜ (F∘highPhysicalArm hd a (X v) δ 0 θ)
        (highPhysicalArm hd b (Y v) δ 0 θ))
    (hE:Lnd (finitePostcritical d b (Ta.p (s+1)))ᶜ
      (F∘forwardAccess d a (join (highPhysicalArm hd a (Ta.cell (s+2)).y δ B (Sa.seedAngle s)) (Sa.terminal s).base.g) (κ.val+1))
      (forwardAccess d b (join (highPhysicalArm hd b (Tb.cell (s+2)).y δ B (Sa.seedAngle s)) (Sb.terminal s).base.g) (κ.val+1)))
    {p q:ℂ}{Ref Ref':ℝ→ℂ}
    (hRef:FullPath (finitePostcritical d a (Ta.p (s+1)))ᶜ p (phaseDivider Ta s (actualChildParent Ta s κ)) Ref)
    (hRef':FullPath (finitePostcritical d b (Ta.p (s+1)))ᶜ q
      (phaseDivider Tb s (actualChildParent Tb s (Fin.cast hp κ))) Ref')
    (hRC:Lnd (finitePostcritical d b (Ta.p (s+1)))ᶜ (F∘Ref) Ref'):
    let β:=actualCommonStageBridgePath RA κ
    let β':=actualCommonStageBridgePath RB (Fin.cast hp κ)
    let Etilde:=join (join Ref β) ((criticalIter d a)^[κ.val]∘(Sa.terminal s).base.g)
    let Etilde':=join (join Ref' β') ((criticalIter d b)^[κ.val]∘(Sb.terminal s).base.g)
    LandedPath (finitePostcritical d a (Ta.p (s+1)))ᶜ p (criticalOrbit d a (κ.val+1)) Etilde∧
      LandedPath (finitePostcritical d b (Ta.p (s+1)))ᶜ q (criticalOrbit d b (κ.val+1)) Etilde'∧
      Lnd (finitePostcritical d b (Ta.p (s+1)))ᶜ (F∘Etilde) Etilde':=by
  intro β β' Etilde Etilde'
  let i:=actualChildParent Ta s κ
  let j:=actualChildOrdinal Ta s κ
  let v':Fin (Tb.p (s+1)):=Fin.cast hp κ
  let i':=actualChildParent Tb s v'
  let j':=actualChildOrdinal Tb s v'
  have hi:Ta.child s i j=κ:=actualChildParentOrdinal _ _ _
  have hi':Tb.child s i' j'=v':=actualChildParentOrdinal _ _ _
  have hAbs:(Ta.child s i j).val=(Tb.child s i' j').val:=by rw[hi,hi'];rfl
  have hβC':=actual_common_stage_paired_literal_bridge_one_dictionary RA RB i j i' j' hAbs hPhase z hA hB hRanks
    hδ F hF hOuter X Y Θ L R u
    (by simpa only[hi,hi',v',Fin.val_cast] using hL)
    (by simpa only[hi,hi',v',Fin.val_cast] using hR)
    (by simpa only[hi,hi',v',Fin.val_cast] using hSeed) hArm
  have hβC:Lnd (finitePostcritical d b (Ta.p (s+1)))ᶜ (F∘β) β':=by
    simpa only[β,β',actualCommonStageBridgePath,hi,hi',v',Fin.val_cast] using hβC'
  have hβ:FullPath (finitePostcritical d a (Ta.p (s+1)))ᶜ
      (phaseDivider Ta s i) ((criticalIter d a)^[κ.val] (Ta.cell (s+2)).y) β:=by
    simpa only[β,phaseDivider,Nat.add_assoc] using
      ((actualCommonStageBridgePath_safe RA κ).mono
        (compl_subset_compl.2 (finitePostcritical_subset_positive d a (Ta.p (s+1)))))
  have hβ':FullPath (finitePostcritical d b (Ta.p (s+1)))ᶜ
      (phaseDivider Tb s i') ((criticalIter d b)^[κ.val] (Tb.cell (s+2)).y) β':=by
    have H:=actualCommonStageBridgePath_safe RB v'
    simpa only[β',v',phaseDivider,Nat.add_assoc,Fin.val_cast] using
      (H.mono (compl_subset_compl.2 (finitePostcritical_subset_positive d b (Ta.p (s+1)))))
  have hCon:=(hRef.cat hβ)
  have hCon':=(hRef'.cat hβ')
  have hConC:Lnd (finitePostcritical d b (Ta.p (s+1)))ᶜ
      (F∘join Ref β) (join Ref' β'):=by
    rw[comp_join_eq]
    exact hRC.cat hβC (congrArg F (hRef.2.2.2.trans hβ.2.2.1.symm))
  have hPerA:=(actual_next_state_anchor hd (Ta.qBound (s+1)).1 (Ta.yPeriod (s+1))
    (Ta.L (s+1)) (Ta.L (s+2)) (Ta.cell (s+1)) (Ta.cell (s+2))).1.periodic.2
  have hPerB:=(actual_next_state_anchor hd (Tb.qBound (s+1)).1 (Tb.yPeriod (s+1))
    (Tb.L (s+1)) (Tb.L (s+2)) (Tb.cell (s+1)) (Tb.cell (s+2))).1.periodic.2
  have hLandB:Sa.seedAngle s∈landingAngles d hd b (Tb.cell (s+2)).y:=by
    change Tendsto (GeneralMultibrot.DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (Sa.seedAngle s))) _ _
    rw[hPhase]
    exact Sb.seedLand s
  have hLa:=GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands (k:=κ.val) hd ha.1 (Sa.seedLand s)
  have hLb:=GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands (k:=κ.val) hd hb.1 hLandB
  have H:=hArm u ((d:ℝ)^κ.val*Sa.seedAngle s) hSeed.2.2
  rw[hSeed.1,hSeed.2.1] at H
  have hArm₀:=actual_paired_high_arm_base_change hd ha.1 hb.1 (A₀':=B)
    hδ le_rfl le_rfl hLa hLb F hF hOuter H
  have hArmE:=actual_calibrated_forward_high_arm_Cmp hd ha.1 hb.1 hδ le_rfl hLa hLb rfl F hF hOuter hArm₀
  have hGb:LandedPath (horizonPunctures d b (Ta.p (s+1)))ᶜ (Tb.cell (s+2)).y
      (criticalOrbit d b 1) (Sb.terminal s).base.g:=by rw[hp];exact (Sb.terminal s).base.proper
  exact actual_attach_same_fixed_terminal_to_auxiliary_access ha hb
    (Ta.p_pos (s+1)) (Tb.p_pos (s+1)) hPerA hPerB hδ (Sa.seedLand s) hLandB
    (Sa.terminal s).base.proper hGb κ F hF hArmE hE hCon hCon' hConC

end GeneralMultibrot.ActualNormalizedFilledEnd

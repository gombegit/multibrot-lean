/-  From a SINGLE calibrated finite original dictionary and true
E comparison, derive every field of the actual coarse Side.Cmp.
Canonical complete ranks are reused for all rotations, the fixed
seed is reused for E and terminal Eaux, root classes follow from
one registered ray, and w follows from shared physical τ. -/
module
public import GeneralMultibrot.ActualB13CanonicalRankDictionaryAllRotations
public import GeneralMultibrot.ActualB13LiteralRootRegistryInit
public import GeneralMultibrot.ActualB13SideWFromSharedTau
public import GeneralMultibrot.ActualB13StableTrueESideSafety
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ActualB14PieceQc GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 9000000

theorem actual_cmp_from_canonical_finite_dictionary
    {d J N:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb Hphys m H C Hlink C' Cx:ℝ}
    {Ta:Tower hd a bound Ba}{Tb:Tower hd b bound Bb}{ha:a∈RepellingInfinite d}{hb:b∈RepellingInfinite d}
    {Va:RetainedB8Tower Ta ha Hphys m H C}{Vb:RetainedB8Tower Tb hb Hphys m H C}
    {XA:RetainedB8Cross Va Hlink C' Cx}{XB:RetainedB8Cross Vb Hlink C' Cx}
    {EmaxA KshiftA EmaxB KshiftB:ℝ}
    (Sa:StableRankTerminalFamily Va)(Sb:StableRankTerminalFamily Vb)
    (hp:∀n,Ta.p n=Tb.p n)(hq:∀n,Ta.q n=Tb.q n)
    (hPhase:∀n,phaseAngle (Sa.seedAngle n)=phaseAngle (Sb.seedAngle n))
    (v:∀n,ℕ→Fin (Ta.q (n+1)))
    (RA:∀n κ,CommonAngleNativeRankStage XA EmaxA KshiftA n (rotatedCommonSeed Ta Sa.seedAngle n (v n κ)))
    (RB:∀n κ,CommonAngleNativeRankStage XB EmaxB KshiftB n
      (rotatedCommonSeed Tb Sb.seedAngle n (Fin.cast (hq (n+1)) (v n κ))))
    (TA:∀n,CommonAngleNativeRankStage XA EmaxA KshiftA n (Sa.seedAngle n))
    (TB:∀n,CommonAngleNativeRankStage XB EmaxB KshiftB n (Sb.seedAngle n))
    {l:ℕ}{r Λ R Csize δ:ℝ}
    (BC:ActualSideCombinatorics Ta.p l bound δ)
    (U:ActualGeneralSide hd a Ta.p l r Λ R Csize δ)(V:ActualGeneralSide hd b Ta.p l r Λ R Csize δ)
    (hr:1<r)(hΛ:r≤Λ)
    (hShareA:ActualSharedTau U)(hShareB:ActualSharedTau V)
    (hRootA:ActualRootSharedLow U)(hRootB:ActualRootSharedLow V)
    {ARoot:ℝ}(hRa:ARoot∈landingAngles d hd a (Ta.cell 1).y)
    (hRb:ARoot∈landingAngles d hd b (Tb.cell 1).y)
    (hEA:∀j k,U.E j k=actualStableTrueE Sa δ Sa.seedAngle (l*j) k)
    (hEB:∀j k,V.E j k=actualStableTrueE Sb δ Sa.seedAngle (l*j) k)
    (hAuxA:∀j k,U.Eaux j k=actualLiteralAllAccessEaux (δ:=δ) Sa RA TA (actualLiteralRootInit Ta δ ARoot) (l*j) k)
    (hAuxB:∀j k,V.Eaux j k=actualLiteralAllAccessEaux (δ:=δ) Sb RB TB (actualLiteralRootInit Tb δ ARoot) (l*j) k)
    (F:ℂ≃ₜℂ)(hF:ActualSideQC F)
    (hM:∀n≤l*J,Ta.p (n+1)≤N)
    (hMark:∀k<N,F (actualSideMark d a k)=actualSideMark d b k)
    (hExt:∀t≥δ,∀θ:ℝ,F (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))
    (hRoot:∀i<Ta.p 0,Lnd (finitePostcritical d b N)ᶜ
      (F∘highPhysicalArm hd a ((criticalIter d a)^[i] (Ta.cell 1).y) δ 0 ((d:ℝ)^i*ARoot))
      (highPhysicalArm hd b ((criticalIter d b)^[i] (Tb.cell 1).y) δ 0 ((d:ℝ)^i*ARoot)))
    {ι:Type}(X Y:ι→ℂ)(Θ:ι→ℝ)
    (hArm:∀u:ι,∀θ:ℝ,phaseAngle θ=phaseAngle (Θ u)→
      Lnd (finitePostcritical d b N)ᶜ (F∘highPhysicalArm hd a (X u) δ 0 θ)
        (highPhysicalArm hd b (Y u) δ 0 θ))
    (hRank:∀n≤l*J,∀e<Ta.p (n+1),
      ∃z:ℤ,(Tb.cell (n+1)).A=(Ta.cell (n+1)).A+z∧
        (Tb.cell (n+1)).B=(Ta.cell (n+1)).B+z∧
        (∀q,(TB n).census.Uall q=(TA n).census.Uall q+z∧
          (TB n).census.Vall q=(TA n).census.Vall q+z)∧
        ∃L R:Fin d→ι,
        (∀q,X (L q)=(criticalIter d a)^[e] ((TA n).census.v q)∧
          Y (L q)=(criticalIter d b)^[e] ((TB n).census.v q)∧
          phaseAngle ((d:ℝ)^e*(TA n).census.Uall q)=phaseAngle (Θ (L q)))∧
        (∀q,X (R q)=(criticalIter d a)^[e] ((TA n).census.w q)∧
          Y (R q)=(criticalIter d b)^[e] ((TB n).census.w q)∧
          phaseAngle ((d:ℝ)^e*(TA n).census.Vall q)=phaseAngle (Θ (R q))))
    (hSeed:∀n<l*J,∀e<Ta.p (n+2),∃u:ι,
      X u=(criticalIter d a)^[e] (Ta.cell (n+2)).y∧
      Y u=(criticalIter d b)^[e] (Tb.cell (n+2)).y∧
      phaseAngle ((d:ℝ)^e*Sa.seedAngle n)=phaseAngle (Θ u))
    (hDeepSeed:∀e<Ta.p (l*J+1),∃u:ι,
      X u=(criticalIter d a)^[e] (Ta.cell (l*J+2)).y∧
      Y u=(criticalIter d b)^[e] (Tb.cell (l*J+2)).y∧
      phaseAngle ((d:ℝ)^e*Sa.seedAngle (l*J))=phaseAngle (Θ u))
    (hE:∀n≤l*J,∀k<Ta.p (n+1),
      Lnd (finitePostcritical d b (Ta.p (n+1)))ᶜ
        (F∘actualStableTrueE Sa δ Sa.seedAngle n k) (actualStableTrueE Sb δ Sa.seedAngle n k)):
    (∀k<Ta.p (l*J+1),F (actualSideMark d a k)=actualSideMark d b k)∧
    ∀j≤J,∀k<Ta.p (l*j+1),
      Lnd (finitePostcritical d b (Ta.p (l*j+1)))ᶜ (F∘U.E j k) (V.E j k)∧
      Lnd (finitePostcritical d b (Ta.p (l*j+1)))ᶜ (F∘U.Eaux j k) (V.Eaux j k)∧
      ∀k'<Ta.p (l*j+1),k%Ta.p (l*j)=k'%Ta.p (l*j)→
        Lnd (finitePostcritical d b (Ta.p (l*J+1)))ᶜ (F∘U.w j k k') (V.w j k k'):=by
  let Aa:=fun n k=>rotatedCommonSeed Ta Sa.seedAngle n (v n k)
  let Ab:=fun n k=>rotatedCommonSeed Tb Sb.seedAngle n (Fin.cast (hq (n+1)) (v n k))
  have hRankAll:=actual_canonical_raw_dictionary_all_native_rotations Sa Sb Aa Ab RA RB TA TB X Y Θ hRank
  have hBoth:=actual_same_finite_dictionary_for_fixed_and_ALL_access_auxiliary_references hp hq
    Sa.seedAngle Sb.seedAngle hPhase v RA RB X Y Θ hSeed hDeepSeed
    (fun n hn k hk=>hRankAll n hn.le k)
  have hTerminal:=actual_terminal_rank_dictionary_from_complete_native_ranks Sa Sb Aa Ab RA RB TA TB X Y Θ
    hPhase hBoth.1 (fun n hn k hk=>hRankAll n hn k)
  have hInitA(k:ℕ)(hk:k<Ta.p 1):FullPath (finitePostcritical d a N)ᶜ (actualSideStart hd a δ k)
      (phaseDivider Ta 0 ⟨k%Ta.p 0,Nat.mod_lt _ (Ta.p_pos _)⟩) (actualLiteralRootInit Ta δ ARoot k):=
    (actual_literal_root_init_full Ta ha BC.δpos hRa k).mono
      (compl_subset_compl.2 (finitePostcritical_subset_positive _ _ _))
  have hInitB(k:ℕ)(hk:k<Ta.p 1):FullPath (finitePostcritical d b N)ᶜ (actualSideStart hd b δ k)
      (phaseDivider Tb 0 ⟨k%Tb.p 0,Nat.mod_lt _ (Tb.p_pos _)⟩) (actualLiteralRootInit Tb δ ARoot k):=
    (actual_literal_root_init_full Tb hb BC.δpos hRb k).mono
      (compl_subset_compl.2 (finitePostcritical_subset_positive _ _ _))
  have hInit:=actual_literal_root_init_one_registered_F Ta Tb ha hb BC.δpos hRa hRb F hMark hExt (hp 0) hRoot
  have hAll:=actual_literal_Eaux_registry_all_horizons Sa Sb hp Aa Ab RA RB TA TB BC.δpos F hM hMark hExt
    (actualLiteralRootInit Ta δ ARoot) (actualLiteralRootInit Tb δ ARoot) hInitA hInitB
    (fun k _=>hInit k) X Y Θ hArm hBoth.2 hTerminal
    (fun n hn k hk=>hE n hn k hk)
  have hMarkJ(k:ℕ)(hk:k<Ta.p (l*J+1)):F (actualSideMark d a k)=actualSideMark d b k:=
    hMark k (hk.trans_le (hM _ le_rfl))
  have hW:=actual_side_w_cmp_from_shared_tau BC U V ha.1 hb.1 hr hΛ hShareA hShareB hRootA hRootB F J hMarkJ hExt
  refine ⟨hMarkJ,?_⟩
  intro j hj k hk
  have hNJ:l*j≤l*J:=Nat.mul_le_mul_left l hj
  exact ⟨by rw[hEA,hEB];exact hE (l*j) hNJ k hk,
    by rw[hAuxA,hAuxB];exact (hAll (l*j) hNJ k hk).2.2,hW j hj k hk⟩

end GeneralMultibrot.ActualNormalizedFilledEnd

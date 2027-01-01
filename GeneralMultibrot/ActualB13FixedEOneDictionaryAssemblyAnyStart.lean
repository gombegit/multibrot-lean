/- Source-only. Consume one finite calibrated F dictionary and
the exact occurrence labels from the retained original stage grid.
No per-depth F, independent real deck origin, high arm postulate,
or deepest fixed terminal patch postulate remains. -/
module
public import GeneralMultibrot.ActualB13FixedEViaDeepRankChainAnyStart
public import GeneralMultibrot.ActualB13DeepFixedTerminalPatchTrace
public import GeneralMultibrot.ActualB13PairedStableRankDeck
public import GeneralMultibrot.ActualB13CalibratedForwardArmCmp
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 8000000

theorem actual_fixed_E_from_one_calibrated_occurrence_dictionary_any_start
    {d:ℕ}{hd:2≤d}{a b a₀ b₀:ℂ}{bound:ℕ}{Ba Bb Hphys m H C:ℝ}
    {Ta:Tower hd a₀ bound Ba}{Tb:Tower hd b₀ bound Bb}
    {ha:a₀∈RepellingInfinite d}{hb:b₀∈RepellingInfinite d}
    {Va:RetainedB8Tower Ta ha Hphys m H C}{Vb:RetainedB8Tower Tb hb Hphys m H C}
    (Sa:StableRankTerminalFamily Va)(Sb:StableRankTerminalFamily Vb)
    (Ja Jb Q F:ℂ≃ₜℂ)(n l:ℕ)
    (hp:Ta.p (n+1)=Tb.p (n+1))
    (hpDeep:Ta.p (n+l+1)=Tb.p (n+l+1))
    {r W δ:ℝ}(A₀:ℝ)(hδ:0<δ)(hrW:r≤W)
    (P:OriginalTerminalAt (a:=a) (b:=b) Ta Tb Ja Jb Q (n+l) hpDeep r)
    (hF:∀k∈Icc (1:ℕ) (Ta.p (n+l+1)),F (criticalOrbit d a₀ k)=criticalOrbit d b₀ k)
    (hPatch:EqOn F (Jb∘Q∘Ja.symm) (Ja ''physicalGreenCap d a W))
    (hOuter:∀t≥δ,∀θ:ℝ,F (directPhysicalStrip hd a₀ (t,θ))=directPhysicalStrip hd b₀ (t,θ))
    (hSeedPhase:∀k≤l,phaseAngle (Sa.seedAngle (n+k))=phaseAngle (Sb.seedAngle (n+k)))
    {ι:Type}(X Y:ι→ℂ)(B:ι→ℝ)
    (hDeck:∀k<l,∃z:ℤ,
      (Tb.cell (n+k+2)).A=(Ta.cell (n+k+2)).A+z∧
      (Tb.cell (n+k+2)).B=(Ta.cell (n+k+2)).B+z∧
      ∀j:Fin d,(Sb.metadata (n+k)).Census.Uall j=(Sa.metadata (n+k)).Census.Uall j+z∧
        (Sb.metadata (n+k)).Census.Vall j=(Sa.metadata (n+k)).Census.Vall j+z)
    (hRanks:∀k<l,∀i:Fin (Ta.p (n+1)),∃L R:Fin d→ι,
      (∀j:Fin d,X (L j)=(criticalIter d a₀)^[i.val] ((Sa.metadata (n+k)).Census.v j)∧
        Y (L j)=(criticalIter d b₀)^[i.val] ((Sb.metadata (n+k)).Census.v j)∧
        phaseAngle ((d:ℝ)^i.val*(Sa.metadata (n+k)).Census.Uall j)=phaseAngle (B (L j)))∧
      (∀j:Fin d,X (R j)=(criticalIter d a₀)^[i.val] ((Sa.metadata (n+k)).Census.w j)∧
        Y (R j)=(criticalIter d b₀)^[i.val] ((Sb.metadata (n+k)).Census.w j)∧
        phaseAngle ((d:ℝ)^i.val*(Sa.metadata (n+k)).Census.Vall j)=phaseAngle (B (R j))))
    (hSeeds:∀k≤l,∀i:Fin (Ta.p (n+l+1)),i.val<Ta.p (n+k+1)→∃e:ι,
      X e=(criticalIter d a₀)^[i.val] (Ta.cell (n+k+2)).y∧
      Y e=(criticalIter d b₀)^[i.val] (Tb.cell (n+k+2)).y∧
      phaseAngle ((d:ℝ)^i.val*Sa.seedAngle (n+k))=phaseAngle (B e))
    (hArm:∀u:ι,∀U:ℝ,phaseAngle U=phaseAngle (B u)→
      Lnd (finitePostcritical d b₀ (Ta.p (n+l+1)))ᶜ
        (F∘highPhysicalArm hd a₀ (X u) δ 0 U)
        (highPhysicalArm hd b₀ (Y u) δ 0 U))
    (hCap:∀u v:ι,∀U V s s':ℝ,phaseAngle U=phaseAngle (B u)→
      phaseAngle V=phaseAngle (B v)→0<s→0<s'→
      Lnd (finitePostcritical d b₀ (Ta.p (n+l+1)))ᶜ
        (F∘directPhysicalRankCap hd a₀ (X u) (X v) U V s)
        (directPhysicalRankCap hd b₀ (Y u) (Y v) U V s')):
    let M₀:=Ta.p (n+1)
    let A:=Sa.seedAngle n
    let Ea:=forwardAccess d a₀ (join (highPhysicalArm hd a₀ (Ta.cell (n+2)).y δ A₀ A) (Sa.terminal n).base.g)
    let Eb:=forwardAccess d b₀ (join (highPhysicalArm hd b₀ (Tb.cell (n+2)).y δ A₀ A) (Sb.terminal n).base.g)
    (∀j∈Icc (1:ℕ) M₀,LandedPath (finitePostcritical d a₀ M₀)ᶜ
      (directPhysicalStrip hd a₀ ((d:ℝ)^(j-1)*δ,(d:ℝ)^(j-1)*A₀)) (criticalOrbit d a₀ j) (Ea j))∧
    (∀j∈Icc (1:ℕ) M₀,LandedPath (finitePostcritical d b₀ M₀)ᶜ
      (directPhysicalStrip hd b₀ ((d:ℝ)^(j-1)*δ,(d:ℝ)^(j-1)*A₀)) (criticalOrbit d b₀ j) (Eb j))∧
    (∀j,1≤j→j<M₀→Ea (j+1)=criticalIter d a₀∘Ea j∧Eb (j+1)=criticalIter d b₀∘Eb j)∧
    ∀j∈Icc (1:ℕ) M₀,Lnd (finitePostcritical d b₀ M₀)ᶜ (F∘Ea j) (Eb j):=by
  classical
  intro M₀ A Ea Eb
  let M:=Ta.p (n+l+1)
  have hM:M₀≤M:=actual_terminal_period_mono Ta (by omega)
  have hMap:=actual_direct_finite_postcritical_complement_transport F hF
  have hFix:=actual_deep_fixed_terminal_patch_trace Ja Jb Q F (n+l) hpDeep P hrW hPatch
  have hBase:∀k≤l,Sa.seedAngle (n+k)∈landingAngles d hd b₀ (Tb.cell (n+k+2)).y:=by
    intro k hk
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b₀ (phaseAngle (Sa.seedAngle (n+k)))) _ _
    rw[hSeedPhase k hk]
    exact Sb.seedLand _
  have hDS:∀i:Fin M,F ((criticalIter d a₀)^[i.val] (Ta.cell (n+l+2)).y)=
      (criticalIter d b₀)^[i.val] (Tb.cell (n+l+2)).y:=by
    intro i
    obtain ⟨e,hXe,hYe,he⟩:=hSeeds l le_rfl i i.isLt
    have h:=hArm e ((d:ℝ)^i.val*Sa.seedAngle (n+l)) he
    rw[hXe,hYe] at h
    exact actual_high_arm_class_forces_seed F h
  have hArmN:∀i:Fin M₀,Lnd (finitePostcritical d b₀ M)ᶜ
      (F∘(criticalIter d a₀)^[i.val]∘highPhysicalArm hd a₀ (Ta.cell (n+2)).y δ A₀ A)
      ((criticalIter d b₀)^[i.val]∘highPhysicalArm hd b₀ (Tb.cell (n+2)).y δ A₀ A):=by
    intro i
    let j:Fin M:=⟨i.val,i.isLt.trans_le hM⟩
    obtain ⟨e,hXe,hYe,he⟩:=hSeeds 0 (by omega) j (by simpa[M₀,j] using i.isLt)
    simp only[Nat.add_zero] at hXe hYe he
    have h:=hArm e ((d:ℝ)^i.val*A) he
    rw[hXe,hYe] at h
    have haL:=phase_lands_iterate hd ha.1 (Sa.seedLand n) i.val
    have hbL:=phase_lands_iterate hd hb.1 (by simpa only[Nat.add_zero] using hBase 0 (by omega)) i.val
    have h' := actual_paired_high_arm_base_change hd ha.1 hb.1 (A₀':=A₀)
      hδ le_rfl le_rfl haL hbL F hMap hOuter h
    exact actual_calibrated_forward_high_arm_Cmp hd ha.1 hb.1 hδ le_rfl haL hbL rfl F hMap hOuter h' 
  have hB:∀i:Fin M₀,∀k<l,Lnd (finitePostcritical d b₀ M)ᶜ
      (F∘(criticalIter d a₀)^[i.val]∘Sa.bridge (n+k))
      ((criticalIter d b₀)^[i.val]∘Sb.bridge (n+k)):=by
    intro i k hk
    obtain ⟨z,hA,hBl,hShift⟩:=hDeck k hk
    obtain ⟨L,R,hL,hR⟩:=hRanks k hk i
    let j:Fin M:=⟨i.val,i.isLt.trans_le hM⟩
    have hi:i.val<Ta.p (n+(k+1)+1):=i.isLt.trans_le
      (actual_terminal_period_mono Ta (by omega))
    obtain ⟨e,hXe,hYe,he⟩:=hSeeds (k+1) (by omega) j hi
    have hE:X e=(criticalIter d a₀)^[i.val] (Ta.cell (n+k+3)).y∧
      Y e=(criticalIter d b₀)^[i.val] (Tb.cell (n+k+3)).y∧
      phaseAngle ((d:ℝ)^i.val*(Sa.metadata (n+k)).α)=phaseAngle (B e):=by
      refine ⟨hXe,hYe,?_⟩
      rw[show (d:ℝ)^i.val*(Sa.metadata (n+k)).α=(d^i.val:ℕ)*(Sa.metadata (n+k)).α by norm_cast,
        phaseAngle_pow,Sa.metaPhase (n+k)]
      simpa[Nat.add_assoc,j,show (d:ℝ)^i.val*Sa.seedAngle (n+(k+1))=
        (d^i.val:ℕ)*Sa.seedAngle (n+(k+1)) by norm_cast,phaseAngle_pow] using he
    have hBA:(Ta.cell (n+k+2)).B<(Ta.cell (n+k+2)).A+1:=(Ta.cell (n+k+2)).gapWidth
    exact actual_stable_bridge_from_common_deck_registry Sa Sb F (n+k) i.val M z hA hBl hBA hShift
      (by simpa[Nat.add_assoc] using hSeedPhase (k+1) (by omega)) X Y B L R e hL hR hE hCap
  exact actual_fixed_E_via_one_deep_rank_chain_any_start Sa Sb Ja Jb Q F n l hp hpDeep P hF hDS hFix hB hδ
    (Sa.seedLand n) (by simpa only[Nat.add_zero] using hBase 0 (by omega)) hArmN

end GeneralMultibrot.ActualNormalizedFilledEnd

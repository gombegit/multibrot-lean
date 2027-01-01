/-  One actual finite original dictionary gives the entire class
of the literal all-depth Eaux family. Intermediate bridges use
the chosen native rotated stages; the final bridge uses the
fixed unrotated terminal seed and the same landing connector as E.
The references themselves are independent of the comparison horizon. -/
module
public import GeneralMultibrot.ActualB13AllAccessFinalAuxiliaryTerminal
public import GeneralMultibrot.ActualB14SidePcExComparisonInputs
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 8000000

def actualLiteralAllAccessRef
    {d:ℕ}{hd:2≤d}{c:ℂ}{bound:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c bound B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift δ:ℝ}{A:ℕ→ℕ→ℝ}
    (R:∀n κ,CommonAngleNativeRankStage X Emax Kshift n (A n κ))
    (init:ℕ→ℝ→ℂ):ℕ→ℕ→ℝ→ℂ:=
  branchedLiteralReference (fun n k=>k%T.p (n+1)) init
    (fun n k=>actualDirectHighAccessBridge hd c 0 0 ((d:ℝ)^k*δ) ((d:ℝ)^(k%T.p (n+1))*δ))
    (fun n k=>actualCommonStageBridgePath (R n k) ⟨k%T.p (n+1),Nat.mod_lt _ (T.p_pos _)⟩)

def actualLiteralAllAccessEaux
    {d:ℕ}{hd:2≤d}{c:ℂ}{bound:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c bound B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    (S:StableRankTerminalFamily V)
    {Emax Kshift δ:ℝ}{A:ℕ→ℕ→ℝ}
    (R:∀n κ,CommonAngleNativeRankStage X Emax Kshift n (A n κ))
    (Term:∀n,CommonAngleNativeRankStage X Emax Kshift n (S.seedAngle n))
    (init:ℕ→ℝ→ℂ)(n k:ℕ):ℝ→ℂ:=
  join (join (actualLiteralAllAccessRef (δ:=δ) R init n k)
    (actualCommonStageBridgePath (Term n) ⟨k%T.p (n+1),Nat.mod_lt _ (T.p_pos _)⟩))
    ((criticalIter d c)^[k]∘(S.terminal n).base.g)

theorem actual_literal_Eaux_registry_all_horizons
    {d N J:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb Hphys m H C Hlink C' Cx:ℝ}
    {Ta:Tower hd a bound Ba}{Tb:Tower hd b bound Bb}{ha:a∈RepellingInfinite d}{hb:b∈RepellingInfinite d}
    {Va:RetainedB8Tower Ta ha Hphys m H C}{Vb:RetainedB8Tower Tb hb Hphys m H C}
    {XA:RetainedB8Cross Va Hlink C' Cx}{XB:RetainedB8Cross Vb Hlink C' Cx}
    {EmaxA KshiftA EmaxB KshiftB:ℝ}
    (Sa:StableRankTerminalFamily Va)(Sb:StableRankTerminalFamily Vb)
    (hp:∀n,Ta.p n=Tb.p n)(Aa Ab:ℕ→ℕ→ℝ)
    (RA:∀n κ,CommonAngleNativeRankStage XA EmaxA KshiftA n (Aa n κ))
    (RB:∀n κ,CommonAngleNativeRankStage XB EmaxB KshiftB n (Ab n κ))
    (TA:∀n,CommonAngleNativeRankStage XA EmaxA KshiftA n (Sa.seedAngle n))
    (TB:∀n,CommonAngleNativeRankStage XB EmaxB KshiftB n (Sb.seedAngle n))
    {δ:ℝ}(hδ:0<δ)(F:ℂ≃ₜℂ)
    (hM:∀n≤J,Ta.p (n+1)≤N)
    (hMark:∀k<N,F (actualSideMark d a k)=actualSideMark d b k)
    (hExt:∀t≥δ,∀θ:ℝ,F (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))
    (ia ib:ℕ→ℝ→ℂ)
    (hia:∀k,∀hk:k<Ta.p 1,FullPath (finitePostcritical d a N)ᶜ (actualSideStart hd a δ k)
      (phaseDivider Ta 0 ⟨k%Ta.p 0,Nat.mod_lt _ (Ta.p_pos _)⟩) (ia k))
    (hib:∀k,∀hk:k<Ta.p 1,FullPath (finitePostcritical d b N)ᶜ (actualSideStart hd b δ k)
      (phaseDivider Tb 0 ⟨k%Tb.p 0,Nat.mod_lt _ (Tb.p_pos _)⟩) (ib k))
    (hiC:∀k<Ta.p 1,Lnd (finitePostcritical d b N)ᶜ (F∘ia k) (ib k))
    {ι:Type}(X Y:ι→ℂ)(Θ:ι→ℝ)
    (hArm:∀v:ι,∀θ:ℝ,phaseAngle θ=phaseAngle (Θ v)→
      Lnd (finitePostcritical d b N)ᶜ (F∘highPhysicalArm hd a (X v) δ 0 θ)
        (highPhysicalArm hd b (Y v) δ 0 θ))
    (hReg:∀n<J,∀k<Ta.p (n+2),
      let e:=k%Ta.p (n+1)
      ∃z:ℤ,(Tb.cell (n+1)).A=(Ta.cell (n+1)).A+z∧
        (Tb.cell (n+1)).B=(Ta.cell (n+1)).B+z∧
        phaseAngle (Aa n k)=phaseAngle (Ab n k)∧
        (∀q,(RB n k).census.Uall q=(RA n k).census.Uall q+z∧
          (RB n k).census.Vall q=(RA n k).census.Vall q+z)∧
        ∃L R:Fin d→ι,∃u:ι,
        (∀q,X (L q)=(criticalIter d a)^[e] ((RA n k).census.v q)∧
          Y (L q)=(criticalIter d b)^[e] ((RB n k).census.v q)∧
          phaseAngle ((d:ℝ)^e*(RA n k).census.Uall q)=phaseAngle (Θ (L q)))∧
        (∀q,X (R q)=(criticalIter d a)^[e] ((RA n k).census.w q)∧
          Y (R q)=(criticalIter d b)^[e] ((RB n k).census.w q)∧
          phaseAngle ((d:ℝ)^e*(RA n k).census.Vall q)=phaseAngle (Θ (R q)))∧
        X u=(criticalIter d a)^[e] (Ta.cell (n+2)).y∧
        Y u=(criticalIter d b)^[e] (Tb.cell (n+2)).y∧
        phaseAngle ((d:ℝ)^e*Aa n k)=phaseAngle (Θ u))
    (hTerminal:∀n≤J,∀k<Ta.p (n+1),
      ∃z:ℤ,(Tb.cell (n+1)).A=(Ta.cell (n+1)).A+z∧
        (Tb.cell (n+1)).B=(Ta.cell (n+1)).B+z∧
        phaseAngle (Sa.seedAngle n)=phaseAngle (Sb.seedAngle n)∧
        (∀q,(TB n).census.Uall q=(TA n).census.Uall q+z∧
          (TB n).census.Vall q=(TA n).census.Vall q+z)∧
        ∃L R:Fin d→ι,∃u:ι,
        (∀q,X (L q)=(criticalIter d a)^[k] ((TA n).census.v q)∧
          Y (L q)=(criticalIter d b)^[k] ((TB n).census.v q)∧
          phaseAngle ((d:ℝ)^k*(TA n).census.Uall q)=phaseAngle (Θ (L q)))∧
        (∀q,X (R q)=(criticalIter d a)^[k] ((TA n).census.w q)∧
          Y (R q)=(criticalIter d b)^[k] ((TB n).census.w q)∧
          phaseAngle ((d:ℝ)^k*(TA n).census.Vall q)=phaseAngle (Θ (R q)))∧
        X u=(criticalIter d a)^[k] (Ta.cell (n+2)).y∧
        Y u=(criticalIter d b)^[k] (Tb.cell (n+2)).y∧
        phaseAngle ((d:ℝ)^k*Sa.seedAngle n)=phaseAngle (Θ u))
    (hE:∀n≤J,∀k<Ta.p (n+1),
      Lnd (finitePostcritical d b (Ta.p (n+1)))ᶜ
        (F∘forwardAccess d a (join (highPhysicalArm hd a (Ta.cell (n+2)).y δ 0 (Sa.seedAngle n)) (Sa.terminal n).base.g) (k+1))
        (forwardAccess d b (join (highPhysicalArm hd b (Tb.cell (n+2)).y δ 0 (Sa.seedAngle n)) (Sb.terminal n).base.g) (k+1))):
    ∀n≤J,∀k<Ta.p (n+1),
      LandedPath (finitePostcritical d a (Ta.p (n+1)))ᶜ (actualSideStart hd a δ k)
        (actualSideMark d a k) (actualLiteralAllAccessEaux (δ:=δ) Sa RA TA ia n k) ∧
      LandedPath (finitePostcritical d b (Ta.p (n+1)))ᶜ (actualSideStart hd b δ k)
        (actualSideMark d b k) (actualLiteralAllAccessEaux (δ:=δ) Sb RB TB ib n k) ∧
      Lnd (finitePostcritical d b (Ta.p (n+1)))ᶜ
        (F∘actualLiteralAllAccessEaux (δ:=δ) Sa RA TA ia n k)
        (actualLiteralAllAccessEaux (δ:=δ) Sb RB TB ib n k):=by
  let Height:=fun (_ k:ℕ)=>(d:ℝ)^k*δ
  let Base:=fun (_ _ :ℕ)=>(0:ℝ)
  have hPos:∀k,δ≤(d:ℝ)^k*δ:=by
    intro k
    simpa only[one_mul] using mul_le_mul_of_nonneg_right
      (one_le_pow₀ (by exact_mod_cast (show 1≤d by omega):1≤(d:ℝ))) hδ.le
  have hMap:=ActualB14PieceQc.actual_F_maps_finite_prefix_compl (N:=N) F hMark
  have hInitB:∀k,∀hk:k<Ta.p (0+1),FullPath (finitePostcritical d b N)ᶜ
      (directPhysicalStrip hd b (Height 0 k,Base 0 k))
      (phaseDivider Tb 0 (Fin.cast (hp 0) ⟨k%Ta.p 0,Nat.mod_lt _ (Ta.p_pos _)⟩)) (ib k):=by
    intro k hk
    have e:Fin.cast (hp 0) ⟨k%Ta.p 0,Nat.mod_lt _ (Ta.p_pos _)⟩=⟨k%Tb.p 0,Nat.mod_lt _ (Tb.p_pos _)⟩:=by
      apply Fin.ext;change k%Ta.p 0=k%Tb.p 0;rw[hp]
    rw[e]
    exact hib k hk
  have hRef:=actual_one_F_all_depth_ALL_access_auxiliary_reference (J:=J) 0 hp Aa Ab RA RB hδ F hMap hExt
    Height Base (fun _ _ k _=>hPos k) ia ib hia hInitB hiC X Y Θ hArm (by
      intro t ht
      rw [Nat.zero_add]
      exact hReg t ht)
  have hZero : (HAdd.hAdd (0 : ℕ) : ℕ → ℕ) = id := funext Nat.zero_add
  rw [hZero] at hRef
  dsimp only [id_eq, Height, Base] at hRef
  intro n hn k hk
  have hBcast:∀t u,Fin.cast (hp (t+1)) (⟨u%Ta.p (t+1),Nat.mod_lt _ (Ta.p_pos _)⟩:Fin (Ta.p (t+1)))=
      (⟨u%Tb.p (t+1),Nat.mod_lt _ (Tb.p_pos _)⟩:Fin (Tb.p (t+1))):=by
    intro t u;apply Fin.ext;change u%Ta.p (t+1)=u%Tb.p (t+1);rw[hp]
  have hR:=hRef n hn k hk
  simp only [hBcast] at hR
  have hSubsetA:(finitePostcritical d a N)ᶜ⊆(finitePostcritical d a (Ta.p (n+1)))ᶜ:=
    ActualB14PieceQc.actual_side_prefix_compl_mono (hM n hn)
  have hSubsetB:(finitePostcritical d b N)ᶜ⊆(finitePostcritical d b (Ta.p (n+1)))ᶜ:=
    ActualB14PieceQc.actual_side_prefix_compl_mono (hM n hn)
  let v:Fin (Ta.p (n+1)):=⟨k,hk⟩
  obtain ⟨z,hA,hB,hPhase,hRanks,L,R,u,hL,hRankR,hSeed⟩:=hTerminal n hn k hk
  have hMapHere:=ActualB14PieceQc.actual_F_maps_finite_prefix_compl (N:=Ta.p (n+1)) F (fun k hk=>hMark k (hk.trans_le (hM n hn)))
  have hRa:FullPath (finitePostcritical d a (Ta.p (n+1)))ᶜ (actualSideStart hd a δ k)
      (phaseDivider Ta n (actualChildParent Ta n v)) (actualLiteralAllAccessRef (δ:=δ) RA ia n k):=by
    exact hR.1.mono hSubsetA
  have hRb:FullPath (finitePostcritical d b (Ta.p (n+1)))ᶜ (actualSideStart hd b δ k)
      (phaseDivider Tb n (actualChildParent Tb n (Fin.cast (hp (n+1)) v))) (actualLiteralAllAccessRef (δ:=δ) RB ib n k):=by
    simpa only[actualLiteralAllAccessRef,phaseDivider,actualChildParent,v,Fin.val_cast,←hp] using! hR.2.1.mono hSubsetB
  have hRc:Lnd (finitePostcritical d b (Ta.p (n+1)))ᶜ
      (F∘actualLiteralAllAccessRef (δ:=δ) RA ia n k) (actualLiteralAllAccessRef (δ:=δ) RB ib n k):=by
    simpa only[actualLiteralAllAccessRef,←hp] using! hR.2.2.mono hSubsetB
  have h:=actual_all_access_final_auxiliary_terminal Sa Sb n (TA n) (TB n) (hp (n+1)) hPhase v z hA hB hRanks
    hδ F hMapHere hExt X Y Θ L R u hL hRankR hSeed
    (fun q θ hθ=>(hArm q θ hθ).mono hSubsetB) (hE n hn k hk) hRa hRb hRc
  have hv : (⟨k % Ta.p (n+1), Nat.mod_lt _ (Ta.p_pos _)⟩ : Fin (Ta.p (n+1))) = v :=
    Fin.ext (Nat.mod_eq_of_lt hk)
  simp only [actualLiteralAllAccessEaux, ← hBcast, hv]
  exact h

end GeneralMultibrot.ActualNormalizedFilledEnd

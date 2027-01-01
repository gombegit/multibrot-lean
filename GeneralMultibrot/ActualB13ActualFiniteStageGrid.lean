/- Real finite producer from the already chosen physical satellite
stages and their literal tracked-child fills. Every requested depth
and every relative value residue receives its actual selected d-rank
band. Its complete original pair/cut dictionary and one actual
deepest forward seed are constructed before any comparison Q. -/
module
public import GeneralMultibrot.ActualB13ForwardSeedFromActualFirstBand
public import GeneralMultibrot.ActualB13OriginalGridWithAllOldPhases
public import GeneralMultibrot.ActualB13StageUniqueLowerAnchor
@[expose] public section
noncomputable section
open Set Function Topology Complex
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualRawPhaseCapture GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5000000

/-- No reselected characteristic divider. The genuine Stage phase
theorem supplies the actual marked point on either paired parameter,
and its constructed survivor is the given exact tracked fill. -/
theorem actual_stage_anchor_in_given_exact_fill {d p q:ℕ}{hd:2≤d}
    {E:ExteriorData d}(hE:∀c,E.chart c=parameterPhi d hd c)
    {a c:ℂ}(S:Stage hd E a p q)(hc:c∈RepellingInfinite d)(hCopy:c∈S.copy)
    (L:LittleReturn d c (p*q))(hFill:stageZeroSurvivor S c=littleFill L):
    ∃y:ℂ,ExactPeriodicPoint d c y p∧y∈criticalIter d c ''littleFill L∧
      S.A∈landingAngles d hd c y∧S.B∈landingAngles d hd c y:=by
  obtain ⟨y,hy,_,hA,hB,_,W,hU,_,_,_,_,h0,hyK,_,_,_,hExact,_,_⟩:=
    S.phase hE hCopy (actual_stage_root_excluded_repelling_infinite S hc)
  have hW:stageZeroSurvivor S c=littleFill W:=by
    unfold stageZeroSurvivor stageValueSurvivor
    rw[←hExact]
    exact actual_first_phase_fill_full_preimage hd S.pos W hU h0
  exact ⟨y,hy,by rwa[←hW,hFill] at hyK,hA,hB⟩

/-- Construct *one* actual left and right source band for each relative
value residue at each requested depth. All inputs are the physical
stages and actual nested returns; no band, ray registry or external
comparison is postulated. -/
theorem actual_finite_stage_rank_bands
    {d N M:ℕ}(hd:2≤d)(hN:0<N)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (Ka:TrackedReturn d hd a N)(Kb:TrackedReturn d hd b N)
    {ι:Type}(p q:ι→ℕ)
    (T:∀j:ι,PhysicalStage d hd E a b (N*p j) (q j))
    (La:∀j:ι,TrackedReturn d hd a ((N*p j)*q j))
    (Lb:∀j:ι,TrackedReturn d hd b ((N*p j)*q j))
    (hFa:∀j,stageZeroSurvivor (T j).S a=littleFill (La j).L)
    (hFb:∀j,stageZeroSurvivor (T j).S b=littleFill (Lb j).L)
    (hSuba:∀j,littleFill (La j).L⊆littleFill Ka.L)
    (hSubb:∀j,littleFill (Lb j).L⊆littleFill Kb.L)
    (hM:∀j,p j*q j≤M):
    ∃y:ι→ℂ,(∀j,ExactPeriodicPoint d b (y j) (N*p j))∧
      (∀j,y j∈criticalIter d b ''littleFill (Lb j).L)∧
      (∀j,(T j).S.A∈landingAngles d hd b (y j)∧(T j).S.B∈landingAngles d hd b (y j))∧
      ∃R:(Σ j:ι,Fin (p j*q j))→OriginalRawRankBand hd a Ka.L,
      ∃C:∀r,OriginalRankBandMate Kb.L (R r) M,
      ∀r:(Σ j:ι,Fin (p j*q j)),
        (R r).n=p r.1*q r.1∧(R r).m=N*(p r.1*q r.1)-(N*(r.2.val+1)-1)∧
        (R r).y=(T r.1).S.x∧(R r).A=(T r.1).S.A∧(R r).B=(T r.1).S.B∧(R r).H=1∧
        (C r).y=y r.1∧(C r).t=N*(r.2.val+1)-1∧(C r).k=r.2.val+1∧
        (R r).F=(criticalIter d a)^[N*(r.2.val+1)] ''littleFill (La r.1).L∧
        (C r).F=(criticalIter d b)^[N*(r.2.val+1)] ''littleFill (Lb r.1).L∧
        (∃l:Fin d,(R r).R.x l=(criticalIter d a)^[N*(r.2.val+1)-1] (T r.1).S.x)∧
        ∃l:Fin d,(C r).R.x l=(criticalIter d b)^[N*(r.2.val+1)-1] (y r.1):=by
  classical
  have hAnchora(j:ι):(T j).S.x∈criticalIter d a ''littleFill (La j).L:=by
    obtain ⟨z,_,hz,hA,_⟩:=actual_stage_anchor_in_given_exact_fill hE (T j).S ha (T j).S.aInCopy (La j).L (hFa j)
    have he:z=(T j).S.x:=tendsto_nhds_unique hA (T j).S.aLeft
    simpa only[he] using hz
  choose y hy hyK hA hB using fun j:ι=>
    actual_stage_anchor_in_given_exact_fill hE (T j).S hb (T j).bCopy (Lb j).L (hFb j)
  have hall(r:(Σ j:ι,Fin (p j*q j))):∃R:OriginalRawRankBand hd a Ka.L,∃C:OriginalRankBandMate Kb.L R M,
      R.n=p r.1*q r.1∧R.m=N*(p r.1*q r.1)-(N*(r.2.val+1)-1)∧
      R.y=(T r.1).S.x∧R.A=(T r.1).S.A∧R.B=(T r.1).S.B∧R.H=1∧
      C.y=y r.1∧C.t=N*(r.2.val+1)-1∧C.k=r.2.val+1∧
      R.F=(criticalIter d a)^[N*(r.2.val+1)] ''littleFill (La r.1).L∧
      C.F=(criticalIter d b)^[N*(r.2.val+1)] ''littleFill (Lb r.1).L∧
      (∃l:Fin d,R.R.x l=(criticalIter d a)^[N*(r.2.val+1)-1] (T r.1).S.x)∧
      ∃l:Fin d,C.R.x l=(criticalIter d b)^[N*(r.2.val+1)-1] (y r.1):=
    actual_original_paired_stage_rank_bands hd hN E hE ha hb (T r.1).S (T r.1).bCopy
      Ka Kb (La r.1) (Lb r.1) (hSuba r.1) (hSubb r.1) (hAnchora r.1) (hyK r.1)
      (hA r.1) (H:=1) one_pos r.2 ((Nat.succ_le_of_lt r.2.isLt).trans (hM r.1))
  choose R C hR using hall
  exact ⟨y,hy,hyK,fun j=>⟨hA j,hB j⟩,R,C,hR⟩

/-- The finite master dictionary is formed from this single family,
with an explicitly selected deepest-stage reserved seed. All old
phase cuts can subsequently be adjoined by
actual_original_grid_with_all_old_phases, with no loss of label. -/
theorem actual_finite_stage_full_grid
    {d N M:ℕ}(hd:2≤d)(hN:0<N)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (Ka:TrackedReturn d hd a N)(Kb:TrackedReturn d hd b N)
    {ι:Type}[Finite ι](j₀:ι)(p q:ι→ℕ)
    (T:∀j:ι,PhysicalStage d hd E a b (N*p j) (q j))
    (La:∀j:ι,TrackedReturn d hd a ((N*p j)*q j))
    (Lb:∀j:ι,TrackedReturn d hd b ((N*p j)*q j))
    (hFa:∀j,stageZeroSurvivor (T j).S a=littleFill (La j).L)
    (hFb:∀j,stageZeroSurvivor (T j).S b=littleFill (Lb j).L)
    (hSuba:∀j,littleFill (La j).L⊆littleFill Ka.L)
    (hSubb:∀j,littleFill (Lb j).L⊆littleFill Kb.L)
    (hM:∀j,p j*q j≤M):
    ∃y:ι→ℂ,
    ∃R:(Σ j:ι,Fin (p j*q j))→OriginalRawRankBand hd a Ka.L,
    ∃C:∀r,OriginalRankBandMate Kb.L (R r) M,
      (∀r:(Σ j:ι,Fin (p j*q j)),
        (R r).n=p r.1*q r.1∧(R r).m=N*(p r.1*q r.1)-(N*(r.2.val+1)-1)∧
        (R r).y=(T r.1).S.x∧(R r).A=(T r.1).S.A∧(R r).B=(T r.1).S.B∧(R r).H=1∧
        (C r).y=y r.1∧(C r).t=N*(r.2.val+1)-1∧(C r).k=r.2.val+1∧
        (R r).F=(criticalIter d a)^[N*(r.2.val+1)] ''littleFill (La r.1).L∧
        (C r).F=(criticalIter d b)^[N*(r.2.val+1)] ''littleFill (Lb r.1).L)∧
      ∃S:OriginalForwardRankSeed hd a Ka.L,
      S.q=p j₀*q j₀∧S.x=(criticalIter d a)^[N-1] (T j₀).S.x∧S.A=(d:ℝ)^(N-1)*(T j₀).S.A∧
      ((criticalIter d b)^[N-1] (y j₀))∈littleFill Kb.L∧
      S.A∈landingAngles d hd b ((criticalIter d b)^[N-1] (y j₀))∧
      ∃G:OriginalGridRegistry R S M,∃L:OriginalFullGrid R S M G,
        Finite (OriginalGridIndex R M)∧Finite (OriginalFullGridIndex R M):=by
  classical
  obtain ⟨y,hy,hyK,hAB,R,C,hR⟩:=actual_finite_stage_rank_bands hd hN E hE ha hb
    Ka Kb p q T La Lb hFa hFb hSuba hSubb hM
  have hPos:0<p j₀*q j₀:=by
    have h:= (T j₀).S.pos
    rw[Nat.mul_assoc] at h
    exact (Nat.mul_pos_iff_of_pos_left hN).mp h
  let r₀:Σ j:ι,Fin (p j*q j):=⟨j₀,⟨0,hPos⟩⟩
  obtain ⟨hn,hm,hyA,hA,hB,hH,hyB,ht,hk,hFa₀,hFb₀,hRa,hRb⟩:=hR r₀
  have ht':(C r₀).t=N-1:=by simpa[r₀] using ht
  have hRa':∃l:Fin d,(R r₀).R.x l=(criticalIter d a)^[N-1] (R r₀).y:=by
    obtain ⟨l,hl⟩:=hRa
    exact ⟨l,by simpa[r₀] using hl.trans (congrArg ((criticalIter d a)^[N*(r₀.2.val+1)-1]) hyA.symm)⟩
  have hRb':∃l:Fin d,(C r₀).R.x l=(criticalIter d b)^[N-1] (C r₀).y:=by
    obtain ⟨l,hl⟩:=hRb
    exact ⟨l,by simpa[r₀] using hl.trans (congrArg ((criticalIter d b)^[N*(r₀.2.val+1)-1]) hyB.symm)⟩
  obtain ⟨S,hSq,hSx,hSA,hKy,hLand⟩:=
    actual_forward_rank_seed_from_first_band hd hN ha hb (R r₀) (C r₀) ht' hRa' hRb'
  obtain ⟨hG,⟨G⟩⟩:=actual_complete_original_grid_registry hd hN ha Ka.L R S M
  letI:Finite (OriginalGridIndex R M):=hG
  obtain ⟨hL,⟨L⟩⟩:=actual_original_registry_with_full_raw_cuts hd hN ha Ka.L R S G
  refine ⟨y,R,C,?_,S,?_,?_,?_,?_,?_,G,L,hG,hL⟩
  · intro r
    obtain ⟨a,b,c,d,e,f,g,h,i,j,k,_,_⟩:=hR r
    exact ⟨a,b,c,d,e,f,g,h,i,j,k⟩
  · exact hSq.trans hn
  · rw[hyA] at hSx;exact hSx
  · rw[hA] at hSA;exact hSA
  · rw[hyB] at hKy;exact hKy
  · rw[hyB] at hLand;exact hLand

end GeneralMultibrot.ActualNormalizedFilledEnd

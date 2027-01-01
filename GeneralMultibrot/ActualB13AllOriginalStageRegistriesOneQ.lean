/-  One true selected original QC comparison Q for *all* fine
stages: finite sigma registry includes every raw-cut phase,
every forward seed phase and every older physical mark. No
independent stage homeomorphisms are selected. -/
module
public import GeneralMultibrot.ActualB13OriginalCompleteGridAndTerminalPaths
public import GeneralMultibrot.ActualB13AllDepthOriginalTerminalPaths
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualDividingPeriodicPhases
open GeneralMultibrot.ActualAKLSMarkedRayLift GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder (phaseAngle)
open GeneralMultibrot.ActualPuzzlePullbackRecurrence (pulledPhases)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.CanonicalIdeal (oldPhaseUnion)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 10000000

theorem actual_all_original_stage_registries_one_Q {d N Q₀ H:ℕ}(hd:2≤d)(hN:0<N)(hQ₀:0<Q₀)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (A:TrackedReturn d hd a N)(B:TrackedReturn d hd b N)
    (Ca:ModelChart A)(Cb:ModelChart B)(Ja Jb:ℂ≃ₜℂ)
    (hJa:∀z,Ja z=Ca.J z)(hJb:∀z,Jb z=Cb.J z)
    {bound:ℕ}{Ba Bb:ℝ}(Ta:Tower hd Ca.a bound Ba)(Tb:Tower hd Cb.a bound Bb)
    (hp:∀n,Ta.p n=Tb.p n)(hPM:∀j:Fin (H+1),Ta.p (j.val+1)≤Ta.p (H+1))
    (κ «λ»:Fin (H+1)→Type)(hκ:∀j,Finite (κ j))(hLambdaArg:∀j,Finite («λ» j))
    (Ma:∀j,TrueFiniteRelativeMarks A Ca (κ j))(Mb:∀j,TrueFiniteRelativeMarks B Cb («λ» j))
    (hκn:∀j,Nonempty (κ j))(hLambdaArgn:∀j,Nonempty («λ» j))
    (hPh:∀j,range (Ma j).phase=range (Mb j).phase)
    (hMa:∀j,range (Ma j).qa=⋃x∈marks d Ca.a Ta.p₀ Ta.q Ta.y Ta.X₀ (j.val+1),phases d hd Ca.a x)
    (hMb:∀j,range (Mb j).qa=⋃x∈marks d Cb.a Tb.p₀ Tb.q Tb.y Tb.X₀ (j.val+1),phases d hd Cb.a x)
    (hOld:∀j,range (Ma j).phase⊆eventualPhaseSet d 0 Q₀)
    (Band:∀j:Fin (H+1),Fin (Ta.p (j.val+1))→OriginalRawRankBand hd a A.L)
    (Mate:∀j i,OriginalRankBandMate B.L (Band j i) (Ta.p (j.val+1)))
    (Seed:Fin (H+1)→OriginalForwardRankSeed hd a A.L)(x':Fin (H+1)→ℂ)
    (hx':∀j,x' j∈littleFill B.L)(hSeed:∀j,(Seed j).A∈landingAngles d hd b (x' j)):
    let M:=Ta.p (H+1)
    ∃G:∀j,OriginalGridRegistry (Band j) (Seed j) (Ta.p (j.val+1)),
      (∀j,Finite (OriginalGridIndex (Band j) (Ta.p (j.val+1))))∧
      ∃Q:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
        NoWanderingDomains.IsQCAnalytic Q β∧
        ∃r:ℝ,0<r∧r≤1∧
        (∀u:ℂ,‖u‖=1→∀t≥r,Q (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
          rayPt (fun p=>globalChi d hd p.1 p.2) b u t)∧
        (∀k∈Icc (1:ℕ) M,Q (criticalOrbit d a (N*k))=criticalOrbit d b (N*k))∧
        (∀j i,Q ((G j).x i)∈littleFill B.L)∧
        (∀j i,(G j).A i∈landingAngles d hd b (Q ((G j).x i)))∧
        (∀j i,Q ((G j).x i)∉positivePostcritical d b)∧
        (∀j i,Q '' range (Band j i).R.x=range (Mate j i).R.x)∧
        (∀j (i:Fin (Ta.p (j.val+1))),Q ((G j).x (Sum.inr i))=(criticalIter d b)^[N*i.val] (x' j))∧
        (∀j i t,0<t→Q (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle ((G j).A i)) t)=
          rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle ((G j).A i)) t)∧
        Nonempty (∀j:Fin (H+1),OriginalTerminalAt (a:=a) (b:=b) Ta Tb Ja Jb Q j.val (hp (j.val+1)) r):=by
  classical
  intro M
  let jmax:Fin (H+1):=⟨H,Nat.lt_succ_self H⟩
  have hG(j:Fin (H+1)):=actual_complete_original_grid_registry hd hN ha A.L (Band j) (Seed j) (Ta.p (j.val+1))
  letI (j:Fin (H+1)):Finite (OriginalGridIndex (Band j) (Ta.p (j.val+1))):=(hG j).1
  let G(j:Fin (H+1)):=Classical.choice (hG j).2
  have hV(j:Fin (H+1)):=actual_original_registry_with_full_raw_cuts hd hN ha A.L (Band j) (Seed j) (G j)
  letI (j:Fin (H+1)):Finite (OriginalFullGridIndex (Band j) (Ta.p (j.val+1))):=(hV j).1
  letI (j:Fin (H+1)):Finite (κ j):=hκ j
  let V(j:Fin (H+1)):=Classical.choice (hV j).2
  let I:=Sum (Σj:Fin (H+1),OriginalFullGridIndex (Band j) (Ta.p (j.val+1))) (Σj:Fin (H+1),κ j)
  letI:Fintype I:=Fintype.ofFinite I
  let u:I→ℂ
    | .inl ⟨j,i⟩=>(V j).u i
    | .inr ⟨j,i⟩=>(Ma j).phase i
  let m:I→ℕ
    | .inl ⟨j,i⟩=>(V j).m i
    | .inr _=>0
  let q:I→ℕ
    | .inl ⟨j,i⟩=>(V j).q i
    | .inr _=>Q₀
  have hq(i:I):0<q i:=by cases i with | inl i=>exact (V i.1).hq i.2 | inr _=>exact hQ₀
  have hgrid(i:I):u i∈pulledPhases d (m i) (dividingPhases d hd a (q i)):=by
    cases i with
    | inl i=>exact (V i.1).grid i.2
    | inr i=>exact ⟨(hOld i.1 (mem_range_self i.2)).1,
        by simpa only[u,m,q,pow_zero,pow_one] using actual_periodic_dictionary_dividing_phases A Ca (Ma i.1) (hOld i.1) (mem_range_self i.2)⟩
  let J:=Σj:Fin (H+1),Fin (Ta.p (j.val+1))
  let h:J→ℝ:=fun ij=>(Band ij.1 ij.2).H/(d:ℝ)^(Band ij.1 ij.2).m
  letI:Fintype J:=Fintype.ofFinite J
  let L:=insert (1:ℝ) (Finset.univ.image h)
  have hL:L.Nonempty:=⟨1,Finset.mem_insert_self _ _⟩
  let r:=L.min' hL
  have hr:0<r:=by
    unfold r
    rcases Finset.mem_insert.1 (Finset.min'_mem L hL) with he|he
    · rw[he];norm_num
    · obtain ⟨ij,hi,e⟩:=Finset.mem_image.1 he
      rw[←e];exact div_pos (Mate ij.1 ij.2).hH (pow_pos (by exact_mod_cast (show 0<d by omega)) _)
  have hr1:r≤1:=Finset.min'_le L 1 (Finset.mem_insert_self _ _)
  have hrH(j:Fin (H+1))(i:Fin (Ta.p (j.val+1))):r≤(Band j i).H/(d:ℝ)^(Band j i).m:=
    Finset.min'_le L _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨⟨j,i⟩,Finset.mem_univ _,rfl⟩))
  have hModel:oldPhaseUnion hd Ca.a (marks d Ca.a Ta.p₀ Ta.q Ta.y Ta.X₀ (H+1))⊆range (Ma jmax).qa:=by rw[hMa jmax];rfl
  obtain ⟨Q,β,hQ,hHigh,hOldRay,hRay,hMark⟩:=actual_original_selected_full_grid_cmp hd hN hQ₀ E hE
    ha hb hCut A Ca (Ma jmax) (hκn jmax) Ta (H+1) hModel (hOld jmax) u m q hq hgrid hr
  have hRankRay(j:Fin (H+1)):exactRayMark d hd a b (range (V j).u) Q:=by
    rintro w ⟨i,rfl⟩
    exact hRay _ ⟨Sum.inl ⟨j,i⟩,rfl⟩
  have hStageRay(j:Fin (H+1)):exactRayMark d hd a b (range (Ma j).phase) Q:=by
    rintro w ⟨i,rfl⟩
    exact hRay _ ⟨Sum.inr ⟨j,i⟩,rfl⟩
  have hEach(j:Fin (H+1)):=actual_paired_original_complete_registry hd hN ha hb (Mate j) (hx' j)
    (hSeed j) (G j) (V j) Q (hRankRay j) hr (hrH j) hHigh
    (fun k hk=>hMark k ⟨hk.1,hk.2.trans (hPM j)⟩)
  obtain ⟨Term,_,_⟩:=actual_all_depth_terminal_paths_same_Q hd hN ha hb A B Ca Cb Ja Jb Q hJa hJb
    Ta Tb (fun j:Fin (H+1)=>j.val) (fun j=>hp (j.val+1)) hPM κ «λ» hκ hLambdaArg Ma Mb hκn hLambdaArgn hPh hMa hMb
    hMark hr hr1 hHigh hStageRay
  exact ⟨G,fun j=>(hG j).1,Q,β,hQ,r,hr,hr1,hHigh,hMark,
    fun j=>(hEach j).1,fun j=>(hEach j).2.1,fun j=>(hEach j).2.2.1,
    fun j=>(hEach j).2.2.2.1,fun j=>(hEach j).2.2.2.2.2.1,fun j=>(hEach j).2.2.2.2.2.2,⟨Term⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd

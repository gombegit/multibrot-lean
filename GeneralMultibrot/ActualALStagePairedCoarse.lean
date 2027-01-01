/- Actual adjacent normalized-model stage: the two small
proper inverse verticals, with the same ideal marks, have
one literal shared outer continuation. Their proper coarse
representatives can be synchronized at the same actual
marked coarse side and SAME upper ideal coordinate. This
uses the complete global physical ray census of the true
periodic host, not an arbitrary independent deck shift.
Recovered source awaiting fresh kernel validation. -/
module
public import GeneralMultibrot.ActualALPairedOuterStage
public import GeneralMultibrot.ActualALPairedCoarseContinuation
public import GeneralMultibrot.ActualALCompletedPhysicalVertical
public import GeneralMultibrot.ActualALOrientedClassAvoidance

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualALStageFineSetup
open GeneralMultibrot.ActualALStageRegistry GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4200000

theorem actual_AL_stage_paired_coarse
    {d p q j:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d){H:ℝ}(hH:0<H)
    {L:LittleReturn d c (p*q)}{a:ℂ}{i₀:Fin p}(St:StageStep hd c H L a i₀)
    (A:MarkedSystem {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St))
    (B:MarkedSystem {z|greenPotential d c z<H} (actualFlower L))
    (G:StagePhysicalRegistry St A B)(hNum:∀i,0<G.num i)(hTwo:∀i,2≤G.targetNum i)
    (O:OuterGreenMark hd c H (B.P none) (B.h none))
    {η:ℝ→ℂ}(V:StageAvoidanceGeometry St A B η)
    {X:Set ℂ}{x z:ℂ}{rank geom:Path x z}(Q:PairedSmallLift St A B X j rank geom)
    {w:ℂ}(ρ:Path Q.z w)(hw:greenPotential d c w=H)
    (hNo:Q.x∉stageFineCusps St)(hNoC:Q.x∉stageCoarseCusps St)
    (hRank:∀t∈Ioo (0:I) 1,(Q.rank'.trans ρ) t∈stageY L H):
    ∃α β:ProperIdealPath (B.h (some Q.i)) 0 (B.h (some Q.i)) univ univ,
      ∃k:Fin (G.targetNum Q.i),∃n:ℤ,
      let a:=G.targetR Q.i k+n
      let b:=G.targetR Q.i (k.val+1)+n
      (α.path 0).re∈Ioo a b∧(β.path 0).re∈Ioo a b∧α.path 1=β.path 1∧
      (∀t∈Ioo (0:I) 1,(Q.rank'.trans ρ) t=B.P (some Q.i) (α.path t))∧
      ∀t∈Ioo (0:I) 1,(Q.geom'.trans ρ) t=B.P (some Q.i) (β.path t):=by
  let i:=Q.i
  let u:=actualPeriodicHostIndex St i
  have hYC:stageY L H⊆(actualFlower L i)ᶜ:=fun z hz he=>hz.2 (mem_iUnion.2 ⟨i,he⟩)
  have hZF:stageZ St⊆(fineIslands St u)ᶜ:=fun z hz he=>hz.2 (mem_iUnion.2 ⟨u,he⟩)
  have hYH:stageY L H⊆{z:ℂ|greenPotential d c z<H}:=diff_subset
  have hCNo:Q.x∉coarseMarkSet St i:=fun hz=>hNoC (mem_iUnion.2 ⟨i,hz⟩)
  have hFNo:Q.x∉fineMarkSet St u:=fun hz=>hNo (mem_iUnion.2 ⟨u,hz⟩)
  obtain ⟨T,T',D,x₀,y₀,α,hα0,hαP,hαTop,hPhy⟩:=
    actual_AL_completed_physical_vertical hd hc hH V.openY hYC hYH (St.oldCompact i)
      B.S (by simp:some i≠none) (B.ext i) (B.refl i) O (Q.rank'.trans ρ) Q.coarse hw hRank
  obtain ⟨k,n,hC,hCC,hShort⟩:=actual_AL_proper_vertical_mark_interval hd hc (B.ext i)
    (B.S.af (some i)) (B.refl i) (St.oldCompact i) (St.oldGlobal i)
    (singleton_subset_iff.2 (St.oldMark i)) hYC α (Q.rank'.trans ρ) Q.coarse hCNo hαP
    (by have h:=hTwo i;omega:0<G.targetNum i) (G.targetR i) (G.targetLt i) (G.targetPer i) (G.allTargetMarks i)
  obtain ⟨k',n',hS,hSS,_⟩:=actual_AL_proper_vertical_mark_interval hd hc (A.ext u)
    (A.S.af (some u)) (A.refl u) (St.fineCompact u) (St.fineGlobal u)
    (inter_subset_left: fineMarkSet St u⊆fineIslands St u) hZF Q.α Q.rank' Q.fine hFNo
    (fun t ht=>(Q.rankPhys t ht).symm) (hNum u) (G.r u) (G.lt u) (G.per u) (G.allMarks u)
  let a₀:=G.targetR i k+n
  let b₀:=G.targetR i (k.val+1)+n
  let l₀:=G.r u k'+n'
  let u₀:=G.r u (k'.val+1)+n'
  have hOrd:a₀<b₀:=lt_trans hC.1 hC.2
  obtain ⟨J,hK,hM,hθ,hRC,hL,hU⟩:=V.host i a₀ b₀ hCC.1 hCC.2.1 hCC.2.2 hOrd (hShort (hTwo i))
  have hMarks:actualRealRayMarks hd c J.E.M J.E.RC=actualRealRayMarks hd c (coarseMarkSet St i) (B.refl i):=
    actual_real_ray_marks_eq_of_heq hd hM hθ hRC
  have hCC':a₀∈actualRealRayMarks hd c J.E.M J.E.RC∧b₀∈actualRealRayMarks hd c J.E.M J.E.RC∧
      Disjoint (actualRealRayMarks hd c J.E.M J.E.RC) (Ioo a₀ b₀):=by rw [hMarks];exact hCC
  have hCap:Q.z∈stageY L H:=by
    refine ⟨?_,?_⟩
    · change greenPotential d c Q.z < H
      rw [Q.cap];exact div_lt_self hH (by exact_mod_cast (show 1<d by omega))
    · intro he
      obtain ⟨i',hi'⟩:=mem_iUnion.mp he
      have hzG:=greenPotential_zero_of_mem_filled hd (St.oldGlobal i' hi')
      rw [Q.cap] at hzG
      exact (div_pos hH (by positivity:(0:ℝ)<d)).ne' hzG
  have hβSide:(Q.β.path 0).re∈Ioo l₀ u₀:=by rw [←Q.sameLow];exact hS
  obtain ⟨β,hβSide',hUpper,hβP⟩:=actual_AL_paired_coarse_continuation hd hc J.E V.openY Q.α Q.β
    Q.sameHigh Q.rank' Q.geom' ρ (hK.symm ▸ Q.coarse) (hM.symm ▸ hCNo) hCap Q.rankPhys Q.geomPhys
    Q.capLimit (by rw [J.eqRF]; exact hSS) hCC' hS hβSide hOrd (hShort (hTwo i)) α hC hαP
  exact ⟨α,β,k,n,hC,hβSide',hUpper.symm,fun t ht=>(hαP t ht).symm,fun t ht=>(hβP t ht).symm⟩

end GeneralMultibrot.ActualALMeasuredSelection

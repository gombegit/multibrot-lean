/- Append one literally shared true external ray to both
periodic small inverse verticals. The old-rank count is
unchanged, and the new geometric curve is simple. Its
polynomial image in the previous physical complement is
exactly a subtrace of the previous geometric vertical.
No independent prescribed cap endpoint or extra crossing.
Reconstructed source pending fresh validation. -/
module
public import GeneralMultibrot.ActualALPairedPeriodicSmallLift
public import GeneralMultibrot.ActualALRankGivenRayExtension

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualALStageFineSetup
open GeneralMultibrot.ActualALStageRegistry GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3200000

theorem actual_AL_paired_outer_stage
    {d p q j:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d){H:ℝ}(hH:0<H)
    {L:LittleReturn d c (p*q)}{a:ℂ}{i₀:Fin p}(St:StageStep hd c H L a i₀)
    (A:MarkedSystem {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St))
    (B:MarkedSystem {z|greenPotential d c z<H} (actualFlower L))
    {X:Set ℂ}{x z:ℂ}{rank geom:Path x z}(Q:PairedSmallLift St A B X j rank geom)
    (hx:x∈stagePeriodic L)(hxNo:x∉stageCoarseCusps St):
    ∃w:ℂ,∃ρ:Path Q.z w,∃C:Finset I,
      let r:=Q.rank'.trans ρ
      let g:=Q.geom'.trans ρ
      greenPotential d c w=H∧w∉oldCuts d hd c X∧
      Injective g∧C.card=Q.cuts.card∧
      (∀t,t∈C↔r t∈oldCuts d hd c X)∧
      (∀t∈Ioo (0:I) 1,r t∈stageY L H)∧
      (∀t∈Ioo (0:I) 1,g t∈stageY L H)∧
      Q.x∉stageFineCusps St∧
      (∀t:I,0<t → g t∉stageFine St)∧
      ((criticalIter d c) '' (g '' univ))∩stageY L H⊆geom '' Ioo (0:I) 1:=by
  have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hHd:0<H/(d:ℝ):=div_pos hH (by positivity)
  have hDH:H/(d:ℝ)<H:=(div_lt_self hH hdR)
  have hxG:greenPotential d c Q.x=0:=greenPotential_zero_of_mem_filled hd (St.oldGlobal Q.i Q.coarse)
  have hrh(t:I)(ht:t<1):greenPotential d c (Q.rank' t)<H/(d:ℝ):=by
    by_cases ht0:t=0
    · rw [ht0,Q.rank'.source,hxG];exact hHd
    · rw [Q.rankPhys t ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),ht⟩]
      exact ((A.S.af (some (actualPeriodicHostIndex St Q.i))).maps (Q.α.interior _ ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),ht⟩)).1
  have hgh(t:I)(ht:t<1):greenPotential d c (Q.geom' t)<H/(d:ℝ):=by
    by_cases ht0:t=0
    · rw [ht0,Q.geom'.source,hxG];exact hHd
    · rw [Q.geomPhys t ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),ht⟩]
      exact ((A.S.af (some (actualPeriodicHostIndex St Q.i))).maps (Q.β.interior _ ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),ht⟩)).1
  obtain ⟨w,ρ,hρI,hρG,hρCut,hρOut⟩:=actual_cut_free_outer_ray_extension hd hc hHd hDH Q.cap Q.capFree
  have hρG':∀t:I,greenPotential d c (ρ t)=H/(d:ℝ)+(t:ℝ)*(H-H/(d:ℝ)):=by
    intro t;rw [hρG];ring
  let r:=Q.rank'.trans ρ
  let g:=Q.geom'.trans ρ
  obtain ⟨hw,hRh,C,hC,hCount⟩:=actual_AL_rank_given_outer_extension_crossings hd hc hHd hDH
    Q.rank'.toContinuousMap hrh (by simpa using Q.cap) (by simpa using Q.capFree) Q.cuts Q.cutExact
    (ρ.cast (by simp) rfl) (fun t=>by simpa using hρG' t) (fun t=>by simpa using hρCut t)
  have hI:Injective g:=actual_AL_given_outer_extension_simple hd hc hHd hDH
    Q.geom'.toContinuousMap Q.simple hgh (by simpa using Q.cap) (by simpa using Q.capFree)
    (ρ.cast (by simp) rfl) (by simpa using hρI) (fun t=>by simpa using hρG' t)
  have hw':greenPotential d c w=H:=by rw [←ρ.target,hρG];norm_num
  have hwCut:w∉oldCuts d hd c X:=ρ.target ▸ hρCut 1
  have hxFineNo:Q.x∉stageFineCusps St:=by
    intro h
    obtain ⟨k,hk⟩:=mem_iUnion.mp h
    have hf:=hk.2
    change criticalIter d c Q.x∈coarseMarkSet St (finePhase St k) at hf
    rw [←Q.rank'.source,Q.rankMap 0,rank.source] at hf
    exact hxNo (mem_iUnion.2 ⟨_,hf⟩)
  have hFineG:stageFine St⊆{z|greenPotential d c z≤H/(d:ℝ)}:=by
    intro y hy
    obtain ⟨k,hk⟩:=mem_iUnion.mp hy
    change greenPotential d c y≤H/(d:ℝ)
    rw [greenPotential_zero_of_mem_filled hd (St.fineGlobal k hk)]
    exact hHd.le
  have hGOut:∀t:I,0<t → g t∉stageFine St:=by
    intro t ht
    change (Q.geom'.trans ρ) t∉stageFine St
    rw [Path.trans_apply]
    split_ifs with hh
    · let s:I:=⟨2*(t:ℝ),by constructor <;> linarith[t.2.1]⟩
      change Q.geom' s∉stageFine St
      by_cases hs:s=1
      · rw [hs,Q.geom'.target];intro he
        obtain ⟨k,hk⟩:=mem_iUnion.mp he
        exact hHd.ne' (Q.cap.symm.trans (greenPotential_zero_of_mem_filled hd (St.fineGlobal k hk)))
      · have hs':s∈Ioo (0:I) 1:=⟨by exact mul_pos two_pos (show 0<(t:ℝ) from ht),lt_of_le_of_ne s.2.2 hs⟩
        rw [Q.geomPhys s hs']
        exact ((A.S.af (some (actualPeriodicHostIndex St Q.i))).maps (Q.β.interior s hs')).2
    · exact hρOut (stageFine St) hFineG _ (by change 0<2*(t:ℝ)-1;linarith)
  have hrOut(t:I)(ht:t∈Ioo (0:I) 1):r t∈stageY L H:=by
    change (Q.rank'.trans ρ) t∈stageY L H
    have hG:greenPotential d c (r t)<H:=by
      change greenPotential d c (Q.rank'.trans ρ t)<H
      rw [Path.trans_apply]
      split_ifs with ht'
      · let s:I:=⟨2*(t:ℝ),by constructor <;> linarith[t.2.1]⟩
        change greenPotential d c (Q.rank' s)<H
        by_cases hs:s=1
        · rw [hs,Q.rank'.target,Q.cap];exact hDH
        · exact (hrh s (lt_of_le_of_ne s.2.2 hs)).trans hDH
      · rw [hρG']
        have hlt:2*(t:ℝ)-1<1:=by linarith[show (t:ℝ)<1 from ht.2]
        nlinarith [mul_pos (sub_pos.mpr hDH) (sub_pos.mpr hlt)]
    refine ⟨hG,?_⟩
    change (Q.rank'.trans ρ) t∉stagePeriodic L
    rw [Path.trans_apply]
    split_ifs with ht'
    · let s:I:=⟨2*(t:ℝ),by constructor <;> linarith[t.2.1]⟩
      change Q.rank' s∉stagePeriodic L
      by_cases hs:s=1
      · rw [hs,Q.rank'.target]
        intro he
        obtain ⟨k,hk⟩:=mem_iUnion.mp he
        exact hHd.ne' (Q.cap.symm.trans (greenPotential_zero_of_mem_filled hd (St.oldGlobal k hk)))
      · have hs':s∈Ioo (0:I) 1:=⟨by exact mul_pos two_pos (show 0<(t:ℝ) from ht.1),lt_of_le_of_ne s.2.2 hs⟩
        rw [Q.rankPhys s hs']
        exact (St.nested ((A.S.af (some (actualPeriodicHostIndex St Q.i))).maps (Q.α.interior s hs'))).2
    · intro he
      obtain ⟨k,hk⟩:=mem_iUnion.mp he
      have hg:=greenPotential_zero_of_mem_filled hd (St.oldGlobal k hk)
      rw [hρG'] at hg
      have ht'':0<2*(t:ℝ)-1:=by linarith
      nlinarith[mul_pos ht'' (sub_pos.mpr hDH)]
  have hgOut(t:I)(ht:t∈Ioo (0:I) 1):g t∈stageY L H:=by
    have hG:greenPotential d c (g t)<H:=by
      change greenPotential d c (Q.geom'.trans ρ t)<H
      rw [Path.trans_apply]
      split_ifs with ht'
      · let s:I:=⟨2*(t:ℝ),by constructor <;> linarith[t.2.1]⟩
        change greenPotential d c (Q.geom' s)<H
        by_cases hs:s=1
        · rw [hs,Q.geom'.target,Q.cap];exact hDH
        · exact (hgh s (lt_of_le_of_ne s.2.2 hs)).trans hDH
      · rw [hρG']
        have hlt:2*(t:ℝ)-1<1:=by linarith[show (t:ℝ)<1 from ht.2]
        nlinarith[mul_pos (sub_pos.mpr hDH) (sub_pos.mpr hlt)]
    exact ⟨hG,fun hz=>hGOut t ht.1 (by
      obtain ⟨k,hk⟩:=mem_iUnion.mp hz
      exact mem_iUnion.2 ⟨actualPeriodicHostIndex St k,actual_AL_coarse_in_periodic_host St k hk⟩)⟩
  refine ⟨w,ρ,C,hw',hwCut,hI,hCount,hC,hrOut,hgOut,hxFineNo,hGOut,?_⟩
  rintro y ⟨⟨v,⟨t,_,rfl⟩,rfl⟩,hy⟩
  change criticalIter d c ((Q.geom'.trans ρ) t)∈stageY L H at hy
  rw [Path.trans_apply] at hy ⊢
  split_ifs at hy ⊢ with ht
  · let s:I:=⟨2*(t:ℝ),by constructor <;> linarith[t.2.1]⟩
    change criticalIter d c (Q.geom' s)∈stageY L H at hy
    rw [Q.geomMap] at hy
    change criticalIter d c (Q.geom' s)∈geom '' Ioo (0:I) 1
    rw [Q.geomMap]
    refine ⟨s,?_,rfl⟩
    constructor
    · apply lt_of_le_of_ne s.2.1
      intro he
      rw [show s = 0 from Subtype.ext he.symm,geom.source] at hy
      exact hy.2 hx
    · apply lt_of_le_of_ne s.2.2
      intro he
      rw [show s = 1 from Subtype.ext he,geom.target] at hy
      have hz':greenPotential d c z=H:=by
        rw [←geom.target,←Q.geomMap 1,Q.geom'.target,greenPotential_step d hd,Q.cap]
        field_simp
      exact (lt_irrefl H) (hz' ▸ hy.1)
  · exfalso
    replace hy := hy.1
    change greenPotential d c (criticalIter d c (ρ _))<H at hy
    rw [greenPotential_step d hd,hρG'] at hy
    have ht':0<2*(t:ℝ)-1:=by linarith
    have he:(d:ℝ)*(H/(d:ℝ))=H:=by field_simp
    nlinarith[mul_pos ht' (sub_pos.mpr hDH),show 0<(d:ℝ) by positivity]

end GeneralMultibrot.ActualALMeasuredSelection

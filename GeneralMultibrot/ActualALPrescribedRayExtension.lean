/- Prescribed physical ray extension (no independent choice
of the ray). Its whole positive interior is in the coarse
domain and its positive times avoid the complete fine union.
When the small path is the actual chosen inverse of a
previous geometric vertical, the polynomial image inside
the coarse complement lies in that previous vertical.
Recovered source pending fresh checking. -/
module
public import GeneralMultibrot.ActualALPairedOuterStage
public import GeneralMultibrot.ActualALPrescribedReferencePacket

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualALStageFineSetup GeneralMultibrot.ActualALStageRegistry
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2600000

theorem actual_AL_given_ray_extension {d p q:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {H:ℝ}(hH:0<H){L:LittleReturn d c (p*q)}{a:ℂ}{i₀:Fin p}(St:StageStep hd c H L a i₀)
    {x z v:ℂ}(g:Path x z)(ρ:Path z v)(hx:x∈stagePeriodic L)
    (hz:greenPotential d c z=H/(d:ℝ))
    (hg:∀t∈Ioo (0:I) 1,g t∈stageZ St)
    (hρG:∀t:I,greenPotential d c (ρ t)=H/(d:ℝ)+(t:ℝ)*(H-H/(d:ℝ))):
    let γ:=g.trans ρ
    greenPotential d c v=H∧
      (∀t∈Ioo (0:I) 1,γ t∈stageY L H)∧
      (∀t:I,0<t→γ t∉stageFine St)∧(Injective g→Injective γ):=by
  have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hHd:0<H/(d:ℝ):=div_pos hH (by positivity)
  have hDH:H/(d:ℝ)<H:=div_lt_self hH hdR
  have hxG:greenPotential d c x=0:=by
    obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    exact greenPotential_zero_of_mem_filled hd (St.oldGlobal i hi)
  have hgh(t:I)(ht:t<1):greenPotential d c (g t)<H/(d:ℝ):=by
    by_cases ht0:t=0
    · rw [ht0,g.source,hxG];exact hHd
    · exact (hg t ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),ht⟩).1
  have hρI:Injective ρ:=by
    intro s t he
    have h:=congrArg (greenPotential d c) he
    rw [hρG,hρG] at h
    apply Subtype.ext
    apply mul_right_cancel₀ (sub_ne_zero.mpr hDH.ne')
    linarith
  let γ:=g.trans ρ
  have hv:greenPotential d c v=H:=by rw [←ρ.target,hρG];norm_num
  have hGOut:∀t:I,0<t→γ t∉stageFine St:=by
    intro t ht
    change (g.trans ρ) t∉stageFine St
    rw [Path.trans_apply]
    split_ifs with hh
    · let s:I:=⟨2*(t:ℝ),by constructor <;> linarith[t.2.1]⟩
      change g s∉stageFine St
      by_cases hs:s=1
      · rw [hs,g.target];intro he
        obtain ⟨k,hk⟩:=mem_iUnion.mp he
        exact hHd.ne' (hz.symm.trans (greenPotential_zero_of_mem_filled hd (St.fineGlobal k hk)))
      · exact (hg s ⟨by exact mul_pos two_pos (show 0<(t:ℝ) from ht),lt_of_le_of_ne s.2.2 hs⟩).2
    · intro he
      obtain ⟨k,hk⟩:=mem_iUnion.mp he
      have hp:=greenPotential_zero_of_mem_filled hd (St.fineGlobal k hk)
      rw [hρG] at hp
      have ht':0<2*(t:ℝ)-1:=by linarith
      nlinarith[mul_pos ht' (sub_pos.mpr hDH)]
  have hOut(t:I)(ht:t∈Ioo (0:I) 1):γ t∈stageY L H:=by
    have hG:greenPotential d c (γ t)<H:=by
      change greenPotential d c (g.trans ρ t)<H
      rw [Path.trans_apply]
      split_ifs with hh
      · let s:I:=⟨2*(t:ℝ),by constructor <;> linarith[t.2.1]⟩
        change greenPotential d c (g s)<H
        by_cases hs:s=1
        · rw [hs,g.target,hz];exact hDH
        · exact (hgh s (lt_of_le_of_ne s.2.2 hs)).trans hDH
      · rw [hρG]
        have hlt:2*(t:ℝ)-1<1:=by linarith[show (t:ℝ)<1 from ht.2]
        nlinarith[mul_pos (sub_pos.mpr hDH) (sub_pos.mpr hlt)]
    exact ⟨hG,fun he=>hGOut t ht.1 (by
      obtain ⟨k,hk⟩:=mem_iUnion.mp he
      exact mem_iUnion.2 ⟨actualPeriodicHostIndex St k,actual_AL_coarse_in_periodic_host St k hk⟩)⟩
  refine ⟨hv,hOut,hGOut,?_⟩
  intro hI
  exact actual_AL_given_outer_extension_simple hd hc hHd hDH g.toContinuousMap hI hgh
    (by simpa using hz) (X:=∅) (by simp [oldCuts]) (ρ.cast (by simp) rfl)
    (by simpa using hρI) (fun t=>by simpa using hρG t)

theorem actual_AL_given_ray_image_trace {d p q:ℕ}{hd:2≤d}{c:ℂ}
    {H:ℝ}(hH:0<H){L:LittleReturn d c (p*q)}
    {p₀ q₀ x z v:ℂ}(g:Path x z)(ρ:Path z v)(old:Path p₀ q₀)
    (hp₀:p₀∈stagePeriodic L)(hq₀:greenPotential d c q₀=H)
    (hMap:∀t:I,criticalIter d c (g t)=old t)
    (hρG:∀t:I,greenPotential d c (ρ t)=H/(d:ℝ)+(t:ℝ)*(H-H/(d:ℝ))):
    ((criticalIter d c) '' ((g.trans ρ) '' univ))∩stageY L H⊆old '' Ioo (0:I) 1:=by
  have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hDH:H/(d:ℝ)<H:=div_lt_self hH hdR
  rintro y ⟨⟨v',⟨t,_,rfl⟩,rfl⟩,hy⟩
  change criticalIter d c ((g.trans ρ) t)∈stageY L H at hy
  rw [Path.trans_apply] at hy ⊢
  split_ifs at hy ⊢ with ht
  · let s:I:=⟨2*(t:ℝ),by constructor <;> linarith[t.2.1]⟩
    change criticalIter d c (g s)∈stageY L H at hy
    rw [hMap] at hy
    change criticalIter d c (g s)∈old '' Ioo (0:I) 1
    rw [hMap]
    refine ⟨s,?_,rfl⟩
    constructor
    · apply lt_of_le_of_ne s.2.1
      intro he
      rw [show s = 0 from Subtype.ext he.symm,old.source] at hy
      exact hy.2 hp₀
    · apply lt_of_le_of_ne s.2.2
      intro he
      rw [show s = 1 from Subtype.ext he,old.target] at hy
      exact (lt_irrefl H) (hq₀ ▸ hy.1)
  · exfalso
    replace hy := hy.1
    change greenPotential d c (criticalIter d c (ρ _))<H at hy
    rw [greenPotential_step d hd,hρG] at hy
    have ht':0<2*(t:ℝ)-1:=by linarith
    have he:(d:ℝ)*(H/(d:ℝ))=H:=by field_simp
    nlinarith[mul_pos ht' (sub_pos.mpr hDH),show 0<(d:ℝ) by positivity]

end GeneralMultibrot.ActualALMeasuredSelection

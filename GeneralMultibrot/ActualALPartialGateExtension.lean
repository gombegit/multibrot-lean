/- AL6.5 exact same old host gate after zero-crossing lift. A true
partial access up to the rescaled Green cap is extended by its
literal physical external ray, at unchanged angle, so the entire
new vertical remains in the SAME complete original gate/host.
Injectivity follows from strict separation of Green heights. -/
module
public import GeneralMultibrot.CanonicalPeriodicOuterRayExtension
public import GeneralMultibrot.ActualGlobalGateCount

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualGlobalGateCount GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRayOrder
noncomputable section
namespace GeneralMultibrot.ActualALPartialGateExtension
set_option maxHeartbeats 1600000

theorem actual_partial_gate_outer_extension {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {X Ω:Set ℂ}{a H:ℝ}(ha:0<a)(haH:a<H)
    (g:↥(gatePairs hd c X Ω H)){θ:ℝ}(hθ:θ∈Ioo g.1.1 g.1.2)
    {p:ℂ}(β:Path p (physicalStrip hd c (a,θ)))
    (hβI:Injective β)(hβ:∀t∈Ioo (0:I) 1,β t∈Ω)
    (hβG:∀t:I,t < 1 → greenPotential d c (β t)<a):
    ∃γ:Path p (physicalStrip hd c (H,θ)),Injective γ∧
      (∀t∈Ioo (0:I) 1,γ t∈Ω)∧
      (∀(t:I)(ht:(t:ℝ)≤1/2),γ t=β ⟨2*(t:ℝ),by constructor <;> linarith[t.2.1,ht]⟩) :=by
  let s:I→ℝ×ℝ:=fun t=>(a+(H-a)*(t:ℝ),θ)
  have hs(t:I):0<(s t).1:=by dsimp[s];linarith [mul_nonneg (sub_nonneg.mpr haH.le) t.2.1]
  let ρ₀:C(I,ℂ):=⟨physicalStrip hd c∘s,(continuousOn_physicalStrip hd hc).comp_continuous (by dsimp[s];fun_prop) hs⟩
  let ρ:Path (physicalStrip hd c (a,θ)) (physicalStrip hd c (H,θ)):=⟨ρ₀,by simp[ρ₀,s],by simp[ρ₀,s]⟩
  have hρG(t:I):greenPotential d c (ρ t)=a+(H-a)*(t:ℝ):=physicalStrip_green hd hc (hs t)
  have hρI:Injective ρ:=by
    intro t u he
    have e:=congrArg (greenPotential d c) he
    rw [hρG,hρG] at e
    apply Subtype.ext
    apply mul_left_cancel₀ (sub_ne_zero.mpr haH.ne')
    linarith
  have hρΩ(t:I)(ht:t<1):ρ t∈Ω:=by
    apply g.2.2.2.2
    refine ⟨s t,⟨⟨hs t,?_⟩,hθ⟩,rfl⟩
    dsimp[s]
    nlinarith [mul_pos (sub_pos.mpr haH) (sub_pos.mpr (show (t:ℝ)<1 from ht))]
  have hβG'(t:I):greenPotential d c (β t)≤a:=by
    by_cases h:t=1
    · rw [h,β.target,physicalStrip_green hd hc ha]
    · exact (hβG t (lt_of_le_of_ne t.2.2 h)).le
  let γ:=β.trans ρ
  refine ⟨γ,?_,?_,?_⟩
  · intro t u he
    change (β.trans ρ) t=(β.trans ρ) u at he
    rw [Path.trans_apply,Path.trans_apply] at he
    split_ifs at he with ht hu hu
    · have e:=congrArg Subtype.val (hβI he)
      apply Subtype.ext;change 2*(t:ℝ)=2*(u:ℝ) at e;linarith
    · have h₁:=hβG' ⟨2*(t:ℝ),by constructor <;> linarith[t.2.1]⟩
      have h₂:=hρG ⟨2*(u:ℝ)-1,by constructor <;> linarith[u.2.2]⟩
      change β _=ρ _ at he
      rw [he,h₂] at h₁
      have hu':0<2*(u:ℝ)-1:=by linarith
      exfalso;nlinarith [mul_pos (sub_pos.mpr haH) hu']
    · have h₁:=hβG' ⟨2*(u:ℝ),by constructor <;> linarith[u.2.1]⟩
      have h₂:=hρG ⟨2*(t:ℝ)-1,by constructor <;> linarith[t.2.2]⟩
      change ρ _=β _ at he
      rw [←he,h₂] at h₁
      have ht':0<2*(t:ℝ)-1:=by linarith
      exfalso;nlinarith [mul_pos (sub_pos.mpr haH) ht']
    · have e:=congrArg Subtype.val (hρI he)
      apply Subtype.ext;change 2*(t:ℝ)-1=2*(u:ℝ)-1 at e;linarith
  · intro t ht
    change (β.trans ρ) t∈Ω
    rw [Path.trans_apply]
    split_ifs with h
    · let t':I:=⟨2*(t:ℝ),by constructor <;> linarith[t.2.1]⟩
      by_cases hEnd:t'=1
      · change β t'∈Ω
        rw [hEnd,β.target,←ρ.source]
        exact hρΩ 0 zero_lt_one
      · exact hβ t' ⟨by change 0<2*(t:ℝ);linarith[show 0<(t:ℝ) from ht.1],lt_of_le_of_ne t'.2.2 hEnd⟩
    · exact hρΩ _ (by change 2*(t:ℝ)-1<1;linarith[show (t:ℝ)<1 from ht.2])
  · intro t ht
    change (β.trans ρ) t=_
    rw [Path.trans_apply,dif_pos ht]

end GeneralMultibrot.ActualALPartialGateExtension

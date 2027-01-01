/- Genuine cut-free external ray extension of a rank path.
The rank path may be nonsimple after a cut-free lower marker
slide. Its literal first-half path and exact crossing count
are preserved; simplicity is needed only for the separate
geometric representative.
Recovered source awaiting fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALRankOuterExtension

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.CanonicalIdeal
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 1800000

theorem actual_AL_rank_given_outer_extension_crossings {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {X:Set ℂ}{a b:ℝ}(ha:0<a)(hab:a<b)
    (β:C(I,ℂ))(hβh:∀t:I,t < 1 → greenPotential d c (β t)<a)
    (hβ1:greenPotential d c (β 1)=a)(hβCut:β 1∉oldCuts d hd c X)
    (B:Finset I)(hB:∀t,t∈B↔β t∈oldCuts d hd c X)
    {w:ℂ}(ρ:Path (β 1) w)
    (hρG:∀t:I,greenPotential d c (ρ t)=a+(t:ℝ)*(b-a))
    (hρCut:∀t:I,ρ t∉oldCuts d hd c X):
    let β₀:Path (β 0) (β 1):=⟨β,rfl,rfl⟩
    let γ:=β₀.trans ρ
    greenPotential d c (γ 1)=b∧
      (∀t:I,t < 1 → greenPotential d c (γ t)<b)∧
      ∃B':Finset I,(∀t,t∈B'↔γ t∈oldCuts d hd c X)∧B'.card=B.card:=by
  classical
  let β₀:Path (β 0) (β 1):=⟨β,rfl,rfl⟩
  let γ:=β₀.trans ρ
  let m:I→I:=fun t=>⟨(t:ℝ)/2,by constructor <;> linarith[t.2.1,t.2.2]⟩
  have hM:Injective m:=by
    intro s t he
    have h:=congrArg Subtype.val he
    apply Subtype.ext
    change (s:ℝ)/2=(t:ℝ)/2 at h
    linarith
  let B':=B.image m
  have hβG(t:I):greenPotential d c (β t)≤a:=by
    by_cases he:t=1
    · rw [he,hβ1]
    · exact (hβh t (lt_of_le_of_ne (unitInterval.le_one _) he)).le
  have hEnd:greenPotential d c (γ 1)=b:=by rw [γ.target,←ρ.target,hρG];norm_num
  have hUpper(t:I)(ht:t < 1):greenPotential d c (γ t)<b:=by
    change greenPotential d c ((β₀.trans ρ) t)<b
    rw [Path.trans_apply]
    split_ifs with h
    · exact (hβG _).trans_lt hab
    · rw [hρG]
      have ht':(2*(t:ℝ)-1)<1:=by linarith [show (t:ℝ)<1 from ht]
      nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr ht')]
  have hB':∀t,t∈B'↔γ t∈oldCuts d hd c X:=by
    intro t
    change t∈B.image m↔(β₀.trans ρ) t∈oldCuts d hd c X
    rw [Path.trans_apply]
    split_ifs with h
    · let s:I:=⟨2*(t:ℝ),by constructor <;> linarith[t.2.1]⟩
      change t∈B.image m↔β s∈oldCuts d hd c X
      have hms:m s=t:=by apply Subtype.ext;change (2*(t:ℝ))/2=(t:ℝ);ring
      constructor
      · intro ht;obtain ⟨v,hv,hvt⟩:=Finset.mem_image.mp ht
        exact (hB s).mp ((hM (hvt.trans hms.symm)) ▸ hv)
      · intro ht;exact Finset.mem_image.mpr ⟨s,(hB s).mpr ht,hms⟩
    · have htB:t∉B.image m:=by
        intro ht;obtain ⟨s,hs,hst⟩:=Finset.mem_image.mp ht
        have hs':(s:ℝ)/2=(t:ℝ):=congrArg Subtype.val hst
        linarith [s.2.2]
      exact iff_of_false htB (hρCut _)
  exact ⟨hEnd,hUpper,B',hB',Finset.card_image_of_injective _ hM⟩

theorem actual_AL_given_outer_extension_simple {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {X:Set ℂ}{a b:ℝ}(ha:0<a)(hab:a<b)
    (β:C(I,ℂ))(hβI:Injective β)(hβh:∀t:I,t < 1 → greenPotential d c (β t)<a)
    (hβ1:greenPotential d c (β 1)=a)(hβCut:β 1∉oldCuts d hd c X)
    {w:ℂ}(ρ:Path (β 1) w)(hρI:Injective ρ)
    (hρG:∀t:I,greenPotential d c (ρ t)=a+(t:ℝ)*(b-a)):
    let β₀:Path (β 0) (β 1):=⟨β,rfl,rfl⟩
    Injective (β₀.trans ρ)
:=by
  classical
  let β₀:Path (β 0) (β 1):=⟨β,rfl,rfl⟩
  let γ:=β₀.trans ρ
  have hβG(t:I):greenPotential d c (β t)≤a:=by
    by_cases he:t=1
    · rw [he,hβ1]
    · exact (hβh t (lt_of_le_of_ne (unitInterval.le_one _) he)).le
  have hI:Injective γ:=by
    intro s t he
    change (β₀.trans ρ) s=(β₀.trans ρ) t at he
    rw [Path.trans_apply,Path.trans_apply] at he
    split_ifs at he with hs ht ht
    · have e:=congrArg Subtype.val (hβI he)
      apply Subtype.ext;change 2*(s:ℝ)=2*(t:ℝ) at e;linarith
    · have h₁:=hβG ⟨2*(s:ℝ),by constructor <;> linarith[s.2.1]⟩
      have h₂:=hρG ⟨2*(t:ℝ)-1,by constructor <;> linarith[t.2.2]⟩
      change β _=ρ _ at he
      rw [he,h₂] at h₁
      have ht':0<2*(t:ℝ)-1:=by linarith
      exfalso;nlinarith [mul_pos (sub_pos.mpr hab) ht']
    · have h₁:=hβG ⟨2*(t:ℝ),by constructor <;> linarith[t.2.1]⟩
      have h₂:=hρG ⟨2*(s:ℝ)-1,by constructor <;> linarith[s.2.2]⟩
      change ρ _=β _ at he
      rw [←he,h₂] at h₁
      have hs':0<2*(s:ℝ)-1:=by linarith
      exfalso;nlinarith [mul_pos (sub_pos.mpr hab) hs']
    · have e:=congrArg Subtype.val (hρI he)
      apply Subtype.ext;change 2*(s:ℝ)-1=2*(t:ℝ)-1 at e;linarith
  exact hI

end GeneralMultibrot.ActualALMeasuredSelection

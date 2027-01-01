/- Gluing both sides of the same physical root, using a common local
access. The fixed endpoint widths do not depend on the small
continuity neighborhood used to regularize the access. -/
module
public import GeneralMultibrot.ActualRootTwoArmGlue
public import GeneralMultibrot.ActualRootArmSafeMix
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ENNReal NNReal unitInterval
namespace GeneralMultibrot.ActualMotionQuasisymmetry.RootArmMix
open GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1800000

theorem actual_pre_pair_to_arms
    {R R':ℝ→ℝ→ℂ}{a a':ℝ→ℂ}{E E':ℝ→Set ℂ}{Q Q' M M' b b':ℝ}
    {Ψ Ψ':ℝ→ℂ→ℂ}{Φ₀ Φ₀':ℂ→ℂ}
    {w w' e e' u u' x x':ℝ→ℂ}
    (P:Pre R a E Q M b Ψ Φ₀ w e u x)(P':Pre R' a' E' Q' M' b' Ψ' Φ₀' w' e' u' x')
    (hR:R 0=R' 0)(hΦ:Φ₀=Φ₀')(hw:w 0=w' 0)(hx:x 0=x' 0)
    (v₀:ℝ)
    (hTail:∀ ε>0,∃ δ>0,∃ ϖ ϖ':ℝ→ℝ→ℂ,
      Tail Ψ Φ₀ x v₀ ε δ ϖ ∧ Tail Ψ' Φ₀' x' v₀ ε δ ϖ' ∧ ϖ 0=ϖ' 0) :
    ∃ F G:ℝ→I→ℂ,
      ContinuousOn (fun p:ℝ × I=>F p.1 p.2) (Icc 0 Q×ˢuniv) ∧
      ContinuousOn (fun p:ℝ × I=>G p.1 p.2) (Icc 0 Q'×ˢuniv) ∧
      F 0=G 0 ∧
      (∀ q∈Icc 0 Q,F q 0=a q∧F q 1=R q 1∧∀t,F q t∉E q) ∧
      (∀ q∈Icc 0 Q',G q 0=a' q∧G q 1=R' q 1∧∀t,G q t∉E' q) ∧
      (∀t,F Q t=if (t:ℝ)≤1/2 then Ψ Q (kap Q (log (w Q)) (thq e u Q) (2*t)) else R Q (2*t-1)) ∧
      (∀t,G Q' t=if (t:ℝ)≤1/2 then Ψ' Q' (kap Q' (log (w' Q')) (thq e' u' Q') (2*t)) else R' Q' (2*t-1)) :=by
  obtain ⟨ε,hε,hS⟩:=P.side v₀
  obtain ⟨ε',hε',hS'⟩:=P'.side v₀
  obtain ⟨δ,hδ,ϖ,ϖ',hT,hT',hϖ⟩:=hTail (min ε ε') (lt_min hε hε')
  have hTa:Tail Ψ Φ₀ x v₀ ε δ ϖ:=
    ⟨hT.cont,fun q hq t ht=>(hT.near q hq t ht).trans_le (min_le_left _ _),hT.im,hT.im1,hT.stop,hT.img_cont⟩
  have hTa':Tail Ψ' Φ₀' x' v₀ ε' δ ϖ':=
    ⟨hT'.cont,fun q hq t ht=>(hT'.near q hq t ht).trans_le (min_le_right _ _),hT'.im,hT'.im1,hT'.stop,hT'.img_cont⟩
  obtain ⟨δL,S⟩:=hS δ ϖ hδ hTa
  obtain ⟨δR,S'⟩:=hS' δ ϖ' hδ hTa'
  let F:=fullArm R δL Ψ (Phq Ψ Φ₀) (fun q=>log (w q)) (thq e u) ϖ x
  let G:=fullArm R' δR Ψ' (Phq Ψ' Φ₀') (fun q=>log (w' q)) (thq e' u') ϖ' x'
  have hEq:F 0=G 0:=common_root_fullArm hR (by funext z; simp [Phq,hΦ]) (congrArg log hw) hϖ hx
  refine ⟨F,G,S.fullArm_cont,S'.fullArm_cont,hEq,?_,?_,S.fullArm_end_kap,S'.fullArm_end_kap⟩
  · intro q hq
    exact ⟨S.fullArm_start hq,S.fullArm_finish hq,S.fullArm_avoid hq⟩
  · intro q hq
    exact ⟨S'.fullArm_start hq,S'.fullArm_finish hq,S'.fullArm_avoid hq⟩

end GeneralMultibrot.ActualMotionQuasisymmetry.RootArmMix

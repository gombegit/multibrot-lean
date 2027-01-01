/- Two actual side arms glue through the same normalized root access.
Everything in the result is a pointwise physical path. -/
module
public import GeneralMultibrot.ActualRootArmSafeMix
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real ENNReal NNReal unitInterval
namespace GeneralMultibrot.ActualMotionQuasisymmetry.RootArmMix
open GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1800000
def fullArm (R:ℝ→ℝ→ℂ)(δ:ℝ)(Ψ Φ:ℝ→ℂ→ℂ)(L:ℝ→ℂ)(θ:ℝ→ℝ)(ϖ:ℝ→ℝ→ℂ)(x:ℝ→ℂ)
    (q:ℝ)(t:I):ℂ :=
  if (t:ℝ)≤1/2 then Jf δ Ψ Φ L θ ϖ x q (2*t) else R q (2*t-1)

namespace Side
variable {R : ℝ → ℝ → ℂ} {a : ℝ → ℂ} {E : ℝ → Set ℂ} {q₁ δ : ℝ}
  {Ψ Φ : ℝ → ℂ → ℂ} {L₀ : ℝ → ℂ} {θ : ℝ → ℝ} {ϖ : ℝ → ℝ → ℂ} {u x : ℝ → ℂ}
theorem fullArm_cont (S:Side R a E q₁ δ Ψ Φ L₀ θ ϖ u x):
    ContinuousOn (fun p:ℝ × I=>fullArm R δ Ψ Φ L₀ θ ϖ x p.1 p.2) (Icc 0 q₁×ˢuniv):=S.F_cont
theorem fullArm_avoid (S:Side R a E q₁ δ Ψ Φ L₀ θ ϖ u x){q:ℝ}(hq:q∈Icc 0 q₁)(t:I):
    fullArm R δ Ψ Φ L₀ θ ϖ x q t∉E q:=by
  unfold fullArm
  split_ifs with h
  · exact S.J_avoid hq ⟨by linarith [t.2.1],by linarith⟩
  · exact S.ray_avoid q hq _ ⟨by linarith [not_le.1 h],by linarith [t.2.2]⟩
theorem fullArm_start (S:Side R a E q₁ δ Ψ Φ L₀ θ ϖ u x){q:ℝ}(hq:q∈Icc 0 q₁):
    fullArm R δ Ψ Φ L₀ θ ϖ x q 0=a q:=by
  simpa [fullArm] using S.J_zero hq
theorem fullArm_finish (S:Side R a E q₁ δ Ψ Φ L₀ θ ϖ u x){q:ℝ}(hq:q∈Icc 0 q₁):
    fullArm R δ Ψ Φ L₀ θ ϖ x q 1=R q 1:=by norm_num [fullArm]
theorem fullArm_end_kap (S:Side R a E q₁ δ Ψ Φ L₀ θ ϖ u x)(t:I):
    fullArm R δ Ψ Φ L₀ θ ϖ x q₁ t=
    if (t:ℝ)≤1/2 then Ψ q₁ (kap q₁ (L₀ q₁) (θ q₁) (2*t)) else R q₁ (2*t-1):=by
  unfold fullArm
  split_ifs
  · exact S.J_end_kap _
  · rfl
end Side

theorem common_root_fullArm {R R':ℝ→ℝ→ℂ}{δ δ':ℝ}{Ψ Ψ' Φ Φ':ℝ→ℂ→ℂ}
    {L L':ℝ→ℂ}{θ θ':ℝ→ℝ}{ϖ ϖ':ℝ→ℝ→ℂ}{x x':ℝ→ℂ}
    (hR:R 0=R' 0)(hΦ:Φ 0=Φ' 0)(hL:L 0=L' 0)(hϖ:ϖ 0=ϖ' 0)(hx:x 0=x' 0):
    fullArm R δ Ψ Φ L θ ϖ x 0=fullArm R' δ' Ψ' Φ' L' θ' ϖ' x' 0:=by
  funext t
  simp only [fullArm,Jf,le_refl,ite_true,hR,hΦ,hL,hϖ,hx]

/-- A continuous pair of true arms, with independent fixed end widths,
glues into one jointly continuous physical family over a signed path. -/
theorem actual_two_arm_glue {F G:ℝ→I→ℂ}{a b:ℝ}(ha:0<a)(hb:0<b)
    (hF:ContinuousOn (fun p:ℝ × I=>F p.1 p.2) (Icc 0 a×ˢuniv))
    (hG:ContinuousOn (fun p:ℝ × I=>G p.1 p.2) (Icc 0 b×ˢuniv))
    (h0:F 0=G 0) :
    ContinuousOn (fun p:ℝ × I=>if p.1≤0 then F (-p.1) p.2 else G p.1 p.2) (Icc (-a) b×ˢuniv):=by
  let P:ℝ × I→ℂ:=fun p=>if p.1≤0 then F (-p.1) p.2 else G p.1 p.2
  have h1:ContinuousOn (fun p:ℝ × I=>F (-p.1) p.2) (Icc (-a) 0×ˢuniv):=
    hF.comp (by fun_prop : ContinuousOn (fun p:ℝ × I=>(-p.1,p.2)) _) (fun p hp=>⟨⟨by linarith [hp.1.2],by linarith [hp.1.1]⟩,mem_univ _⟩)
  have h1':ContinuousOn P (Icc (-a) 0×ˢuniv):=h1.congr fun p hp=>if_pos hp.1.2
  have h2':ContinuousOn P (Icc 0 b×ˢuniv):=hG.congr fun p hp=>by
    dsimp [P]
    rcases hp.1.1.eq_or_lt with h|h
    · have hh:p.1=0:=h.symm
      simp [hh,h0]
    · exact if_neg (not_le.2 h)
  have h:=h1'.union_of_isClosed h2' (isClosed_Icc.prod isClosed_univ) (isClosed_Icc.prod isClosed_univ)
  rw [←union_prod,Icc_union_Icc_eq_Icc (by linarith) hb.le] at h
  exact h
end GeneralMultibrot.ActualMotionQuasisymmetry.RootArmMix

/- The quantitative framed straightening can be chosen with exactly the
given connected boundary model coefficient. Finite rotations are
removed by actual hybrid uniqueness, not by assuming exterior marking
or straightening continuity. -/
module
public import GeneralMultibrot.ActualPrimitiveUniformGlobalFramedHybrid
public import GeneralMultibrot.ActualPrimitiveNormalizedHybridComparisonUnique
public import GeneralMultibrot.ActualAKLSModelRotation
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveUniformGlobalFramedHybrid
open GeneralMultibrot.ActualPrimitiveConnectedHybridUniqueness
open GeneralMultibrot.ActualPrimitiveNormalizedHybridComparisonUnique
open GeneralMultibrot.ActualAKLSModelRotation
open GeneralMultibrot.ActualUniformGRTubingQC GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.ActualUniformGRPrincipal GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.PolynomialCovering (criticalIter_zero)
namespace GeneralMultibrot.ActualPrimitiveUniformFramedConnectedLabel
set_option maxHeartbeats 3500000

theorem actual_uniform_framed_hybrid_exact_connected_label {d:ℕ}(hd:2≤d)
    {ρ R ξ:ℝ}(hρ:0≤ρ)(hρ1:ρ<1)(hR:0<R)(hξ:0<ξ):
    ∃Δ≥1,∀{F:ℂ→ℂ}(L:Frame d F)(hZero:(0:ℂ)∈fill L)
      (hBound:∀z∈closure L.U,‖L.target.ψ z‖≤ρ)
      (hRat:‖deriv L.target.φ 0‖≤R*‖deriv L.source.φ 0‖)
      {a:ℂ}(haM:a∈multibrotSet d)
      (J₀:ℂ≃ₜℂ)(β₀:BeltramiCoeff)(hJ₀:IsQCAnalytic J₀ β₀)(hJ₀0:J₀ 0=0)
      (hJ₀Img:J₀ ''fill L=filledJuliaSet d a)
      {O:Set ℂ}(hO:IsOpen O)(hKO:fill L⊆O)
      (hConj₀:∀z∈O,J₀ (F z)=criticalIter d a (J₀ z))
      (hAE₀:∀ᵐ z:ℂ,z∈fill L→DifferentiableAt ℂ J₀ z),
      ∃W:Set ℂ,IsOpen W∧fill L⊆W∧W⊆L.U∧
      ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,
        IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
        J ''fill L=filledJuliaSet d a∧
        (∀z∈W,J (F z)=criticalIter d a (J z))∧
        (∀ᵐ z:ℂ,z∈fill L→DifferentiableAt ℂ J z)∧
        {w|greenPotential d a w<ξ/(d:ℝ)}⊆J ''W:=by
  obtain ⟨Δ,hΔ,hGen⟩:=actual_uniform_global_framed_hybrid hd hρ hρ1 hR hξ
  refine ⟨Δ,hΔ,?_⟩
  intro F L hZero hBound hRat a haM J₀ β₀ hJ₀ hJ₀0 hJ₀Img O hO hKO hConj₀ hAE₀
  obtain ⟨b,hb,W,hW,hKW,hWU,H,βH,hH,hHK,hH0,hHImg,hConjH,hAEH,hCollar⟩:=hGen L hZero hBound hRat
  by_cases ha0:a=0
  · have hG0:F 0=0:=J₀.injective (by
      rw[hConj₀ 0 (hKO hZero),hJ₀0,ha0,criticalIter,zero_pow (by omega:d≠0),zero_add])
    have hb0:b=0:=by
      have he:=hConjH 0 (hKW hZero)
      rw[hG0,hH0,criticalIter,zero_pow (by omega:d≠0),zero_add] at he
      exact he.symm
    have hba:b=a:=hb0.trans ha0.symm
    exact ⟨W,hW,hKW,hWU,H,βH,hH,hHK,hH0,hba ▸ hHImg,
      fun z hz=>hba ▸ hConjH z hz,hAEH,hba ▸ hCollar⟩
  have haK:a∈filledJuliaSet d a:=by
    rw[mem_filledJuliaSet_iff_green hd]
    nth_rw 2 [←criticalIter_zero (by omega:d>0) a]
    rw[greenPotential_step d hd,
      greenPotential_zero_of_mem hd haM,mul_zero]
  let Q:=J₀.symm.trans H
  have hJ₀eq:hJ₀.1.1.homeomorph (⇑J₀)=J₀:=Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨βI,hI⟩:=hJ₀.inverse_isQCAnalytic
  rw[hJ₀eq] at hI
  obtain ⟨βQ,hQ⟩:=qc_comp hH hI
  have hQ':IsQCAnalytic Q βQ:=hQ
  have hQ0:Q 0=0:=by change H (J₀.symm 0)=0;rw[←hJ₀0,J₀.symm_apply_apply,hH0,hJ₀0]
  let O₁:=J₀ ''(O∩W)
  have hO₁:IsOpen O₁:=J₀.isOpenMap _ (hO.inter hW)
  have hKO₁:filledJuliaSet d a⊆O₁:=hJ₀Img ▸ image_mono (subset_inter hKO hKW)
  have hConjQ:∀z∈O₁,criticalIter d b (Q z)=Q (criticalIter d a z):=by
    rintro _ ⟨z,hz,rfl⟩
    change criticalIter d b (H (J₀.symm (J₀ z)))=H (J₀.symm (criticalIter d a (J₀ z)))
    rw[J₀.symm_apply_apply,←hConj₀ z hz.1,J₀.symm_apply_apply,hConjH z hz.2]
  have hAEQ:∀ᵐ z:ℂ,z∈filledJuliaSet d a→DifferentiableAt ℂ Q z:=by
    rw[←hJ₀Img]
    exact actual_globalized_hybrid_comparison_ae hJ₀ hH hAE₀ hAEH
  obtain ⟨«λ»,hLambdaArg,hLambdaArgP,hba,hQfill⟩:=actual_connected_hybrid_affine_on_fill hd haM hb hQ' hQ0 haK ha0 hO₁ hKO₁ hConjQ hAEQ
  have hIlam:«λ»⁻¹≠0:=inv_ne_zero hLambdaArg
  have hIlamP:(«λ»⁻¹)^d=«λ»⁻¹:=by
    have h:«λ»^d=«λ»:=by rw[←Nat.sub_add_cancel (by omega:1≤d),pow_succ,hLambdaArgP,one_mul]
    rw[inv_pow,h]
  let Rlam:=Homeomorph.mulLeft₀ «λ»⁻¹ hIlam
  let J:=H.trans Rlam
  have hJ(z:ℂ):J z=«λ»⁻¹*H z:=rfl
  obtain ⟨βR,hRQC,hRK⟩:=actual_affine_K_one hIlam 0
  have hRq:IsQCAnalytic Rlam βR:=by
    convert hRQC using 1
    funext z
    change «λ»⁻¹*z=«λ»⁻¹*z+0
    rw[add_zero]
  obtain ⟨β,hJq,hJK⟩:=actual_qc_comp_bound hRq hH
  have hJq':IsQCAnalytic J β:=hJq
  have hJK':β.K≤Δ:=hJK.trans (by rw[hRK,one_mul];exact hHK)
  have hJ0:J 0=0:=by rw[hJ,hH0,mul_zero]
  have hJImg:J ''fill L=filledJuliaSet d a:=by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      have hHw:H w∈filledJuliaSet d b:=hHImg ▸ mem_image_of_mem H hw
      apply (actual_filled_rotation_iff hd hLambdaArgP a _).1
      rw[←hba,hJ,show «λ»*(«λ»⁻¹*H w)=H w by field_simp]
      exact hHw
    · intro hz
      have hLambdaArgz:«λ»*z∈filledJuliaSet d b:=by rw[hba];exact (actual_filled_rotation_iff hd hLambdaArgP a z).2 hz
      obtain ⟨w,hw,he⟩:=hHImg.symm ▸ hLambdaArgz
      exact ⟨w,hw,by rw[hJ,he];field_simp⟩
  have hConjJ:∀z∈W,J (F z)=criticalIter d a (J z):=by
    intro z hz
    rw[hJ,hJ,hConjH z hz,criticalIter,criticalIter,mul_pow,hIlamP,hba,mul_add]
    rw[show «λ»⁻¹*(«λ»*a)=a by field_simp]
  have hAEJ:∀ᵐ z:ℂ,z∈fill L→DifferentiableAt ℂ J z:=by
    filter_upwards[hAEH] with z hz hzK
    exact ((hz hzK).const_mul («λ»⁻¹)).congr_of_eventuallyEq (Eventually.of_forall hJ)
  refine ⟨W,hW,hKW,hWU,J,β,hJq',hJK',hJ0,hJImg,hConjJ,hAEJ,?_⟩
  intro z hz
  have hLambdaArgz:greenPotential d b («λ»*z)<ξ/(d:ℝ):=by rw[hba,actual_green_rotation hd hLambdaArgP];exact hz
  obtain ⟨w,hw,he⟩:=hCollar hLambdaArgz
  exact ⟨w,hw,by rw[hJ,he];field_simp⟩
end GeneralMultibrot.ActualPrimitiveUniformFramedConnectedLabel

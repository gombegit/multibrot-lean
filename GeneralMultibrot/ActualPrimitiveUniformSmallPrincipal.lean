/- Uniform small-coefficient principal stability over ALL actual
principal solutions with one common compact support radius.
The chosen parameter family and reference dynamics may vary
arbitrarily. This upgrades the checked sequential strong MRMT
stability to a quantitative-neighborhood existence statement;
no unstated uniform modulus is assumed. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveStrongPrincipalJoint
public import GeneralMultibrot.RigidityMRMT
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.RigidityMRMT
namespace GeneralMultibrot.ActualPrimitiveUniformSmallPrincipal
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem actual_uniform_small_principal (R:ℝ){ε:ℝ}(hε:0<ε):
    ∃δ>0,∀(b:BeltramiCoeff)(F:ℂ→ℂ),b.normInf≤δ→
      (∀z,R<‖z‖→b.μ z=0)→IsPrincipalSolution b F→
      ∀z,dist (F z) z<ε:=by
  let b₀:BeltramiCoeff:=⟨fun _=>0,measurable_const,by change eLpNormEssSup (0:ℂ→ℂ) volume < 1; rw [eLpNormEssSup_zero]; exact zero_lt_one⟩
  obtain ⟨F₀,hF₀⟩:=exists_isPrincipalSolution b₀ (R:=R) (fun _ _=>rfl)
  have hFid:F₀=id:=by
    obtain ⟨r,u,M,hr,hrTop,hu,huSupp,huEq,hFeq⟩:=hF₀
    have hu0:u=ᵐ[volume] (fun _=>0):=by
      filter_upwards[huEq] with z hz
      simpa[b₀] using hz
    funext z
    rw[hFeq]
    have hC:cauchyTransform u z=0:=by
      unfold cauchyTransform
      have hInt:(∫w:ℂ,u w/(w-z) ∂volume)=0:=by
        calc
          _=∫w:ℂ,(0:ℂ) ∂volume:=integral_congr_ae (hu0.mono fun w hw=>by rw[hw,zero_div])
          _=0:=by simp
      rw[hInt,mul_zero]
    simp[hC]
  have hPrincipal0:IsPrincipalSolution b₀ id:=hFid ▸ hF₀
  by_contra! hn
  let δ:ℕ→ℝ:=fun n=> (1/((n:ℝ)+1))/2
  have hδpos(n:ℕ):0<δ n:=by dsimp[δ];positivity
  have hδB(n:ℕ):δ n≤1/2:=by
    dsimp[δ]
    have h:(1:ℝ)/((n:ℝ)+1)≤1:=(div_le_one₀ (by positivity : 0<(n:ℝ)+1)).2 (by simp)
    linarith
  have hδLim:Tendsto δ atTop (𝓝 0):=by
    simpa[δ] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).div_const 2
  have hEach(n:ℕ):∃b:BeltramiCoeff,∃F:ℂ→ℂ,∃z:ℂ,b.normInf≤δ n∧
      (∀w,R<‖w‖→b.μ w=0)∧IsPrincipalSolution b F∧ε≤dist (F z) z:=by
    obtain ⟨b,F,hNorm,hSupp,hPrin,z,hBad⟩:=hn (δ n) (hδpos n)
    exact ⟨b,F,z,hNorm,hSupp,hPrin,hBad⟩
  choose b F z hNorm hSupp hPrin hBad using hEach
  have hAE:∀ᵐ w:ℂ,Tendsto (fun n=>(b n).μ w) atTop (𝓝 (b₀.μ w)):=by
    filter_upwards[ae_all_iff.2 (fun n=>ae_norm_le_normInf (b n))] with w hw
    change Tendsto (fun n=>(b n).μ w) atTop (𝓝 (0:ℂ))
    apply tendsto_zero_iff_norm_tendsto_zero.2
    exact squeeze_zero (fun _=>norm_nonneg _) (fun n=>(hw n).trans (hNorm n)) hδLim
  have hEss(n:ℕ):eLpNormEssSup (b n).μ volume≤ENNReal.ofReal (1/2:ℝ):=by
    rw[←ENNReal.ofReal_toReal (ne_top_of_lt (b n).bound)]
    exact ENNReal.ofReal_le_ofReal ((hNorm n).trans (hδB n))
  have hEss0:eLpNormEssSup b₀.μ volume≤ENNReal.ofReal (1/2:ℝ):=by
    change eLpNormEssSup (0:ℂ→ℂ) volume ≤ _
    rw [eLpNormEssSup_zero]; exact bot_le
  have hUniform:=isPrincipalSolution_tendstoUniformly_of_ae_tendsto
    (by norm_num:0≤(1/2:ℝ)) (by norm_num:(1/2:ℝ)<1) hEss hEss0 hSupp
    (fun _ _=>rfl) hAE hPrin hPrincipal0
  obtain ⟨n,hn⟩:=(Metric.tendstoUniformly_iff.1 hUniform ε hε).exists
  exact not_lt_of_ge (hBad n) (by simpa [dist_comm] using hn (z n))
end GeneralMultibrot.ActualPrimitiveUniformSmallPrincipal

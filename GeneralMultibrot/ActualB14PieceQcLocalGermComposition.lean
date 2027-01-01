/- Genuine uniform local QC germ bounds. The constant is local;
nonuniform distortions of the parent maps outside the region are
never imported. The same bound glues on an open cover. -/
module
public import GeneralMultibrot.ActualPrimitiveCoverLocalQCGerms
public import GeneralMultibrot.ActualAKLSLocalQCGlobal
public import GeneralMultibrot.ActualAKLSPolynomialQCLift
public import GeneralMultibrot.ActualAKLSQCLocalDistortion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveSmoothGermPatch
open GeneralMultibrot.ActualUniformGRTubingQC
open GeneralMultibrot.ActualAKLSPolynomialQCLift
open GeneralMultibrot.ActualAKLSQCLocalDistortion
open GeneralMultibrot.ActualAKLSLocalQCGlobal
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 3200000

def BoundedLocalQC (F:ℂ→ℂ)(z:ℂ)(K:ℝ):Prop:=∃g:ℂ→ℂ,∃b:NoWanderingDomains.BeltramiCoeff,
  NoWanderingDomains.IsQCAnalytic g b∧b.K≤K∧g=ᶠ[𝓝 z]F

theorem BoundedLocalQC.mono {F:ℂ→ℂ}{z:ℂ}{K M:ℝ}(h:BoundedLocalQC F z K)(hK:K≤M):
    BoundedLocalQC F z M:=by
  obtain ⟨g,b,hg,hb,he⟩:=h
  exact ⟨g,b,hg,hb.trans hK,he⟩

theorem BoundedLocalQC.congr {F G:ℂ→ℂ}{z:ℂ}{K:ℝ}(h:BoundedLocalQC F z K)(he:F=ᶠ[𝓝 z]G):
    BoundedLocalQC G z K:=by
  obtain ⟨g,b,hg,hb,hgF⟩:=h
  exact ⟨g,b,hg,hb,hgF.trans he⟩

theorem BoundedLocalQC.comp {F G:ℂ→ℂ}{z:ℂ}{K M:ℝ}(hG:ContinuousAt G z)
    (h₁:BoundedLocalQC G z K)(h₂:BoundedLocalQC F (G z) M):BoundedLocalQC (F∘G) z (M*K):=by
  obtain ⟨g,b,hg,hb,hEg⟩:=h₁
  obtain ⟨f,a,hf,ha,hEf⟩:=h₂
  obtain ⟨β,hβ,hβK⟩:=actual_qc_comp_bound hf hg
  refine ⟨f∘g,β,hβ,hβK.trans (mul_le_mul ha hb (by linarith[b.one_le_K]) (zero_le_one.trans (a.one_le_K.trans ha))),?_⟩
  filter_upwards[hEg,hG.eventually hEf] with t ht ht'
  exact (congrArg f ht).trans ht'

/-- Quantitative exact extension of a conformal germ: the bound 2
is universal even when the conformal derivative is arbitrarily small. -/
theorem actual_holomorphic_local_QC_two {U:Set ℂ}(hU:IsOpen U){F:ℂ→ℂ}
    (hF:DifferentiableOn ℂ F U){x:ℂ}(hx:x∈U)(hD:deriv F x≠0):BoundedLocalQC F x 2:=by
  obtain ⟨g,hg,hEq⟩:=actual_holomorphic_germ_smooth_extension hU hF hx
  have hgD:DifferentiableAt ℂ g x:=(hF.differentiableAt (hU.mem_nhds hx)).congr_of_eventuallyEq hEq
  have hgd:deriv g x≠0:=by rw[hEq.deriv_eq];exact hD
  obtain ⟨r,q,hr,hq,hqD,hP⟩:=actual_real_smooth_complex_jet_patch hg hgD hgd
  have hrC:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
  obtain ⟨bH,hH,hHK⟩:=actual_small_ambient_correction hq hqD
  obtain ⟨bA,hA,hAK⟩:=actual_affine_QC_one (inv_ne_zero hrC) (-(r:ℂ)⁻¹*x)
  obtain ⟨bB,hB,hBK⟩:=actual_affine_QC_one (mul_ne_zero hgd hrC) (g x)
  obtain ⟨bHA,hHA,hHAK⟩:=actual_qc_comp_bound hH hA
  obtain ⟨bF,hG,hFK⟩:=actual_qc_comp_bound hB hHA
  have hBK':bHA.K≤2:=by
    apply hHAK.trans
    calc bH.K*bA.K≤2*1:=mul_le_mul hHK hAK (by linarith[bA.one_le_K]) (by norm_num)
      _=2:=by norm_num
  refine ⟨_,bF,hG,hFK.trans ?_,?_⟩
  · calc bB.K*bHA.K≤1*2:=mul_le_mul hBK hBK' (by linarith[bHA.one_le_K]) zero_le_one
      _=2:=by norm_num
  · filter_upwards [Metric.ball_mem_nhds x hr,hEq] with z hz hEqz
    have hz':‖z-x‖≤r:=by rw[Metric.mem_ball,dist_eq_norm] at hz;exact hz.le
    have he:=hP z hz'
    dsimp only [Function.comp_apply]
    have hAeq:(r:ℂ)⁻¹*z+ -(r:ℂ)⁻¹*x=(z-x)/(r:ℂ):=by ring
    rw[hAeq,←hEqz]
    linear_combination he

/-- An actual open cover of a plane homeomorphism by uniformly
bounded local QC germs yields the same global analytic coefficient
bound. No sum or product over the number of regions appears. -/
theorem actual_global_QC_of_uniform_local_piece_cover {ι:Type*}
    (V:ι→Set ℂ)(hV:∀i,IsOpen (V i)) (hCov:(⋃i,V i)=univ)
    {H:ℂ→ℂ}(hH:IsHomeomorph H){K:ℝ}(hK:1≤K)
    (G:ι→ℂ→ℂ)(hEq:∀i,EqOn H (G i) (V i))
    (hQC:∀i,∀z∈V i,BoundedLocalQC (G i) z K):
    ∃b:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic H b∧b.K≤K:=by
  apply actual_qc_of_local_global_comparisons hH hK
  intro z
  have hz:z∈⋃i,V i:=by rw[hCov];exact mem_univ _
  obtain ⟨i,hi⟩:=mem_iUnion.1 hz
  exact (hQC i z hi).congr (eventually_of_mem ((hV i).mem_nhds hi) (fun w hw=>(hEq i hw).symm))

end GeneralMultibrot.ActualB14PieceQc

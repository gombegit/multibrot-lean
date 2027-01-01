/- The QC normal-family theorem with genuinely moving bounded,
separated anchor values. The normalization is carried out by
actual similarities and undone at the limit; conformality on
a fixed physical open region passes to the actual limit. -/
module
public import GeneralMultibrot.ActualUniformGRPrincipal
public import GeneralMultibrot.RigidityCompactness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open GeneralMultibrot.ActualUniformGRPrincipal GeneralMultibrot.ActualUniformGRTubingQC
open GeneralMultibrot.RigidityLocalQC
namespace GeneralMultibrot.ActualPrimitiveMovingAnchorQCCompactness
set_option maxHeartbeats 2300000

theorem actual_qc_moving_anchor_subseq {A:ℕ→ℂ→ℂ}{K:ℝ}
    (hQC:∀j,NoWanderingDomains.IsQCGeometric (A j) K)
    {p q:ℂ}(hpq:p≠q){B δ:ℝ}(hδ:0<δ)
    (hP:∀j,‖A j p‖≤B)(hQ:∀j,‖A j q‖≤B)
    (hSep:∀j,δ≤‖A j q-A j p‖)
    {O:Set ℂ}(hO:IsOpen O)(hHol:∀j,DifferentiableOn ℂ (A j) O):
    ∃φ:ℕ→ℕ,∃H:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      StrictMono φ∧NoWanderingDomains.IsQCAnalytic H β∧DifferentiableOn ℂ H O∧
      ∀z:ℂ,Tendsto (fun j=>A (φ j) z) atTop (𝓝 (H z)):=by
  obtain ⟨⟨a,b⟩,_,t,ht,hLim⟩:=((isCompact_closedBall (0:ℂ) B).prod (isCompact_closedBall (0:ℂ) B)).tendsto_subseq
    (x:=fun j:ℕ=>(A j p,A j q)) (fun j=>⟨mem_closedBall_zero_iff.2 (hP j),mem_closedBall_zero_iff.2 (hQ j)⟩)
  have hLa:Tendsto (fun j=>A (t j) p) atTop (𝓝 a):=by
    exact (continuous_fst.tendsto (a,b)).comp hLim
  have hLb:Tendsto (fun j=>A (t j) q) atTop (𝓝 b):=by
    exact (continuous_snd.tendsto (a,b)).comp hLim
  have hDel:Tendsto (fun j=>A (t j) q-A (t j) p) atTop (𝓝 (b-a)):=hLb.sub hLa
  have hPos:δ≤‖b-a‖:=le_of_tendsto_of_tendsto tendsto_const_nhds hDel.norm (Filter.Eventually.of_forall fun j=>hSep (t j))
  have hba:b-a≠0:=norm_pos_iff.1 (hδ.trans_le hPos)
  let w j:=A (t j) q-A (t j) p
  have hw:∀j,w j≠0:=fun j=>norm_pos_iff.1 (hδ.trans_le (hSep (t j)))
  let F(j:ℕ)(z:ℂ):ℂ:=(A (t j) z-A (t j) p)/w j
  have hFqc(j:ℕ):NoWanderingDomains.IsQCGeometric (F j) K:=by
    obtain ⟨β,hβ,hβK⟩:=actual_affine_K_one (inv_ne_zero (hw j)) (-(w j)⁻¹*A (t j) p)
    have hg:NoWanderingDomains.IsQCGeometric ((fun z=> (w j)⁻¹*z+(-(w j)⁻¹*A (t j) p))∘A (t j)) K:=by
      have he:=(geom_of_analytic hβ).comp (hQC (t j))
      rwa [hβK,one_mul] at he
    have hEq:F j=((fun z=> (w j)⁻¹*z+(-(w j)⁻¹*A (t j) p))∘A (t j)):=by funext z;dsimp [F];rw [div_eq_mul_inv];ring
    rwa [hEq]
  have hFp:∀j,F j p=0:=fun j=>by simp [F]
  have hFq:∀j,F j q=1:=fun j=>by dsimp [F,w];exact div_self (hw j)
  obtain ⟨u,G,hu,hG,hConv⟩:=NoWanderingDomains.exists_subseq_tendstoLocallyUniformly_isQCGeometric
    hFqc hpq (show (0:ℂ)≠1 by norm_num) hFp hFq
  let J:=hG.2.1.isHomeomorph.homeomorph G
  have hJ:(⇑J:ℂ→ℂ)=G:=funext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨β,_,hJqc⟩:=NoWanderingDomains.isQCAnalytic_of_isQCGeometric hG.1 hG
  let L:ℂ≃ₜℂ:=(Homeomorph.mulLeft₀ (b-a) hba).trans (Homeomorph.addRight a)
  let H:=J.trans L
  obtain ⟨βA,hA,_⟩:=actual_affine_K_one hba a
  obtain ⟨βH,hHqc⟩:=qc_comp hA hJqc
  have hHform:(⇑H:ℂ→ℂ)=(fun z=>(b-a)*G z+a):=by funext z;simp [H,J,L,IsHomeomorph.homeomorph_apply]
  have hHq:NoWanderingDomains.IsQCAnalytic H βH:=by
    rw [hHform];exact hHqc
  have hFhol(j:ℕ):DifferentiableOn ℂ (F j) O:=
    ((hHol (t j)).sub_const (A (t j) p)).div_const _
  have hGhol:DifferentiableOn ℂ G O:=
    (hConv.tendstoLocallyUniformlyOn.mono (subset_univ O)).differentiableOn
      (Filter.Eventually.of_forall fun j=>hFhol (u j)) hO
  have hHhol:DifferentiableOn ℂ H O:=by
    rw [hHform];exact ((differentiableOn_const (b-a)).mul hGhol).add_const a
  refine ⟨t∘u,H,βH,ht.comp hu,hHq,hHhol,fun z=>?_⟩
  have hGlim:Tendsto (fun j=>F (u j) z) atTop (𝓝 (G z)):=
    hConv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z)
  have hNew:=((hDel.comp hu.tendsto_atTop).mul hGlim).add (hLa.comp hu.tendsto_atTop)
  rw [hHform]
  refine hNew.congr fun j=>?_
  change (A (t (u j)) q-A (t (u j)) p)*((A (t (u j)) z-A (t (u j)) p)/w (u j))+A (t (u j)) p=A (t (u j)) z
  have he:w (u j)≠0:=hw _
  change w (u j)*((A (t (u j)) z-A (t (u j)) p)/w (u j))+A (t (u j)) p=_
  rw [mul_comm (w (u j)) _,div_mul_cancel₀ _ he,sub_add_cancel]

end GeneralMultibrot.ActualPrimitiveMovingAnchorQCCompactness

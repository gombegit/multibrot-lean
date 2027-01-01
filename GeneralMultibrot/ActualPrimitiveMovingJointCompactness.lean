/- Joint compact convergence for actual global QC homeomorphisms
whose two anchor values move in a bounded separated family. The
affine normalization and its inverse tracked before taking limits. -/
module
public import GeneralMultibrot.ActualPrimitiveMatingJointLimits
public import GeneralMultibrot.ActualPrimitiveMovingAnchorQCCompactness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualUniformGRPrincipal GeneralMultibrot.ActualUniformGRTubingQC
open GeneralMultibrot.RigidityLocalQC
namespace GeneralMultibrot.ActualPrimitiveMovingJointCompactness
set_option maxHeartbeats 2500000
theorem actual_two_anchor_QC_subseq_pair {D:ℕ → ℂ≃ₜℂ}{K:ℝ}
    (hD:∀j,NoWanderingDomains.IsQCGeometric (D j) K)
    {p q a b:ℂ}(hpq:p≠q)(hab:a≠b)(h0:∀j,D j p=a)(h1:∀j,D j q=b):
    ∃φ:ℕ → ℕ,∃E:ℂ≃ₜℂ,StrictMono φ∧NoWanderingDomains.IsQCGeometric E K∧
      (∀z,Joint (fun n=>D (φ n)) E z)∧
      (∀z,Joint (fun n=>(D (φ n)).symm) E.symm z):=by
  obtain ⟨φ,G,hφ,hG,hLim⟩:=NoWanderingDomains.exists_subseq_tendstoLocallyUniformly_isQCGeometric
    hD hpq hab h0 h1
  have hInv(j:ℕ):NoWanderingDomains.IsQCGeometric ((D (φ j)).symm) K:=by
    have he:(hD (φ j)).2.1.isHomeomorph.homeomorph (⇑(D (φ j)))=D (φ j):=
      Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
    have hi:=NoWanderingDomains.isQCGeometric_inv_of_isQCGeometric (hD (φ j))
    rwa [he] at hi
  obtain ⟨τ,G',hτ,hG',hLim'⟩:=NoWanderingDomains.exists_subseq_tendstoLocallyUniformly_isQCGeometric
    hInv hab hpq
    (fun n=>by rw [Homeomorph.symm_apply_eq,h0]) (fun n=>by rw [Homeomorph.symm_apply_eq,h1])
  let E:=hG.2.1.isHomeomorph.homeomorph G
  have hE:(⇑E:ℂ → ℂ)=G:=funext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  have hEQ:NoWanderingDomains.IsQCGeometric E K:=hE.symm ▸ hG
  have j1:∀z,Joint (fun n=>D (φ n)) E z:=(actual_joint_iff_local E.continuous).1 (by rwa [hE])
  have j2:∀z,Joint (fun n=>(D (φ (τ n))).symm) G' z:=
    (actual_joint_iff_local hG'.2.1.isHomeomorph.continuous).1 hLim'
  have j3:∀z,Joint (fun n=>D (φ (τ n))) E z:=
    fun z=>(j1 z).at (hτ.tendsto_atTop.comp tendsto_fst) tendsto_snd
  have hComp:∀z,E (G' z)=z:=by
    intro z
    exact tendsto_nhds_unique ((j3 (G' z)).at tendsto_id (j2 z).pt)
      (tendsto_const_nhds.congr fun n=>((D (φ (τ n))).apply_symm_apply z).symm)
  have hG'E:G'=E.symm:=funext fun z=>by rw [←E.symm_apply_apply (G' z),hComp]
  refine ⟨φ∘τ,E,hφ.comp hτ,hEQ,j3,?_⟩
  rwa [←hG'E]

/-- Actual two-anchor moving normalization retains full joint
convergence in both directions, not just pointwise convergence. -/
theorem actual_qc_moving_joint_subseq {A:ℕ → ℂ≃ₜℂ}{K:ℝ}
    (hQC:∀j,NoWanderingDomains.IsQCGeometric (A j) K)
    {p q:ℂ}(hpq:p≠q){B δ:ℝ}(hδ:0<δ)
    (hP:∀j,‖A j p‖≤B)(hQ:∀j,‖A j q‖≤B)
    (hSep:∀j,δ≤‖A j q-A j p‖):
    ∃φ:ℕ → ℕ,∃E:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      StrictMono φ∧NoWanderingDomains.IsQCAnalytic E β∧
      (∀z,Joint (fun j=>A (φ j)) E z)∧
      (∀z,Joint (fun j=>(A (φ j)).symm) E.symm z):=by
  obtain ⟨⟨a,b⟩,_,t,ht,hLim⟩:=((isCompact_closedBall (0:ℂ) B).prod
      (isCompact_closedBall (0:ℂ) B)).tendsto_subseq
    (x:=fun j:ℕ=>(A j p,A j q)) (fun j=>⟨mem_closedBall_zero_iff.2 (hP j),mem_closedBall_zero_iff.2 (hQ j)⟩)
  have hpLim:Tendsto (fun j=>A (t j) p) atTop (𝓝 a):=(continuous_fst.tendsto (a,b)).comp hLim
  have hqLim:Tendsto (fun j=>A (t j) q) atTop (𝓝 b):=(continuous_snd.tendsto (a,b)).comp hLim
  let w j:=A (t j) q-A (t j) p
  have hw(j:ℕ):w j≠0:=norm_pos_iff.1 (hδ.trans_le (hSep (t j)))
  have hwLim:Tendsto w atTop (𝓝 (b-a)):=hqLim.sub hpLim
  have hba:b-a≠0:=norm_pos_iff.1 (hδ.trans_le
    (le_of_tendsto_of_tendsto tendsto_const_nhds hwLim.norm (Filter.Eventually.of_forall fun j=>hSep (t j))))
  let L(j:ℕ):ℂ≃ₜℂ:=(Homeomorph.subRight (A (t j) p)).trans (Homeomorph.mulLeft₀ (w j)⁻¹ (inv_ne_zero (hw j)))
  let F(j:ℕ):ℂ≃ₜℂ:=(A (t j)).trans (L j)
  have hFform(j:ℕ)(z:ℂ):F j z=(A (t j) z-A (t j) p)/w j:=by
    change (w j)⁻¹*(A (t j) z-A (t j) p)=_ ;ring
  have hFqc(j:ℕ):NoWanderingDomains.IsQCGeometric (F j) K:=by
    obtain ⟨γ,hγ,hγK⟩:=actual_affine_K_one (inv_ne_zero (hw j)) (-(w j)⁻¹*A (t j) p)
    have he:=(geom_of_analytic hγ).comp (hQC (t j))
    rw [hγK,one_mul] at he
    have hEq:(⇑(F j):ℂ→ℂ)=((fun z=>(w j)⁻¹*z+(-(w j)⁻¹*A (t j) p))∘A (t j)):=by
      funext z;rw [hFform];dsimp only [Function.comp_apply];ring
    exact hEq.symm ▸ he
  have hF0(j:ℕ):F j p=0:=by rw [hFform,sub_self,zero_div]
  have hF1(j:ℕ):F j q=1:=by rw [hFform];exact div_self (hw j)
  obtain ⟨s,G,hs,hG,hGJ,hGI⟩:=actual_two_anchor_QC_subseq_pair hFqc hpq
    (zero_ne_one:(0:ℂ)≠1) hF0 hF1
  obtain ⟨γ,_,hGQC⟩:=NoWanderingDomains.isQCAnalytic_of_isQCGeometric hG.1 hG
  let T:ℂ≃ₜℂ:=(Homeomorph.mulLeft₀ (b-a) hba).trans (Homeomorph.addRight a)
  let E:=G.trans T
  have hEf(z:ℂ):E z=(b-a)*G z+a:=rfl
  obtain ⟨η,hη,_⟩:=actual_affine_K_one hba a
  obtain ⟨β,hβ⟩:=qc_comp hη hGQC
  have hEQ:NoWanderingDomains.IsQCAnalytic E β:=hβ
  have hAf(j:ℕ)(z:ℂ):A (t (s j)) z=w (s j)*F (s j) z+A (t (s j)) p:=by
    rw [hFform,mul_comm (w (s j)),div_mul_cancel₀ _ (hw _) ,sub_add_cancel]
  have hLinv(j:ℕ)(z:ℂ):(A (t j)).symm z=(F j).symm ((z-A (t j) p)/w j):=by
    apply (F j).injective
    rw [(F j).apply_symm_apply,hFform,(A (t j)).apply_symm_apply]
  have hEInv(z:ℂ):E.symm z=G.symm ((z-a)/(b-a)):=by
    apply E.injective
    rw [E.apply_symm_apply,hEf,G.apply_symm_apply,mul_comm (b-a),div_mul_cancel₀ _ hba,sub_add_cancel]
  refine ⟨t∘s,E,β,ht.comp hs,hEQ,fun z=>?_,fun z=>?_⟩
  · have hW:Tendsto (fun x:ℕ × ℂ=>w (s x.1)) (atTop ×ˢ 𝓝 z) (𝓝 (b-a)):=
      (hwLim.comp hs.tendsto_atTop).comp tendsto_fst
    have hP:Tendsto (fun x:ℕ × ℂ=>A (t (s x.1)) p) (atTop ×ˢ 𝓝 z) (𝓝 a):=
      (hpLim.comp hs.tendsto_atTop).comp tendsto_fst
    change Tendsto (fun x:ℕ × ℂ=>A (t (s x.1)) x.2) (atTop ×ˢ 𝓝 z) (𝓝 (E z))
    rw [hEf];exact ((hW.mul (hGJ z)).add hP).congr (fun x=>(hAf x.1 x.2).symm)
  · have hW:Tendsto (fun x:ℕ × ℂ=>w (s x.1)) (atTop ×ˢ 𝓝 z) (𝓝 (b-a)):=
      (hwLim.comp hs.tendsto_atTop).comp tendsto_fst
    have hP:Tendsto (fun x:ℕ × ℂ=>A (t (s x.1)) p) (atTop ×ˢ 𝓝 z) (𝓝 a):=
      (hpLim.comp hs.tendsto_atTop).comp tendsto_fst
    have hA:Tendsto (fun x:ℕ × ℂ=>(x.2-A (t (s x.1)) p)/w (s x.1)) (atTop ×ˢ 𝓝 z)
        (𝓝 ((z-a)/(b-a))):=(tendsto_snd.sub hP).div hW hba
    change Tendsto (fun x:ℕ × ℂ=>(A (t (s x.1))).symm x.2) (atTop ×ˢ 𝓝 z) (𝓝 (E.symm z))
    rw [hEInv]
    exact ((hGI ((z-a)/(b-a))).at tendsto_fst hA).congr (fun x=>(hLinv (s x.1) x.2).symm)

end GeneralMultibrot.ActualPrimitiveMovingJointCompactness

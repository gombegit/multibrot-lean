/- Reverse boundary test for the same sewn family. Genuine
disconnected approximants force a boundary-valued actual base
label, without hyperbolic density or Julia-null assumptions. -/
module
public import GeneralMultibrot.ActualPrimitivePrincipalJointCompactness
public import GeneralMultibrot.ActualPrimitiveSurgeryExteriorRigidity
public import GeneralMultibrot.ActualUniformGRPrincipal
public import GeneralMultibrot.QCPowerInvariantHolomorphy
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitivePrincipalJointCompactness
open GeneralMultibrot.ActualPrimitiveSurgeryExteriorRigidity
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualUniformGRPrincipal GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.RigidityNoWandering GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrincipalStraightening
open GeneralMultibrot.QCPowerInvariantHolomorphy
namespace GeneralMultibrot.ActualPrimitiveReverseBoundarySewing
set_option maxHeartbeats 6500000

/-- The limit of labels outside M of the same physical local sewn
family cannot have an interior actual base label. -/
theorem actual_sewn_exterior_approximants_force_boundary
    {d:ℕ}(hd:2≤d){H:ℕ→ℂ≃ₜℂ}{H₀:ℂ≃ₜℂ}
    {ρ k:ℝ}(hρ:0≤ρ)(hk:0≤k)(hk1:k<1){α:ℂ}(hα:α≠0)
    {E S:ℕ→ℂ≃ₜℂ}{E₀ S₀:ℂ≃ₜℂ}{β:ℕ→BeltramiCoeff}{β₀:BeltramiCoeff}
    {c:ℕ→ℂ}{c₀:ℂ}
    (hPrincipal:∀j,IsPrincipalSolution (β j) (E j))(hPrincipal₀:IsPrincipalSolution β₀ E₀)
    (hBound:∀j,(β j).normInf≤k)(hSupport:∀j z,ρ<‖z‖→(β j).μ z=0)
    (hSupport₀:∀z,ρ<‖z‖→β₀.μ z=0)
    (hForm:∀j z,S j z=α*(E j z-E j ((H j).symm 0)))
    (hForm₀:∀z,S₀ z=α*(E₀ z-E₀ (H₀.symm 0)))
    (hConjJ:∀j z,S j (qcPower d (H j) z)=criticalIter d (c j) (S j z))
    (hConj₀:∀z,S₀ (qcPower d H₀ z)=criticalIter d c₀ (S₀ z))
    (haM:c₀∈multibrotSet d)(hOutside:∀j,c j∉multibrotSet d)
    (hQ:∀z,Joint (fun j=>qcPower d (H j)) (qcPower d H₀) z)
    (hAnchor:Tendsto (fun j=>(H j).symm 0) atTop (𝓝 (H₀.symm 0))):
    c₀∈frontier (multibrotSet d):=by
  obtain ⟨φ,P,βP,hφ,hP,hPJ,hPI,hPhol,hPN⟩:=
    actual_uniform_principal_joint_subseq hρ hk hk1
      hPrincipal hBound hSupport
  let u:=H₀.symm 0
  let b:=α*(P 0-P u)
  have hEu:Tendsto (fun j=>E (φ j) ((H (φ j)).symm 0)) atTop (𝓝 (P u)):=
    (hPJ u).at tendsto_id (hAnchor.comp hφ.tendsto_atTop)
  have hParam(j:ℕ):c j=α*(E j 0-E j ((H j).symm 0)):=by
    have hh:=hConjJ j ((H j).symm 0)
    have hQzero:qcPower d (H j) ((H j).symm 0)=0:=by simp[qcPower,zero_pow (by omega:d≠0)]
    have hSzero:S j ((H j).symm 0)=0:=by simp[hForm]
    rw[hQzero,hSzero,criticalIter,zero_pow (by omega:d≠0),zero_add,hForm] at hh
    exact hh.symm
  have hc:Tendsto (fun j=>c (φ j)) atTop (𝓝 b):=
    (((hPJ 0).pt.sub hEu).const_mul α).congr (fun j=>(hParam (φ j)).symm)
  let T:=P.trans ((Homeomorph.subRight (P u)).trans (Homeomorph.mulLeft₀ α hα))
  have hTf(z:ℂ):T z=α*(P z-P u):=rfl
  obtain ⟨γ,hγ,_⟩:=actual_affine_K_one hα (-α*P u)
  have hγ':IsQCAnalytic (fun z : ℂ =>α*(z-P u)) γ:=by
    convert hγ using 1
    funext z;ring
  obtain ⟨δ,hTQC⟩:=qc_comp hγ' hP
  have hT:IsQCAnalytic T δ:=hTQC
  have hTJ:∀z,Joint (fun j=>S (φ j)) T z:=by
    intro z
    have hV:Tendsto (fun q : ℕ × ℂ =>E (φ q.1) ((H (φ q.1)).symm 0))
        (atTop ×ˢ 𝓝 z) (𝓝 (P u)):=hEu.comp tendsto_fst
    exact (((hPJ z).sub hV).const_mul α).congr (fun q=>hForm (φ q.1) q.2 |>.symm)
  have hTconj:∀z,T (qcPower d H₀ z)=criticalIter d b (T z):=by
    intro z
    have hLeft:= (hTJ (qcPower d H₀ z)).at tendsto_id ((hQ z).pt.comp hφ.tendsto_atTop)
    have hRight:Tendsto (fun j=>criticalIter d (c (φ j)) (S (φ j) z))
        atTop (𝓝 (criticalIter d b (T z))):=((hTJ z).pt.pow d).add hc
    exact tendsto_nhds_unique_of_eventuallyEq hLeft hRight
      (Eventually.of_forall fun j=>hConjJ (φ j) z)
  let C:=S₀.symm.trans T
  obtain ⟨γ₀,hγ₀,_⟩:=actual_affine_K_one hα (-α*E₀ u)
  have hγ₀':IsQCAnalytic (fun z : ℂ =>α*(z-E₀ u)) γ₀:=by
    convert hγ₀ using 1
    funext z;ring
  obtain ⟨δ₀,hS₀QC⟩:=qc_comp hγ₀' hPrincipal₀.isQCAnalytic
  have hS₀:IsQCAnalytic S₀ δ₀:=by
    rw[show (⇑S₀:ℂ→ℂ)=(fun z=>α*(E₀ z-E₀ u)) from funext hForm₀]
    exact hS₀QC
  have hS₀home:hS₀.1.1.homeomorph (⇑S₀)=S₀:=Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨δI,hSI⟩:=hS₀.inverse_isQCAnalytic
  rw[hS₀home] at hSI
  obtain ⟨ν,hCQC⟩:=qc_comp hT hSI
  have hC:IsQCAnalytic C ν:=hCQC
  have hC₀:C 0=0:=by
    have hS:S₀ u=0:=by rw[hForm₀,show H₀.symm 0=u from rfl,sub_self,mul_zero]
    change T (S₀.symm 0)=0
    have hInv:S₀.symm 0=u:=S₀.injective ((S₀.apply_symm_apply 0).trans hS.symm)
    rw[hInv,hTf,sub_self,mul_zero]
  have hConj:∀z,C (criticalIter d c₀ z)=criticalIter d b (C z):=by
    intro z
    change T (S₀.symm (criticalIter d c₀ z))=criticalIter d b (T (S₀.symm z))
    have he:S₀.symm (criticalIter d c₀ z)=qcPower d H₀ (S₀.symm z):=by
      apply S₀.injective
      rw[S₀.apply_symm_apply,hConj₀,S₀.apply_symm_apply]
    rw[he,hTconj]
  have hZero:(0:ℂ)∈filledJuliaSet d c₀:=(mem_multibrotSet_iff_zero_mem_filled d c₀).1 haM
  have hbM:b∈multibrotSet d:=by
    apply (mem_multibrotSet_iff_zero_mem_filled d b).2
    rw[←filledJulia_image_conjugacy hConj,←hC₀]
    exact mem_image_of_mem C hZero
  have hS₀far:DifferentiableOn ℂ S₀ {z:ℂ|ρ<‖z‖}:=by
    have hE:=qc_holomorphic_of_zero_coeff hPrincipal₀.isQCAnalytic
      (isOpen_lt continuous_const continuous_norm) (Eventually.of_forall fun z hz=>hSupport₀ z hz)
    exact ((hE.sub_const (E₀ u)).const_mul α).congr (fun z _=>hForm₀ z)
  have hTfar:DifferentiableOn ℂ T {z:ℂ|ρ<‖z‖}:=
    ((hPhol.sub_const (P u)).const_mul α).congr (fun z _=>hTf z)
  have hInvFar:Tendsto S₀.symm (cobounded ℂ) (cobounded ℂ):=by
    rw[Metric.cobounded_eq_cocompact]
    exact S₀.symm.isClosedEmbedding.tendsto_cocompact
  obtain ⟨R,hR,heR⟩:=(hasBasis_cobounded_norm (E:=ℂ)).eventually_iff.1
    ((tendsto_norm_cobounded_atTop.comp hInvFar).eventually_gt_atTop ρ)
  have hCFar:DifferentiableOn ℂ C {z:ℂ|R<‖z‖}:=by
    intro z hz
    have hz' : R<‖z‖:=hz
    have hzW:ρ<‖S₀.symm z‖:=heR (show z∈{x:ℂ|R≤‖x‖} from hz'.le)
    have hO:IsOpen {w:ℂ|ρ<‖w‖}:=isOpen_lt continuous_const continuous_norm
    have hSd:=hS₀far.differentiableAt (hO.mem_nhds hzW)
    have hSd0:deriv S₀ (S₀.symm z)≠0:=
      TauCeti.deriv_ne_zero_of_injOn hS₀far hO S₀.injective.injOn hzW
    have hSIder:=hSd.hasDerivAt.of_local_left_inverse S₀.symm.continuous.continuousAt hSd0
      (Eventually.of_forall S₀.apply_symm_apply)
    exact ((hTfar.differentiableAt (hO.mem_nhds hzW)).comp z hSIder.differentiableAt).differentiableWithinAt
  have hE₀N:Tendsto (fun z=>E₀ z-z) (cobounded ℂ) (𝓝 0):=by
    rw[Metric.cobounded_eq_cocompact]
    exact hPrincipal₀.tendsto_sub_id_cocompact
  have hDif:Tendsto (fun z : ℂ =>T z-S₀ z) (cobounded ℂ)
      (𝓝 (α*(E₀ u-P u))):=by
    have hh:=((hPN.sub hE₀N).add_const (E₀ u-P u)).const_mul α
    simpa using hh.congr (fun z=>by rw[hTf,hForm₀];ring)
  have hCdiff:Tendsto (fun z : ℂ =>C z-z) (cobounded ℂ) (𝓝 (α*(E₀ u-P u))):=
    (hDif.comp hInvFar).congr (fun z=>by change T (S₀.symm z)-S₀ (S₀.symm z)=T (S₀.symm z)-z;rw[S₀.apply_symm_apply])
  have hRatio:Tendsto (fun z : ℂ =>C z/z) (cobounded ℂ) (𝓝 1):=by
    have hh:=((hCdiff.mul (tendsto_inv₀_cobounded (α:=ℂ))).const_add (1:ℂ))
    simp only[mul_zero,add_zero] at hh
    apply hh.congr'
    filter_upwards[eventually_ne_zero_cobounded] with z hz
    field_simp <;> ring
  have hbCl:b∈closure (multibrotSet d)ᶜ:=
    mem_closure_of_tendsto hc (Eventually.of_forall fun j=>hOutside (φ j))
  have hbFront:b∈frontier (multibrotSet d):=by
    rw[frontier_eq_closure_inter_closure]
    exact ⟨subset_closure hbM,hbCl⟩
  have hChome:hC.1.1.homeomorph (⇑C)=C:=
    Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨νI,hCI⟩:=hC.inverse_isQCAnalytic
  rw[hChome] at hCI
  have hConjI:∀z,C.symm (criticalIter d b z)=criticalIter d c₀ (C.symm z):=by
    intro z
    apply C.injective
    rw[C.apply_symm_apply,hConj,C.apply_symm_apply]
  have hCInvFar:Tendsto C.symm (cobounded ℂ) (cobounded ℂ):=by
    rw[Metric.cobounded_eq_cocompact]
    exact C.symm.isClosedEmbedding.tendsto_cocompact
  obtain ⟨R',hR',heR'⟩:=(hasBasis_cobounded_norm (E:=ℂ)).eventually_iff.1
    ((tendsto_norm_cobounded_atTop.comp hCInvFar).eventually_gt_atTop R)
  have hCIFar:DifferentiableOn ℂ C.symm {z:ℂ|R'<‖z‖}:=by
    intro z hz
    have hz':R'<‖z‖:=hz
    have hzW:R<‖C.symm z‖:=heR' (show z∈{x:ℂ|R'≤‖x‖} from hz'.le)
    have hO:IsOpen {w:ℂ|R<‖w‖}:=isOpen_lt continuous_const continuous_norm
    have hCd:=hCFar.differentiableAt (hO.mem_nhds hzW)
    have hCd0:deriv C (C.symm z)≠0:=
      TauCeti.deriv_ne_zero_of_injOn hCFar hO C.injective.injOn hzW
    have hCIder:=hCd.hasDerivAt.of_local_left_inverse C.symm.continuous.continuousAt hCd0
      (Eventually.of_forall C.apply_symm_apply)
    exact hCIder.differentiableAt.differentiableWithinAt
  have hCIDiff:Tendsto (fun z : ℂ=>C.symm z-z) (cobounded ℂ)
      (𝓝 (-(α*(E₀ u-P u)))):=by
    refine ((hCdiff.comp hCInvFar).neg).congr fun z=>?_
    change -(C (C.symm z)-C.symm z)=C.symm z-z
    rw[C.apply_symm_apply];ring
  have hCIRatio:Tendsto (fun z : ℂ=>C.symm z/z) (cobounded ℂ) (𝓝 1):=by
    have hh:=((hCIDiff.mul (tendsto_inv₀_cobounded (α:=ℂ))).const_add (1:ℂ))
    simp only[mul_zero,add_zero] at hh
    apply hh.congr'
    filter_upwards[eventually_ne_zero_cobounded] with z hz
    field_simp <;> ring
  have hEq:b=c₀:=actual_boundary_rigidity_from_far_holomorphic_conjugacy hd
    hbFront hbM haM hCI hConjI hCIFar hCIRatio
  exact hEq ▸ hbFront
end GeneralMultibrot.ActualPrimitiveReverseBoundarySewing

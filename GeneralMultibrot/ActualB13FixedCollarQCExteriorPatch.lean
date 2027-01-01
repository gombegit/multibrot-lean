/- Uniform exterior patch with the radius chosen BEFORE the
finite comparison horizon. A fixed analytic exterior extension
and two fixed compact control sets determine a single round
support. For any original finite Q and its normalized conjugate
F, the entire source control compact is preserved; only the
distortion of the fragment, never the exterior threshold, may
depend on F. -/
module
public import GeneralMultibrot.ActualB13ExteriorQCFragment
public import GeneralMultibrot.ActualB13UniformPhysicalPatchCompact
public import GeneralMultibrot.ActualB13NormalizedExteriorPatch
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualCanonicalExteriorPair GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.ActualAKLSAnnularQCFragment GeneralMultibrot.ActualAKLSQCLocalDistortion
open GeneralMultibrot.ActualUniformGRTubingQC
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.RigidityGlobalTransfer (eventually_ne_zero_cobounded)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000

theorem actual_fixed_round_support_QC_patch {B:ℂ→ℂ}{R:ℝ}
    (G:ℂ≃ₜℂ){βG:NoWanderingDomains.BeltramiCoeff}
    (hG:NoWanderingDomains.IsQCAnalytic G βG)
    (hOut:∀z:ℂ,R≤‖z‖→G z=B z)
    {Ca Cb:Set ℂ}(hCa:IsCompact Ca)(hCb:IsCompact Cb)(hCan:Ca.Nonempty):
    ∃S:ℝ,0<S∧∀F:ℂ≃ₜℂ,∀βF:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic F βF→F '' Ca⊆Cb→
      ∃P:ℂ≃ₜℂ,∃βP:NoWanderingDomains.BeltramiCoeff,
        NoWanderingDomains.IsQCAnalytic P βP∧EqOn P F Ca∧
        ∀z:ℂ,S≤‖z‖→P z=B z:=by
  obtain ⟨ρ,hρ⟩:=(hCa.union (hCb.image G.symm.continuous)).isBounded.subset_closedBall (0:ℂ)
  let S:=max 1 (max ρ R+1)
  have hS:0<S:=zero_lt_one.trans_le (le_max_left _ _)
  have hρS:ρ<S:=by
    apply lt_of_lt_of_le _ (le_max_right _ _)
    linarith[le_max_left ρ R]
  have hRS:R≤S:=by
    apply le_trans _ (le_max_right _ _)
    linarith[le_max_right ρ R]
  have hCaS:Ca⊆ball 0 S:=by
    intro z hz
    exact mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 (hρ (Or.inl hz))).trans_lt hρS)
  have hCbS:G.symm '' Cb⊆ball 0 S:=by
    intro z hz
    exact mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 (hρ (Or.inr hz))).trans_lt hρS)
  refine ⟨S,hS,?_⟩
  intro F βF hF hImage
  obtain ⟨βI,hI⟩:=hG.inverse_isQCAnalytic
  have he : hG.1.1.homeomorph G = G := by ext z; rfl
  rw [he] at hI
  have hI':NoWanderingDomains.IsQCAnalytic G.symm βI:=hI
  obtain ⟨βQ,hQ,_⟩:=actual_qc_comp_bound hI' hF
  let Q:=G.symm∘F
  have hQ':NoWanderingDomains.IsQCAnalytic Q βQ:=hQ
  have hQS:Q '' Ca⊆ball 0 S:=by
    rintro z ⟨w,hw,rfl⟩
    exact hCbS ⟨F w,hImage ⟨w,hw,rfl⟩,rfl⟩
  obtain ⟨T,βT,hT,⟨U,hU,hCU,hEq⟩,t,ht,hTOut⟩:=
    actual_disk_QC_fragment_radius hQ' hS hCa hCan hCaS hQS
  obtain ⟨βP,hP,_⟩:=actual_qc_comp_bound hG hT
  let Ph:=hP.1.1.homeomorph (G∘T)
  have hPh:NoWanderingDomains.IsQCAnalytic Ph βP:=hP
  refine ⟨Ph,βP,hPh,?_,?_⟩
  · intro z hz
    change G (T z)=F z
    rw[hEq (hCU hz)]
    exact G.apply_symm_apply (F z)
  · intro z hz
    change G (T z)=B z
    rw[hTOut _ (ht.le.trans hz)]
    exact hOut _ (hRS.trans hz)

theorem actual_fixed_normalized_exterior_QC_patch {d:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {Ca Cb:Set ℂ}(hCa:IsCompact Ca)(hCb:IsCompact Cb)(hCan:Ca.Nonempty):
    ∃H:ℝ,0<H∧∀F:ℂ≃ₜℂ,∀βF:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic F βF→F '' Ca⊆Cb→
      ∃P:ℂ≃ₜℂ,∃βP:NoWanderingDomains.BeltramiCoeff,
        NoWanderingDomains.IsQCAnalytic P βP∧EqOn P F Ca∧
        ∀t≥H,∀θ:ℝ,P (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ):=by
  let B:ℂ→ℂ:=fun z=>globalChi d hd b (globalPhi d hd a z)
  obtain ⟨hI,hD,hPrincipal,_⟩:=actual_exterior_conjugacy d hd ha hb
  let Ea:=actual_global_exterior_pair hd ha
  let Eb:=actual_global_exterior_pair hd hb
  obtain ⟨p,hp,hMax⟩:=(isCompact_filledJuliaSet hd a).exists_isMaxOn ⟨0,ha⟩ continuous_norm.continuousOn
  let R:=1+‖p‖
  have hR:0<R:=by dsimp[R];positivity
  have hOut(z:ℂ)(hz:z∈{z:ℂ|R<‖z‖}):z∈(filledJuliaSet d a)ᶜ:=by
    intro h
    have he : ‖z‖ ≤ ‖p‖ := hMax h
    change R<‖z‖ at hz
    dsimp[R] at hz
    linarith
  have hDiff:DifferentiableOn ℂ B {z:ℂ|R<‖z‖}:=hD.mono hOut
  have hInj:InjOn B {z:ℂ|R<‖z‖}:=hI.mono hOut
  have hNe(z:ℂ)(hz:R<‖z‖):B z≠0:=by
    have h:=Eb.phi_maps (Ea.theta_maps (hOut z hz))
    intro he
    apply h
    change B z ∈ filledJuliaSet d b
    rw [he]
    exact hb
  have hRatio:Tendsto (fun z:ℂ=>B z/z) (cobounded ℂ) (𝓝 1):=by
    have h:=hPrincipal.mul (tendsto_inv₀_cobounded (α:=ℂ))
    have h':Tendsto (fun z:ℂ=>1+(B z-z)*z⁻¹) (cobounded ℂ) (𝓝 1):=by
      simpa using h.const_add 1
    refine h'.congr' ?_
    filter_upwards[eventually_ne_zero_cobounded] with z hz
    field_simp
    ring
  obtain ⟨G,βG,hG,R',hR',hGout⟩:=actual_analytic_exterior_QC_extension hR hDiff hInj hNe one_ne_zero hRatio
  let Gh:=hG.1.1.homeomorph G
  obtain ⟨S,hS,hAll⟩:=actual_fixed_round_support_QC_patch Gh hG hGout hCa hCb hCan
  let H:=max 1 (Real.log (max 1 S)+Real.log (1+‖a‖)+1)
  have hH:0<H:=zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨H,hH,?_⟩
  intro F βF hF hImg
  obtain ⟨P,βP,hP,hEq,hPout⟩:=hAll F βF hF hImg
  refine ⟨P,βP,hP,hEq,?_⟩
  intro t ht θ
  let z:=directPhysicalStrip hd a (t,θ)
  have ht0:0<t:=hH.trans_le ht
  have hZ:greenPotential d a z=t:=directPhysicalStrip_green hd ha (q:=(t,θ)) ht0
  have hZS:S≤‖z‖:=by
    by_contra! hlt
    have hM:max 1 ‖z‖≤max 1 S:=max_le_max_left _ hlt.le
    have hlog:=Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hM
    have herr:=greenPotential_error d hd a z
    change greenPotential d a z=t at hZ
    rw[hZ] at herr
    have hH':Real.log (max 1 S)+Real.log (1+‖a‖)+1≤t:=(le_max_right _ _).trans ht
    unfold logPlus at herr
    linarith [neg_le_of_abs_le herr]
  rw[hPout z hZS]
  change globalChi d hd b (globalPhi d hd a z)=_
  have hΦ:=ray_phi hd (globalChart d hd) ha (norm_phaseAngle θ) ht0
  change globalPhi d hd a z=(Real.exp t:ℂ)*phaseAngle θ at hΦ
  rw[hΦ]
  rfl

end GeneralMultibrot.ActualNormalizedFilledEnd

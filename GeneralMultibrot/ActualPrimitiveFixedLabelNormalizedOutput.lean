/- Genuine fixed-label normalized Tan output on a chosen strict
physical cap, using the SAME already constructed principal family.
The normalized global hybrid chart, exact filled core and strict
source room are retained. No new principal choice. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveGivenPrincipalBanachProjector
public import GeneralMultibrot.ActualPrimitiveMatedProjectorMarked
public import GeneralMultibrot.ActualPrimitiveMatedPrescribedSandwich
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveMatedPrescribedSandwich
open GeneralMultibrot.ActualPrimitiveMatedProjectorMarked
open GeneralMultibrot.ActualPrimitiveGivenPrincipalBanachProjector
open GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
open GeneralMultibrot.ActualPrimitiveBanachSlice
namespace GeneralMultibrot.ActualPrimitiveFixedLabelNormalizedOutput
set_option autoImplicit false
set_option maxHeartbeats 5000000
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E]

theorem actual_fixed_label_normalized_output
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    (hHy:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z)
    {b c h e:ℝ}(hh:0<h)(hhb:h<b)(hbc:b≤c)
    (hce:c/(d:ℝ)<e)(heh:e<h)
    (hBase:DifferentiableOn ℂ (conjugateIter d y H) {z|matedGreen d y H z<h})
    (hJet:iteratedDeriv d (conjugateIter d y H) (H 0)=(d.factorial:ℂ))
    {P:Set E}(hP:IsOpen P){p₀:E}(hp₀:p₀∈P)
    {β:E→BeltramiCoeff}{D:E→ℂ≃ₜℂ}
    (hD:∀p∈P,IsPrincipalSolution (β p) (D p))
    (hD0:D p₀=Homeomorph.refl ℂ)
    {ν:E→ℂ→ℂ}{α:ℂ→ℂ}
    (hTower:∀p∈P,Tower (conjugateIter d y H)
      {z:ℂ|matedGreen d y H z<h} α (ν p) (β p).μ)
    (hHol:∀p∈P,DifferentiableOn ℂ ((D p)∘conjugateIter d y H∘(D p).symm)
      ((D p) '' {z|matedGreen d y H z<h}))
    (hJoint:AnalyticOnNhd ℂ (fun q:E × ℂ=>D q.1 q.2)
      (P×ˢ {z|matedGreen d y H z∈Icc 0 (c/(d:ℝ))∪Icc b c}ᶜ)):
    let W:={z:ℂ|matedGreen d y H z<e}
    ∃ε>0,∃u:E→ℂ,∃g:E→Tan d W,∃J:E→ℂ≃ₜℂ,∃κ:E→BeltramiCoeff,
      ball p₀ ε⊆P∧u p₀=1∧J p₀=H∧
      AnalyticOnNhd ℂ (fun p=>D p (H 0)) (ball p₀ ε)∧
      AnalyticOnNhd ℂ u (ball p₀ ε)∧
      DifferentiableOn ℂ g (ball p₀ ε)∧
      (∀p∈ball p₀ ε,u p≠0∧IsQCAnalytic (J p) (κ p)∧J p 0=0∧
        (∀z,J p z=u p*(D p (H z)-D p (H 0)))∧
        (∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ (J p) z)∧
        J p '' {z|greenPotential d y z≤(c/(d:ℝ)+e)/2}⊆W∧
        closure W⊆J p '' {z|greenPotential d y z<(e+h)/2}∧
        (∀z∈closure W,fn (g p) z=(J p) (criticalIter d y ((J p).symm z)))):=by
  classical
  dsimp only
  let τ:=matedGreen d y H
  let W:={z:ℂ|τ z<e}
  let l:=(e+h)/2
  let v:=(e+l)/2
  let U:={z:ℂ|τ z<l}
  let Wplus:={z:ℂ|τ z<v}
  let i:=(c/(d:ℝ)+e)/2
  have hc:0<c:=hh.trans (hhb.trans_le hbc)
  have he:0<e:=(div_pos hc (by positivity:(0:ℝ)<d)).trans hce
  have hel:e<l:=by dsimp[l];linarith
  have hlh:l<h:=by dsimp[l];linarith
  have hev:e<v:=by dsimp[v];linarith
  have hvl:v<l:=by dsimp[v];linarith
  have hci:c/(d:ℝ) < i:=by dsimp[i];linarith
  have hie:i<e:=by dsimp[i];linarith
  obtain ⟨hWo,hWs,hWb,hWk,hWcl,hWz⟩:=actual_mated_open_cap hd hy H he
  obtain ⟨hUo,hUs,hUb,hUk,hUcl,hUz⟩:=actual_mated_open_cap hd hy H (he.trans hel)
  obtain ⟨hVo,hVs,hVb,hVk,hVcl,hVz⟩:=actual_mated_open_cap hd hy H (he.trans hev)
  have hWW:closure W⊆Wplus:=fun z hz=>(show τ z ≤ e from hWcl hz).trans_lt hev
  have hRoom:∀z∈closure Wplus,H 0+(1:ℂ)⁻¹*z∈U:=by
    intro z hz
    simp only[hH0,zero_add,inv_one,one_mul]
    exact (show τ z ≤ v from hVcl hz).trans_lt hvl
  have hScale:(1:ℂ)^(d-1)=iteratedDeriv d (conjugateIter d y H) (H 0)/(d.factorial:ℂ):=by
    rw[one_pow,hJet,div_self];exact_mod_cast Nat.factorial_ne_zero d
  let F:E→ℂ→ℂ:=fun p=>D p
  obtain ⟨ε,hε,u,g,hεP,hu0,hA,hU,hU0,hG,hFormula⟩:=
    actual_given_principal_banach_projector hd hy hH hh hhb hbc (hce.trans hel) hlh
      hBase hP hp₀ hUo hUk hUz hUcl hWo hWb (hH0 ▸ hWz) hVo hVk hWW
      (by norm_num:(1:ℂ)≠0) hScale hRoom β F D
      (fun p hp=>⟨hD p hp,rfl⟩) hHol hD0 hJoint
  have hpε:p₀∈ball p₀ ε:=mem_ball_self hε
  have hα:ContinuousAt u p₀:=(hU p₀ hpε).continuousAt
  have hAcont:ContinuousAt (fun p=>D p (H 0)) p₀:=(hA p₀ hpε).continuousAt
  have hInner:normalizeReference H (u p₀) (hu0.symm ▸ (one_ne_zero:(1:ℂ)≠0)) '' {z|τ z ≤ i}⊆W:=by
    rintro _ ⟨z,hz,rfl⟩
    rw[normalizeReference_apply,hu0,hH0,sub_zero,one_mul]
    exact (show τ z ≤ i from hz).trans_lt hie
  have hOuter:closure W⊆normalizeReference H (u p₀) (hu0.symm ▸ (one_ne_zero:(1:ℂ)≠0)) '' {z|τ z<l}:=by
    intro z hz
    refine ⟨z,(show τ z ≤ e from hWcl hz).trans_lt hel,?_⟩
    rw[normalizeReference_apply,hu0,hH0,sub_zero,one_mul]
  have hSand:=actual_mated_prescribed_stable_sandwich hd hy H hh hhb hbc hci
    (hie.trans hel) hlh hP hp₀ F D hJoint (fun _ _=>rfl) hD0 u hα
    (hu0.symm ▸ (one_ne_zero:(1:ℂ)≠0)) hAcont hWo hWs hInner hOuter
  have hCapture:∀z,τ z=i→u p₀*(z-H 0)∈W:=by
    intro z hz
    rw[hu0,hH0,sub_zero,one_mul]
    exact hz.trans_lt hie
  have hMarked:=actual_projector_same_marked_y hd y hH hHy hh hhb hbc hci
    (hie.trans heh) isOpen_ball hpε β F D
    (fun p hp=>⟨(hD p (hεP hp)).isQCAnalytic,rfl⟩) hD0
    (hJoint.mono (prod_mono hεP subset_rfl))
    (fun p hp=>hTower p (hεP hp)) u hα (hu0.symm ▸ (one_ne_zero:(1:ℂ)≠0)) hAcont hWo hWs hCapture g hFormula
  have hAll:∀ᶠ p in 𝓝 p₀,p∈ball p₀ ε∧
    ∃J:ℂ≃ₜℂ,∃κ:BeltramiCoeff,IsQCAnalytic J κ∧J 0=0∧
      (∀z,J z=u p*(D p (H z)-D p (H 0)))∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ J z)∧
      J '' {z|greenPotential d y z ≤ i}⊆W∧
      closure W⊆J '' {z|greenPotential d y z<l}∧
      (∀z∈closure W,fn (g p) z=J (criticalIter d y (J.symm z))):=by
    filter_upwards[ball_mem_nhds _ hε,hSand,hMarked] with p hp hs hm
    obtain ⟨A,hAeq,hAz,hAi,hAo⟩:=hs
    obtain ⟨J,κ,hQ,hJeq,hJz,hHybrid,hFill,hConj⟩:=hm
    have hJA:J=A:=Homeomorph.ext fun z=>(hJeq z).trans (hAeq z).symm
    refine ⟨hp,J,κ,hQ,hJz,hJeq,hHybrid,?_,?_,?_⟩
    · rw[hJA];exact hAi
    · rw[hJA];exact hAo
    · intro z hz
      have h:=hConj (J.symm z) (by rwa[J.apply_symm_apply])
      rwa[J.apply_symm_apply] at h
  obtain ⟨η,hη,hB⟩:=Metric.mem_nhds_iff.1 hAll
  have hData:∀p∈ball p₀ η,
    ∃J:ℂ≃ₜℂ,∃κ:BeltramiCoeff,IsQCAnalytic J κ∧J 0=0∧
      (∀z,J z=u p*(D p (H z)-D p (H 0)))∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ J z)∧
      J '' {z|greenPotential d y z ≤ i}⊆W∧
      closure W⊆J '' {z|greenPotential d y z<l}∧
      (∀z∈closure W,fn (g p) z=J (criticalIter d y (J.symm z))):=
    fun p hp=>(hB hp).2
  let J:E→ℂ≃ₜℂ:=fun p=>if hp:p∈ball p₀ η then (hData p hp).choose else H
  let κ:E→BeltramiCoeff:=fun p=>if hp:p∈ball p₀ η then (hData p hp).choose_spec.choose else βH
  have hJdata(p:E)(hp:p∈ball p₀ η):IsQCAnalytic (J p) (κ p)∧J p 0=0∧
      (∀z,J p z=u p*(D p (H z)-D p (H 0)))∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ (J p) z)∧
      J p '' {z|greenPotential d y z ≤ i}⊆W∧
      closure W⊆J p '' {z|greenPotential d y z<l}∧
      (∀z∈closure W,fn (g p) z=J p (criticalIter d y ((J p).symm z))):=by
    dsimp[J,κ];rw[dif_pos hp,dif_pos hp]
    exact (hData p hp).choose_spec.choose_spec
  have hηε:ball p₀ η⊆ball p₀ ε:=fun p hp=>(hB hp).1
  have hJ0:J p₀=H:=Homeomorph.ext fun z=>by
    rw[(hJdata p₀ (mem_ball_self hη)).2.2.1 z,hu0,hD0,hH0]
    simp
  exact ⟨η,hη,u,g,J,κ,hηε.trans hεP,hu0,hJ0,hA.mono hηε,hU.mono hηε,hG.mono hηε,
    fun p hp=>⟨hU0 p (hηε hp),hJdata p hp⟩⟩
end GeneralMultibrot.ActualPrimitiveFixedLabelNormalizedOutput

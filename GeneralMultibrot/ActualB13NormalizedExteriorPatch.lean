/- Install the genuine high Böttcher conjugacy on a finite
original-to-model QC comparison without modifying any chosen
compact physical path data. -/
module
public import GeneralMultibrot.ActualB13ExteriorQCFragment
public import GeneralMultibrot.ActualCanonicalExteriorPair
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualCanonicalExteriorPair
open GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2800000

theorem actual_normalized_exterior_QC_patch {d:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d){F:ℂ→ℂ}
    {βF:NoWanderingDomains.BeltramiCoeff}(hF:NoWanderingDomains.IsQCAnalytic F βF)
    {K:Set ℂ}(hK:IsCompact K)(hKn:K.Nonempty):
    ∃H:ℂ→ℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H β∧
      (∃U:Set ℂ,IsOpen U∧K⊆U∧EqOn H F U)∧
      EqOn H F K∧
      ∃h>0,∀u:ℂ,‖u‖=1→∀t≥h,
        H (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
          rayPt (fun p=>globalChi d hd p.1 p.2) b u t:=by
  let B:ℂ→ℂ:=fun z=>globalChi d hd b (globalPhi d hd a z)
  obtain ⟨hI,hD,hPrincipal,_⟩:=actual_exterior_conjugacy d hd ha hb
  let Ea:=actual_global_exterior_pair hd ha
  let Eb:=actual_global_exterior_pair hd hb
  have h0:(0:ℂ)∈filledJuliaSet d b:=hb
  have hKa:=isCompact_filledJuliaSet hd a
  obtain ⟨p,hp,hMax⟩:=hKa.exists_isMaxOn ⟨0,ha⟩ continuous_norm.continuousOn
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
    change B z∉filledJuliaSet d b at h
    rw[he] at h
    exact h h0
  have hRatio:Tendsto (fun z:ℂ=>B z/z) (cobounded ℂ) (𝓝 1):=by
    have h:=hPrincipal.mul (tendsto_inv₀_cobounded (α:=ℂ))
    have h':Tendsto (fun z:ℂ=>1+(B z-z)*z⁻¹) (cobounded ℂ) (𝓝 1):=by
      simpa using h.const_add 1
    refine h'.congr' ?_
    filter_upwards [Bornology.eventually_ne_cobounded (0:ℂ)] with z hz
    field_simp [hz]
    <;> ring
  obtain ⟨G,βG,hG,R',hR',hGout⟩:=actual_analytic_exterior_QC_extension hR hDiff hInj hNe one_ne_zero hRatio
  obtain ⟨H,β,hH,hU,hEq,S,hS,hHout⟩:=actual_QC_compact_and_exterior_patch hF hG hK hKn hGout
  let h:=max 1 (Real.log (max 1 S)+Real.log (1+‖a‖)+1)
  have hh:0<h:=zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨H,β,hH,hU,hEq,h,hh,?_⟩
  intro u hu t ht
  let z:=rayPt (fun p=>globalChi d hd p.1 p.2) a u t
  have ht0:0<t:=hh.trans_le ht
  have hZ:=ray_green hd (globalChart d hd) ha hu ht0
  have hZS:S≤‖z‖:=by
    by_contra! hlt
    have hM:max 1 ‖z‖≤max 1 S:=max_le_max_left _ hlt.le
    have hlog:=Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hM
    have herr:=greenPotential_error d hd a z
    change greenPotential d a z=t at hZ
    rw[hZ] at herr
    have hh':Real.log (max 1 S)+Real.log (1+‖a‖)+1≤t:=(le_max_right _ _).trans ht
    unfold logPlus at herr
    linarith [neg_le_of_abs_le herr]
  rw[hHout z hZS]
  change globalChi d hd b (globalPhi d hd a z)=_
  have hΦ:=ray_phi hd (globalChart d hd) ha hu ht0
  rw[hΦ]
  rfl

end GeneralMultibrot.ActualNormalizedFilledEnd

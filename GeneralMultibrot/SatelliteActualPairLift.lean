/- Actual Stage F: lift the fixed-end physical homotopy through any
specified actual universal disk cover. The resulting admissible path
has its required exact lifts as endpoints, not just projected endpoints. -/
module
public import GeneralMultibrot.SatelliteActualAdmissibleRetraction
public import GeneralMultibrot.SatelliteActualHyperbolicVariation
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal NNReal unitInterval UpperHalfPlane
open GeneralMultibrot.ActualMotionQuasisymmetry GeneralMultibrot.SatelliteActualAdmissibleRetraction
open GeneralMultibrot.SatelliteActualHyperbolicVariation
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedPunctureCharts
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.UnboundedFiniteOrbitArea
open GeneralMultibrot.UnboundedActualHalfplaneMaps GeneralMultibrot.UnboundedShortenDiskAdapter
open GeneralMultibrot.UnboundedActualPairPath GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedShorten
namespace GeneralMultibrot.SatelliteActualPairLift
set_option maxHeartbeats 3500000

/-- Local Lipschitz regularity of a physical lifted curve under a
locally conformal cover, including a constant-ended path extension. -/
lemma lifted_path_lip {X:Set ℂ} {Q:ℂ→ℂ} (hQ:Univ X Q) {x y u v:ℂ}
    {δ:Path u v} {γ:Path x y} (hm:∀t,δ t∈ball (0:ℂ) 1)
    (he:∀t,Q (δ t)=γ t) (hγ:LocallyLipschitz γ.extend):
    LocallyLipschitz δ.extend:=by
  intro t
  have hδ:δ.extend t∈ball (0:ℂ) 1:=extend_mem hm t
  have he' : ∀ t:ℝ,Q (δ.extend t)=γ.extend t:=fun t=>he _
  have hs:HasStrictDerivAt Q (deriv Q (δ.extend t)) (δ.extend t):=
    (hQ.diff.analyticAt (isOpen_ball.mem_nhds hδ)).hasStrictDerivAt
  have hn:=hQ.deriv_ne _ hδ
  let g:=hs.localInverse Q _ _ hn
  have hg:=hs.to_localInverse hn
  obtain ⟨K,S,hS,hL⟩:=hg.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨K',S',hS',hL'⟩:=hγ t
  have hinv:∀ᶠ w in 𝓝 (δ.extend t),g (Q w)=w:=(hs.hasStrictFDerivAt_equiv hn).eventually_left_inverse
  refine ⟨K*K',S'∩γ.extend⁻¹' S∩δ.extend⁻¹' {w|g (Q w)=w},
    inter_mem (inter_mem hS' (hγ.continuous.continuousAt.preimage_mem_nhds (by rw [←he'];exact hS)))
      (δ.continuous_extend.continuousAt.preimage_mem_nhds hinv),?_⟩
  have hC:LipschitzOnWith (K*K') (g∘γ.extend) (S'∩γ.extend⁻¹' S∩δ.extend⁻¹' {w|g (Q w)=w}):=
    hL.comp (hL'.mono fun r hr=>hr.1.1) (fun r hr=>hr.1.2)
  have hEq:∀r∈S'∩γ.extend⁻¹' S∩δ.extend⁻¹' {w|g (Q w)=w},δ.extend r=(g∘γ.extend) r:=by
    intro r hr
    have hh:g (Q (δ.extend r))=δ.extend r:=hr.2
    rw [Function.comp_apply,←he',hh]
  intro a ha b hb
  rw [hEq a ha,hEq b hb]
  exact hC ha hb

theorem actual_lifted_homotopy {X:Set ℂ} (hX:IsOpen X) {Q:ℂ→ℂ} (hQ:Univ X Q)
    {x y u v:ℂ} {β γ:Path x y} (η:Path u v) (hη:∀t,η t∈ball (0:ℂ) 1)
    (hproj:∀t,Q (η t)=β t) (hH:HomIn X β γ):
    ∃ δ:Path u v,(∀t,δ t∈ball (0:ℂ) 1)∧(∀t,Q (δ t)=γ t):=by
  obtain ⟨F,hF⟩:=hH
  obtain ⟨K,hK,hKm,hKe,hK0,hKfix⟩:=(hQ.toCov hX).homotopy F.continuous hF η.continuous hη
    (fun t=>by rw [F.apply_zero,hproj];rfl)
  have hKu:K (1,0)=u:=by
    rw [hKfix 0 (fun s=>by rw [F.source,F.source]) 1,η.source]
  have hKv:K (1,1)=v:=by
    rw [hKfix 1 (fun s=>by rw [F.target,F.target]) 1,η.target]
  let δ:Path u v:=⟨⟨fun t=>K (1,t),hK.comp (by fun_prop)⟩,hKu,hKv⟩
  refine ⟨δ,fun t=>hKm _,fun t=>?_⟩
  change Q (K (1,t))=γ t
  rw [hKe,F.apply_one];rfl

/-- An arbitrary genuine fixed-end cover lift has hyperbolic variation
at most twice the physical hyperbolic line integral. -/
theorem actual_lifted_path_length [DynamicsDegree] {X:Set ℂ} (hX:IsOpen X) {Q:ℂ→ℂ} (hQ:Univ X Q)
    {x y u v:ℂ} (δ:Path u v) (γ:Path x y)
    (hm:∀t,δ t∈ball (0:ℂ) 1) (he:∀t,Q (δ t)=γ t)
    (hγ:LocallyLipschitz γ.extend) {ℓ:ℝ} (hL:len (lam X) γ.extend 0 1≤ENNReal.ofReal ℓ):
    ∃ ω:Path (toHp u) (toHp v),
      (∀t,Q (ycay UpperHalfPlane.I (ω t))=γ t)∧eVariationOn ω univ≤ENNReal.ofReal (2*ℓ):=by
  have hδ:=lifted_path_lip hQ hm he hγ
  have hωc:Continuous (fun t:I=>toHp (δ t)):=by
    have h:=((diskHomeomorph UpperHalfPlane.I).symm.continuous.comp (δ.continuous.subtype_mk hm))
    have hEq:∀ t:I,(diskHomeomorph UpperHalfPlane.I).symm ⟨δ t,hm t⟩=toHp (δ t):=by
      intro t;apply UpperHalfPlane.ext
      change cay UpperHalfPlane.I (δ t)=((toHp (δ t):ℍ):ℂ)
      rw [toHp,UpperHalfPlane.ofComplex_apply_of_im_pos (cay_im _ (mem_ball1.1 (hm t)))]
    exact h.congr (fun t=>hEq t)
  let ω:Path (toHp u) (toHp v):=⟨⟨fun t=>toHp (δ t),hωc⟩,by change toHp (δ 0)=_;rw [δ.source],by change toHp (δ 1)=_;rw [δ.target]⟩
  · refine ⟨ω,?_ ,?_⟩
    · intro t
      change Q (ycay UpperHalfPlane.I (toHp (δ t)))=γ t
      rw [toHp_ycay _ (mem_ball1.1 (hm t)),he]
    · have hv:=hyperbolic_variation_bound hδ (fun t=>mem_ball1.1 (extend_mem hm t))
      have hV:eVariationOn ω univ≤eVariationOn (fun t=>toHp (δ.extend t)) (Icc (0:ℝ) 1):=by
        have hC:=eVariationOn.comp_le_of_monotoneOn (fun t=>toHp (δ.extend t))
          (s:=Icc (0:ℝ) 1) (t:=univ) Subtype.val (fun a _ b _ h=>h) (fun t _=>t.2)
        change eVariationOn (fun t:I=>toHp (δ t)) univ≤_
        simpa [Function.comp_def] using hC
      refine (hV.trans hv).trans ?_
      have e:∀ᵐ t:ℝ,ENNReal.ofReal ((4/(1-‖δ.extend t‖^2))*‖deriv δ.extend t‖)=
        ENNReal.ofReal 2*(ENNReal.ofReal (lam X (γ.extend t))*‖deriv γ.extend t‖ₑ):=by
        filter_upwards [ae_diff hδ] with t ht
        have hEq:Q∘δ.extend=γ.extend:=funext (fun t=>he _)
        have hD:HasDerivAt γ.extend (deriv δ.extend t • deriv Q (δ.extend t)) t:=by
          have hh:=(hQ.diff.differentiableAt (isOpen_ball.mem_nhds (extend_mem hm t))).hasDerivAt.scomp t ht.hasDerivAt
          rwa [hEq] at hh
        have h1:=hQ.lam_mul hX (extend_mem hm t)
        have h2:Q (δ.extend t)=γ.extend t:=he _
        rw [h2] at h1
        rw [hD.deriv,←ofReal_norm,norm_smul,←ENNReal.ofReal_mul (lam_nonneg _ _),←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))]
        congr 1
        rw [←mul_assoc,show (4:ℝ)/(1-‖δ.extend t‖^2)=2*(2/(1-‖δ.extend t‖^2)) by ring,←h1]
        ring
      refine le_trans (le_of_eq (lintegral_congr_ae (ae_restrict_of_ae e))) ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))]
      exact mul_le_mul_right hL _

/-- Stage F with any actual reference lift and any prescribed normalized
cover. The physical reference and its genuine relative homotopy class
are retained through both geometric retractions and the cover lift. -/
theorem actual_stage_F {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c) {Q A:ℂ→ℂ} (hQ:Univ (centerMarks d c)ᶜ Q)
    {α:ℝ} {L:ℝ→ℂ} {s:ℝ} {x y:ℂ} {β:Path x y}
    (η:Path (A ((Real.log 2:ℂ)+angleLog α)) (L s))
    (hη:∀t,η t∈ball (0:ℂ) 1) (hproj:∀t,Q (η t)=β t)
    (hβ:∀t,PhysicalAdmissible d p c G (β t)) {ℓ:ℝ}
    (hShort:Short (centerMarks d c)ᶜ (ed (centerMarks d c)) β ℓ):
    PairLen d p c G Q A α L s ((4*(4000*(512/(1/2:ℝ)^4)))*ℓ):=by
  letI:DynamicsDegree:=⟨d,hd⟩
  obtain ⟨γ,hγ,hH,hAdm,hLen⟩:=actual_stage_F_retract hd hc G hβ hShort
  have hX: IsOpen (centerMarks d c)ᶜ:=(centerMarks_finite hc).isClosed.isOpen_compl
  obtain ⟨δ,hδ,hEq⟩:=actual_lifted_homotopy hX hQ η hη hproj hH
  obtain ⟨ω,hω,hωL⟩:=actual_lifted_path_length hX hQ δ γ hδ hEq hγ hLen
  apply PairLen.of_path
  refine ⟨ω,?_ ,fun t=>by rw [hω];exact hAdm t⟩
  convert hωL using 1 <;> ring
end GeneralMultibrot.SatelliteActualPairLift

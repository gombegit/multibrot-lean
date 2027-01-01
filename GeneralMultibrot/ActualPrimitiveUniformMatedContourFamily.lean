/- A fixed PHYSICAL contour of the base return works for every sufficiently
near actual mated model. Support avoidance follows from exact Green
multiplication, not moving contour geometry or equality of coefficients.
All returns are analytic on ONE prescribed parameter ball × ONE fixed
physical observation domain, and uniformly bounded there.
SOURCE ONLY. -/
module
public import GeneralMultibrot.CompactFilter
public import GeneralMultibrot.ActualPrimitiveUniformMatedPrincipalFamily
public import GeneralMultibrot.ActualPrimitiveUniformContourRecovery
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open TauCeti TauCeti.Contour NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.RigidityGlobalTransfer GeneralMultibrot.RigidityMRMT
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveUniformMatedPrincipalFamily
open GeneralMultibrot.ActualPrimitiveUniformMatedCap
open GeneralMultibrot.ActualPrimitiveUniformContourRecovery
open GeneralMultibrot.ExteriorCovering GeneralMultibrot.UnboundedEquipotentialRiemann
open GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
open GeneralMultibrot.ActualPrimitiveFixedReferencePrincipal
open scoped ComplexConjugate
namespace GeneralMultibrot.ActualPrimitiveUniformMatedContourFamily
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem actual_uniform_mated_contour_family
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
    {d:ℕ}(hd:2≤d){a:ℕ→ℂ}{a₀:ℂ}(ha:∀j,a j∈multibrotSet d)
    (haLim:Tendsto a atTop (𝓝 a₀))
    {H:ℕ→ℂ≃ₜℂ}{H₀:ℂ≃ₜℂ}{γH:ℕ→BeltramiCoeff}
    (hHq:∀j,IsQCAnalytic (H j) (γH j))
    (hH:∀z,Joint (fun j=>⇑(H j)) H₀ z)
    (hHi:∀z,Joint (fun j=>⇑((H j).symm)) H₀.symm z)
    {h b c:ℝ}(hh:0<h)(hhb:h<b)(hbc:b≤c)(hcd:c<(d:ℝ)*h)
    (hQ:∀j,DifferentiableOn ℂ (conjugateIter d (a j) (H j))
      {z:ℂ|matedGreen d (a j) (H j) z<h})
    {K U:Set ℂ}(hK:IsCompact K)(hU:IsOpen U)(hKU:K⊆U)
    {I:ℕ→ℂ→ℂ}(hI:∀j,DifferentiableOn ℂ (I j) U)(hIinj:∀j,InjOn (I j) U)
    (hIB:∀j,(I j '' K)⊆{z:ℂ|matedGreen d (a j) (H j) z∈Icc b c})
    {R:ℝ}(hSupport:∀j z,matedGreen d (a j) (H j) z≤c→‖z‖≤R)
    {A:Set E}(hA:IsOpen A){q₀:E}(hq₀:q₀∈A)
    {W:Set ℂ}(hW:IsOpen W)(hWK:IsCompact (closure W))(hWne:W.Nonempty)
    (hCap:∀z∈closure W,matedGreen d a₀ H₀ z<h)
    (γ:ℝ→ℂ)(hγ:ContDiff ℝ 1 γ)(hEnd:γ 0=γ (2*Real.pi))
    (hBand:∀s∈Icc 0 (2*Real.pi),matedGreen d a₀ H₀ (γ s)∈Ioo (c/(d:ℝ)) h)
    (hOff:∀s∈Icc 0 (2*Real.pi),∀z∈closure W,γ s≠z)
    (hWind:∀z∈W,windingNumber γ 0 (2*Real.pi) z=1):
    letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
    ∀{μ:E→C(K,ℂ)},DifferentiableOn ℂ μ A→μ q₀=0→
      ∃r>0,∃B:ℝ,0<B∧ball q₀ r⊆A∧∀ᶠ j in atTop,
        ∃β:E→BeltramiCoeff,∃D:E→ℂ≃ₜℂ,
        (∀q∈ball q₀ r,IsPrincipalSolution (β q) (D q))∧
        (∀q∈ball q₀ r,(β q).normInf≤‖μ q‖∧∀z,R<‖z‖→(β q).μ z=0)∧
        (∀q∈ball q₀ r,∀z∉{z:ℂ|matedGreen d (a j) (H j) z∈Icc 0 (c/(d:ℝ))∪Icc b c},(β q).μ z=0)∧
        (∀q∈ball q₀ r,DifferentiableOn ℂ ((D q)∘conjugateIter d (a j) (H j)∘(D q).symm)
          ((D q) '' {z:ℂ|matedGreen d (a j) (H j) z<h}))∧
        D q₀=Homeomorph.refl ℂ∧
        AnalyticOnNhd ℂ (fun q:E × ℂ=>D q.1
          (conjugateIter d (a j) (H j) ((D q.1).symm q.2))) (ball q₀ r×ˢW)∧
        (∀q∈ball q₀ r,∀z∈closure W,
          matedGreen d (a j) (H j) ((D q).symm z)<h∧
          ‖D q (conjugateIter d (a j) (H j) ((D q).symm z))‖≤B)∧
        (let K':Set ℂ:=I j '' K
         letI:CompactSpace K':=isCompact_iff_compactSpace.1
           (hK.image_of_continuousOn ((hI j).continuousOn.mono hKU))
         ∃ν:E→C(K',ℂ),DifferentiableOn ℂ ν (ball q₀ r)∧(∀q,‖ν q‖≤‖μ q‖)∧
         (∀q,∀z:K,ν q ⟨I j z,mem_image_of_mem (I j) z.2⟩=
           (deriv (I j) z/conj (deriv (I j) z))*μ q z)∧
         ∀q∈ball q₀ r,Tower (conjugateIter d (a j) (H j))
           {z:ℂ|matedGreen d (a j) (H j) z<h}
           (refRotation (conjugateIter d (a j) (H j))) (seedExt (ν q)) (β q).μ):=by
  letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
  intro μ hμ hμ₀
  let T:=2*Real.pi
  have hT:0≤T:=by dsimp[T];positivity
  obtain ⟨z,hz⟩:=hWne
  have hTK:IsCompact (Icc 0 T×ˢclosure W):=isCompact_Icc.prod hWK
  let distFun(q:ℝ × ℂ):ℝ:=dist (γ q.1) q.2
  obtain ⟨v,hv,hMin⟩:=hTK.exists_isMinOn
    ⟨(0,z),⟨⟨le_rfl,hT⟩,subset_closure hz⟩⟩
    (((hγ.continuous.comp continuous_fst).dist continuous_snd).continuousOn : ContinuousOn distFun _)
  let ε:=distFun v/2
  have hε:0<ε:=div_pos (dist_pos.2 (hOff v.1 hv.1 v.2 hv.2)) (by norm_num)
  obtain ⟨δ,hδ,B,hB,hUniform⟩:=actual_uniform_mated_compact_cap hd haLim hH hHi hWK hCap
  obtain ⟨r,hr,hrA,hFamilies⟩:=actual_uniform_mated_principal_family hd hHq hh hhb hbc hcd
    hQ hK hU hKU hI hIinj hIB hSupport hA hq₀ (lt_min hε hδ) hμ hμ₀
  have hTrace:∀ᶠ j in atTop,∀s∈Icc 0 T,matedGreen d (a j) (H j) (γ s)∈Ioo (c/(d:ℝ)) h:=by
    apply GeneralMultibrot.eventually_forall_on_compact isCompact_Icc
    intro s hs
    have hfst : Tendsto (@Prod.fst ℕ ℝ) (atTop×ˢ𝓝 s) atTop := tendsto_fst
    have hsnd : Tendsto (@Prod.snd ℕ ℝ) (atTop×ˢ𝓝 s) (𝓝 s) := tendsto_snd
    have hcγ := (hγ.continuous.tendsto s).comp hsnd
    have hInv := (hHi (γ s)).at hfst hcγ
    have hPair := (haLim.comp hfst).prodMk_nhds hInv
    have hStep := ((continuous_greenPotential d hd).tendsto (a₀,H₀.symm (γ s))).comp hPair
    have hJoint:Tendsto (fun u:ℕ×ℝ=>matedGreen d (a u.1) (H u.1) (γ u.2))
        (atTop×ˢ𝓝 s) (𝓝 (matedGreen d a₀ H₀ (γ s))):= hStep
    exact hJoint.eventually_mem (isOpen_Ioo.mem_nhds (hBand s hs))
  refine ⟨r,hr,B,hB,hrA,?_⟩
  filter_upwards[hTrace,hUniform] with j hjTrace hjUniform
  obtain ⟨β,D,hPr,hBound,hSupp,hNear,hD₀,hHol,hExterior,hData⟩:=hFamilies j
  let τ:=matedGreen d (a j) (H j)
  let V:={z:ℂ|τ z<h}
  let L:={z:ℂ|τ z∈Icc 0 (c/(d:ℝ))∪Icc b c}ᶜ
  let Q:=conjugateIter d (a j) (H j)
  have hV:IsOpen V:=isOpen_lt (matedGreen_continuous hd (a j) (H j)) continuous_const
  obtain ⟨_,hVsc,_⟩:=actual_green_sublevel_properties hd (ha j) hh
  have hVs:IsSimplyConnected V:=(H j).symm.isSimplyConnected_preimage.mpr hVsc
  have hγL:∀s∈Icc 0 T,γ s∈V∩L∧Q (γ s)∈L:=by
    intro s hs
    have he:=hjTrace s hs
    have hdc:c<(d:ℝ)*τ (γ s):=by rw[mul_comm];exact (div_lt_iff₀ (by positivity:0<(d:ℝ))).1 he.1
    have hc0:0<c:=hh.trans (hhb.trans_le hbc)
    have hcle:c/(d:ℝ)≤c:=by
      apply (div_le_iff₀ (by positivity:0<(d:ℝ))).2
      exact le_mul_of_one_le_right hc0.le (by exact_mod_cast (show 1≤d by omega))
    refine ⟨⟨he.2,?_⟩,?_⟩
    · rintro (hl|hu)
      · exact (not_le_of_gt he.1) hl.2
      · exact (not_le_of_gt (he.2.trans hhb)) hu.1
    · change ¬τ (Q (γ s))∈Icc 0 (c/(d:ℝ))∪Icc b c
      rw[show τ (Q (γ s))=(d:ℝ)*τ (γ s) from matedGreen_step hd (a j) (H j) (γ s)]
      rintro (hl|hu)
      · exact (not_le_of_gt hdc) (hl.2.trans hcle)
      · exact (not_le_of_gt hdc) hu.2
  have hLeash:∀p∈ball q₀ r,∀t∈uIcc 0 T,∀z∈W,dist (D p (γ t)) (γ t)<dist (γ t) z:=by
    intro p hp t ht z hz
    have ht':t∈Icc 0 T:=by rwa[uIcc_of_le hT] at ht
    have hMin' :=hMin (show (t,z)∈Icc 0 T×ˢclosure W from ⟨ht',subset_closure hz⟩)
    change distFun v≤dist (γ t) z at hMin'
    have hN:dist (D p (γ t)) (γ t)<ε:=(hNear p hp _).trans_le (min_le_left _ _)
    exact hN.trans_le ((half_le_self (show 0≤distFun v from dist_nonneg)).trans hMin')
  have hJoint:=actual_reference_contour_recovery_on_prescribed_ball hV hVs (hQ j)
    hγ hEnd hγL hW hWK ⟨z,hz⟩ hOff hWind isOpen_ball
    (fun p=>⇑(D p)) D hExterior (fun _ _=>rfl) hLeash hHol
  exact ⟨β,D,hPr,hBound,hSupp,hHol,hD₀,hJoint,
    fun p hp=>hjUniform (D p) (fun z=>(hNear p hp z).trans_le (min_le_right _ _)),hData⟩
end GeneralMultibrot.ActualPrimitiveUniformMatedContourFamily

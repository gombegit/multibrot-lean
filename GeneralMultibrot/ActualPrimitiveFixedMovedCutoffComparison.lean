/- At an actual fixed point of the transferred moving projector,
its literal high map is now known to equal its genuine hybrid
chart. Hence arbitrary close inputs of the SAME moving model can
be compared within this fixed-label local class, even though the
original high cutoff was expressed using another model. -/
module
public import GeneralMultibrot.ActualPrimitiveMovingExteriorCutoffComparison
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualPrimitiveBoettcherExteriorGlobalQC
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveExteriorMating
open GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.RigidityLocalQC (qc_comp)
namespace GeneralMultibrot.ActualPrimitiveFixedMovedCutoffComparison
set_option autoImplicit false
set_option maxHeartbeats 3500000

theorem actual_fixed_moved_cutoff_comparison
    {d:ℕ}(hd:2≤d){y a:ℂ}(hy:y∈multibrotSet d)(ha:a∈multibrotSet d)
    {H Hstar Φstar:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    {Φ H₁:ℕ→ℂ≃ₜℂ}{βΦ:ℕ→BeltramiCoeff}
    (hΦ:∀j,IsQCAnalytic (Φ j) (βΦ j))(hΦ0:∀j,Φ j 0=0)
    (hΦJ:∀z,Joint (fun j=>⇑(Φ j)) Φstar z)
    (hH₁I:∀z,Joint (fun j=>⇑((H₁ j).symm)) Hstar.symm z)
    {s r A b:ℝ}(hr:1<r)(hrA:r<A)(hsA:Real.exp s<A)
    (hHigh:∀z,s<greenPotential d a z→Hstar z=Φstar (H (cross d hd a y z))):
    ∃G:ℕ→ℂ≃ₜℂ,∃βG:ℕ→BeltramiCoeff,
      (∀j,IsQCAnalytic (G j) (βG j))∧(∀j,G j 0=0)∧
      (∀j,∀z∉filledJuliaSet d a,A≤‖globalPhi d hd a z‖→
        G j z=Φ j (H (cross d hd a y z)))∧
      ∀w:ℂ,A≤‖w‖→‖w‖≤b→
        Tendsto (fun q:ℕ × ℂ=>(H₁ q.1).symm
          (G q.1 (globalChi d hd a q.2)))
          (atTop×ˢ𝓝 w) (𝓝 (globalChi d hd a w)):=by
  obtain ⟨C,βC,hC,hC0,hCext⟩:=actual_cross_QC_outer_extension hd ha hy hr
  let G(j:ℕ):ℂ≃ₜℂ:=(C.trans H).trans (Φ j)
  have hGQ(j:ℕ):∃β:BeltramiCoeff,IsQCAnalytic (G j) β:=by
    obtain ⟨δ,hHC⟩:=qc_comp hH hC
    exact qc_comp (f:=Φ j) (g:=H ∘ C) (hΦ j) hHC
  choose βG hG using hGQ
  have hG0(j:ℕ):G j 0=0:=by
    change Φ j (H (C 0))=0
    rw[hC0,hH0,hΦ0]
  have hGExt(j:ℕ)(z:ℂ)(hz:z∉filledJuliaSet d a)
      (hFar:A≤‖globalPhi d hd a z‖):
      G j z=Φ j (H (cross d hd a y z)):=by
    change Φ j (H (C z))=_
    rw[hCext z hz (hrA.le.trans hFar)]
  refine ⟨G,βG,hG,hG0,hGExt,?_⟩
  let χa:=globalChi d hd a
  let χy:=globalChi d hd y
  have hRound(c':ℂ)(hc':c'∈multibrotSet d)(w:ℂ)(hw:1<‖w‖):(c',w)∈dynamicalRound d:=by
    change Real.exp (greenPotential d c' 0)<‖w‖
    rwa[greenPotential_zero_of_mem hd hc',Real.exp_zero]
  have hχOut(w:ℂ)(hw:1<‖w‖):χa w∉filledJuliaSet d a:=by
    have hh:χa w∈{z:ℂ|greenPotential d a 0<greenPotential d a z}:=
      (globalChart d hd).chi_maps (a,w) (hRound a ha w hw)
    rwa[actual_domain_eq_basin d hd ha] at hh
  have hχφ(w:ℂ)(hw:1<‖w‖):globalPhi d hd a (χa w)=w:=
    (globalChart d hd).phi_chi (a,w) (hRound a ha w hw)
  intro w hw _
  have hw1:1<‖w‖:=hr.trans (hrA.trans_le hw)
  have hDom:(a,χa w)∈dynamicalDomain d:=(globalChart d hd).chi_maps (a,w) (hRound a ha w hw1)
  have hNorm:Real.exp (greenPotential d a (χa w))=‖w‖:=by
    have he:‖globalPhi d hd a (χa w)‖=Real.exp (greenPotential d a (χa w)):=
      (globalChart d hd).phi_norm (a,χa w) hDom
    rw[hχφ w hw1] at he
    exact he.symm
  have hGreen:s<greenPotential d a (χa w):=Real.exp_lt_exp.mp (hsA.trans_le (hw.trans_eq hNorm.symm))
  have hCross:cross d hd a y (χa w)=χy w:=by unfold cross;rw[hχφ w hw1]
  have hAnchor:Hstar (χa w)=Φstar (H (χy w)):=by rw[hHigh _ hGreen,hCross]
  have hOpen:IsOpen (dynamicalRound d):=by
    unfold dynamicalRound
    have hp : Continuous (fun q:ℂ × ℂ => (q.1, (0:ℂ))) := continuous_fst.prodMk continuous_const
    have h := (continuous_greenPotential d hd).comp hp
    exact isOpen_lt h.rexp continuous_snd.norm
  have hχCont:ContinuousAt χy w:=by
    have hh := (globalChart d hd).chi_cont.continuousAt (hOpen.mem_nhds (hRound y hy w hw1))
    have hp : Continuous (fun v:ℂ=>(y,v)) := continuous_const.prodMk continuous_id
    exact hh.comp_of_eq hp.continuousAt rfl
  have hfst : Tendsto (@Prod.fst ℕ ℂ) (atTop ×ˢ 𝓝 w) atTop := tendsto_fst
  have hsnd : Tendsto (@Prod.snd ℕ ℂ) (atTop ×ˢ 𝓝 w) (𝓝 w) := tendsto_snd
  have hHχ:Tendsto (fun q:ℕ × ℂ=>H (χy q.2)) (atTop×ˢ𝓝 w) (𝓝 (H (χy w))):=
    (H.continuous.tendsto (χy w)).comp (hχCont.tendsto.comp hsnd)
  have hΦχ:= (hΦJ (H (χy w))).at hfst hHχ
  have hFinal:= (hH₁I (Hstar (χa w))).at hfst (hAnchor.symm ▸ hΦχ)
  rw[Hstar.symm_apply_apply] at hFinal
  apply hFinal.congr'
  have hRad:∀ᶠ q:ℕ × ℂ in atTop×ˢ𝓝 w,r<‖q.2‖:=
    hsnd.eventually_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds (hrA.trans_le hw))
  filter_upwards[hRad] with q hR
  have hV:1<‖q.2‖:=hr.trans hR
  let z:=χa q.2
  have he:C z=χy q.2:=by
    rw[hCext _ (hχOut _ hV) (by rw[hχφ _ hV];exact hR.le)]
    unfold cross
    rw[hχφ _ hV]
  change (H₁ q.1).symm (Φ q.1 (H (χy q.2)))=
    (H₁ q.1).symm (Φ q.1 (H (C z)))
  rw[he]
end GeneralMultibrot.ActualPrimitiveFixedMovedCutoffComparison

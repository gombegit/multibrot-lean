/- Cutoff transport from the fixed reference model to genuinely
moving labels. The model exterior cross map gets an arbitrary QC
extension only BELOW the chosen positive height; formulas and all
limits use the exterior where its value is canonical. The raw
corrected hybrid input need only its inverse exterior limits. -/
module
public import GeneralMultibrot.ActualPrimitiveVaryingLabelRoundExterior
public import GeneralMultibrot.ActualPrimitiveExternalAnnulusConjugacy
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
namespace GeneralMultibrot.ActualPrimitiveMovingExteriorCutoffComparison
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem actual_moving_exterior_cutoff_comparison
    {d:ℕ}(hd:2≤d){y₀:ℂ}(hy₀:y₀∈multibrotSet d)
    {y:ℕ→ℂ}(hy:∀j,y j∈multibrotSet d)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    {Φ H₁:ℕ→ℂ≃ₜℂ}{βΦ:ℕ→BeltramiCoeff}
    (hΦ:∀j,IsQCAnalytic (Φ j) (βΦ j))(hΦ0:∀j,Φ j 0=0)
    (hΦJ:∀z,Joint (fun j=>⇑(Φ j)) id z)
    (hExteriorInv:∀z∉filledJuliaSet d y₀,
      Joint (fun j=>⇑(H₁ j).symm) H.symm (H z))
    {r₀ a b:ℝ}(hr₀:1<r₀)(ha:r₀<a):
    ∃G:ℕ→ℂ≃ₜℂ,∃βG:ℕ→BeltramiCoeff,
      (∀j,IsQCAnalytic (G j) (βG j))∧(∀j,G j 0=0)∧
      (∀j,∀z∉filledJuliaSet d (y j),a≤‖globalPhi d hd (y j) z‖→
        G j z=Φ j (H (cross d hd (y j) y₀ z)))∧
      ∀w:ℂ,a≤‖w‖→‖w‖≤b→
      Tendsto (fun q:ℕ × ℂ=>(H₁ q.1).symm
        (G q.1 (globalChi d hd (y q.1) q.2)))
        (atTop×ˢ𝓝 w) (𝓝 (globalChi d hd y₀ w)):=by
  choose C βC hC hC0 hCext using fun j=>actual_cross_QC_outer_extension hd (hy j) hy₀ hr₀
  let G(j:ℕ):ℂ≃ₜℂ:=((C j).trans H).trans (Φ j)
  have hGQ(j:ℕ):∃β:BeltramiCoeff,IsQCAnalytic (G j) β:=by
    obtain ⟨δ,hHC⟩:=qc_comp hH (hC j)
    exact qc_comp (f:=Φ j) (g:=H ∘ C j) (hΦ j) hHC
  choose βG hG using hGQ
  have hG0(j:ℕ):G j 0=0:=by
    change Φ j (H (C j 0))=0
    rw[hC0,hH0,hΦ0]
  have hExt(j:ℕ)(z:ℂ)(hz:z∉filledJuliaSet d (y j))
      (hFar:a≤‖globalPhi d hd (y j) z‖):
      G j z=Φ j (H (cross d hd (y j) y₀ z)):=by
    change Φ j (H (C j z))=_
    rw[hCext j z hz (ha.le.trans hFar)]
  refine ⟨G,βG,hG,hG0,hExt,?_⟩
  have hRound(j:ℕ)(v:ℂ)(hv:1<‖v‖):(y j,v)∈dynamicalRound d:=by
    change Real.exp (greenPotential d (y j) 0)<‖v‖
    rwa[greenPotential_zero_of_mem hd (hy j),Real.exp_zero]
  have hRound₀(v:ℂ)(hv:1<‖v‖):(y₀,v)∈dynamicalRound d:=by
    change Real.exp (greenPotential d y₀ 0)<‖v‖
    rwa[greenPotential_zero_of_mem hd hy₀,Real.exp_zero]
  let χ₀:=globalChi d hd y₀
  have hChiOut(j:ℕ)(v:ℂ)(hv:1<‖v‖):globalChi d hd (y j) v∉filledJuliaSet d (y j):=by
    have hh:globalChi d hd (y j) v∈{z:ℂ|greenPotential d (y j) 0<greenPotential d (y j) z}:=
      (globalChart d hd).chi_maps (y j,v) (hRound j v hv)
    rwa[actual_domain_eq_basin d hd (hy j)] at hh
  intro w hw _
  have hwR:1<‖w‖:=hr₀.trans (ha.trans_le hw)
  have hOut:χ₀ w∉filledJuliaSet d y₀:=by
    have hh:χ₀ w∈{z:ℂ|greenPotential d y₀ 0<greenPotential d y₀ z}:=
      (globalChart d hd).chi_maps (y₀,w) (hRound₀ w hwR)
    rwa[actual_domain_eq_basin d hd hy₀] at hh
  have hOpen:IsOpen (dynamicalRound d):=by
    unfold dynamicalRound
    have hp : Continuous (fun q:ℂ × ℂ => (q.1, (0:ℂ))) := continuous_fst.prodMk continuous_const
    have h := (continuous_greenPotential d hd).comp hp
    exact isOpen_lt h.rexp continuous_snd.norm
  have hChiCont:ContinuousAt χ₀ w:=by
    have hh:=((globalChart d hd).chi_cont.continuousAt (hOpen.mem_nhds (hRound₀ w hwR)))
    have hp : Continuous (fun v:ℂ=>(y₀,v)) := continuous_const.prodMk continuous_id
    exact hh.comp_of_eq hp.continuousAt rfl
  have hfst : Tendsto (@Prod.fst ℕ ℂ) (atTop ×ˢ 𝓝 w) atTop := tendsto_fst
  have hsnd : Tendsto (@Prod.snd ℕ ℂ) (atTop ×ˢ 𝓝 w) (𝓝 w) := tendsto_snd
  have hHχ:Tendsto (fun q:ℕ × ℂ=>H (χ₀ q.2)) (atTop×ˢ𝓝 w) (𝓝 (H (χ₀ w))):=
    (H.continuous.tendsto (χ₀ w)).comp (hChiCont.tendsto.comp hsnd)
  have hΦχ: Tendsto (fun q:ℕ × ℂ=>Φ q.1 (H (χ₀ q.2))) (atTop×ˢ𝓝 w) (𝓝 (H (χ₀ w))):=
    (hΦJ (H (χ₀ w))).at hfst hHχ
  have hFinal:= (hExteriorInv _ hOut).at hfst hΦχ
  rw[H.symm_apply_apply] at hFinal
  apply hFinal.congr'
  have hRad:∀ᶠ q:ℕ × ℂ in atTop×ˢ𝓝 w,r₀<‖q.2‖:=
    hsnd.eventually_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds (ha.trans_le hw))
  filter_upwards[hRad] with q hR
  have hV:1<‖q.2‖:=hr₀.trans hR
  let z:=globalChi d hd (y q.1) q.2
  have hzOut:z∉filledJuliaSet d (y q.1):=hChiOut _ _ hV
  have hzPhi:globalPhi d hd (y q.1) z=q.2:=(globalChart d hd).phi_chi (y q.1,q.2) (hRound q.1 q.2 hV)
  have he:C q.1 z=χ₀ q.2:=by
    rw[hCext q.1 z hzOut (by rw [hzPhi];exact hR.le)]
    change χ₀ (globalPhi d hd (y q.1) z)=_
    rw[hzPhi]
  change (H₁ q.1).symm (Φ q.1 (H (χ₀ q.2)))=
    (H₁ q.1).symm (Φ q.1 (H (C q.1 z)))
  rw[he]

end GeneralMultibrot.ActualPrimitiveMovingExteriorCutoffComparison

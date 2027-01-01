/- An actual model centralizer C has a QC round extension matching
its TRUE Böttcher exterior map outside any prescribed positive
radius a>1. The inner extension radius is chosen by the actual
core image and a compact narrow-Green-cap lemma, not by assuming
Böttcher continuity on the Julia boundary. -/
module
public import GeneralMultibrot.ActualPrimitiveCrossChartNarrowCap
public import GeneralMultibrot.ActualPrimitiveBoettcherExteriorGlobalQC
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualPrimitiveBoettcherExteriorGlobalQC
open GeneralMultibrot.ActualPrimitiveCrossChartNarrowCap
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.RigidityLocalQC (qc_comp)
namespace GeneralMultibrot.ActualPrimitiveCentralizerRoundExtension
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem actual_centralizer_round_extension
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {C:ℂ≃ₜℂ}{β:BeltramiCoeff}(hC:IsQCAnalytic C β)
    (hC0:C 0=0)(hCore:C '' filledJuliaSet d y=filledJuliaSet d y)
    {a:ℝ}(ha:1<a):
    ∃Q:ℂ≃ₜℂ,∃γ:BeltramiCoeff,IsQCAnalytic Q γ∧Q 0=0∧
      ∀w,a≤‖w‖→Q w=globalPhi d hd y (C (globalChi d hd y w)):=by
  let K:=filledJuliaSet d y
  let φ:=globalPhi d hd y
  let χ:=globalChi d hd y
  let O:=C '' {z:ℂ|greenPotential d y z<Real.log a}
  have hla:0<Real.log a:=Real.log_pos ha
  have hGc:Continuous (greenPotential d y):=by
    have hp : Continuous (fun z:ℂ=>(y,z)) := continuous_const.prodMk continuous_id
    have h := (continuous_greenPotential d hd).comp hp
    exact h
  have hOo:IsOpen O:=C.isOpenMap {z:ℂ|greenPotential d y z<Real.log a} (isOpen_lt hGc continuous_const)
  have hKO:(Homeomorph.refl ℂ) '' K⊆O:=by
    rintro z ⟨x,hx,rfl⟩
    change x∈O
    have hxC:x∈C ''K:=hCore.symm ▸ hx
    obtain ⟨w,hw,rfl⟩:=hxC
    refine ⟨w,?_,rfl⟩
    change greenPotential d y w < Real.log a
    rw[greenPotential_zero_of_mem_filled hd hw]
    exact hla
  obtain ⟨η,hη,hCap⟩:=actual_mated_closed_cap_arbitrarily_narrow hd hy (Homeomorph.refl ℂ) hOo hKO
  let s:ℝ:=min η (Real.log a)/2
  have hs:0<s:=by dsimp[s];positivity
  have hsη:s<η:=by dsimp[s];linarith[min_le_left η (Real.log a)]
  have hsa:s<Real.log a:=by dsimp[s];linarith[min_le_right η (Real.log a)]
  let r:=Real.exp (s/2)
  have hr:1<r:=Real.one_lt_exp_iff.mpr (half_pos hs)
  have hra:r<a:=by
    rw[show a=Real.exp (Real.log a) from (Real.exp_log (zero_lt_one.trans ha)).symm]
    exact Real.exp_lt_exp.mpr (by linarith)
  obtain ⟨E,βE,βI,hE,hI,hE0,hEx,hEi⟩:=actual_boettcher_QC_extension_pair hd hy hr
  let Q:ℂ≃ₜℂ:=(E.trans C).trans E.symm
  obtain ⟨δ,hCE⟩:=qc_comp hC hE
  obtain ⟨γ,hQ⟩:=qc_comp hI hCE
  have hQ0:Q 0=0:=by
    change E.symm (C (E 0))=0
    have hEI:E.symm 0=0:=by
      apply E.injective
      rw[E.apply_symm_apply,hE0]
    rw[hE0,hC0,hEI]
  refine ⟨Q,γ,hQ,hQ0,?_⟩
  intro w hw
  have hW:1<‖w‖:=ha.trans_le hw
  have hRound:(y,w)∈dynamicalRound d:=by
    change Real.exp (greenPotential d y 0)<‖w‖
    rwa[greenPotential_zero_of_mem hd hy,Real.exp_zero]
  have hzOut:χ w∉K:=by
    have hh:χ w∈{z:ℂ|greenPotential d y 0<greenPotential d y z}:=
      (globalChart d hd).chi_maps (y,w) hRound
    rwa[actual_domain_eq_basin d hd hy] at hh
  have hφχ:φ (χ w)=w:=(globalChart d hd).phi_chi (y,w) hRound
  have hCOut:C (χ w)∉K:=by
    have he:C '' Kᶜ=Kᶜ:=by rw[C.image_compl,hCore]
    change C (χ w)∈Kᶜ
    exact he ▸ mem_image_of_mem C hzOut
  have hNorm(z:ℂ)(hz:z∉K):‖φ z‖=Real.exp (greenPotential d y z):=
    (globalChart d hd).phi_norm (y,z) (by
      change greenPotential d y 0<greenPotential d y z
      rw[greenPotential_zero_of_mem hd hy]
      exact greenPotential_pos_of_not_mem_filled hd hz)
  have hFar:r<‖φ (C (χ w))‖:=by
    by_contra hn
    rw[hNorm _ hCOut] at hn
    have he:greenPotential d y (C (χ w))≤s/2:=Real.exp_le_exp.mp (le_of_not_gt hn)
    have hMem:C (χ w)∈cap d y (Homeomorph.refl ℂ) s:=by
      change greenPotential d y (C (χ w))<s
      linarith
    obtain ⟨z,hz,heq⟩:=hCap s hs hsη (subset_closure hMem)
    have hzEq:z=χ w:=C.injective heq
    rw[hzEq] at hz
    have hBad:‖w‖<a:=by
      rw[←hφχ,hNorm _ hzOut,←Real.exp_log (zero_lt_one.trans ha)]
      exact Real.exp_lt_exp.mpr hz
    exact not_lt_of_ge hw hBad
  change E.symm (C (E w))=_
  rw[hEx _ (hra.le.trans hw),hEi _ hCOut hFar.le]
end GeneralMultibrot.ActualPrimitiveCentralizerRoundExtension

/- Simultaneous MRMT straightening of finitely many true local QC
germs. The coefficient is the actual Wirtinger ratio of the glued
function on its bounded chart neighborhood, zero elsewhere. Genuine
local agreement makes each chart quotient holomorphic, and the
canonical exterior region remains conformal. -/
module
public import GeneralMultibrot.ActualAKLSFiniteCompactGermGlue
public import GeneralMultibrot.ActualFilledCollarStraightening
public import GeneralMultibrot.ActualAKLSRadiusSeedBundle

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.RigidityWeyl
open GeneralMultibrot.ActualFilledCollarStraightening
namespace GeneralMultibrot.ActualAKLSFiniteLocalQCStraightener
set_option maxHeartbeats 5000000

theorem actual_finite_local_QC_straightener {ι:Type*}[Fintype ι]
    (V:ι→Set ℂ)(F:ι→ℂ→ℂ)(β:ι→NoWanderingDomains.BeltramiCoeff)
    (hV:∀i,IsOpen (V i))(hQC:∀i,NoWanderingDomains.IsQCAnalytic (F i) (β i))
    {H:ℂ→ℂ}(hHF:∀i,EqOn H (F i) (V i))
    {R k:ℝ}(hk0:0≤k)(hk:k<1)(hB:∀i,(β i).normInf≤k)
    (hBound:(⋃i,V i)⊆closedBall (0:ℂ) R)
    {W:Set ℂ}(hW:IsOpen W)(hWanalytic:DifferentiableOn ℂ H W):
    ∃E:ℂ≃ₜℂ,∃βE:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic E βE∧
      DifferentiableOn ℂ (H∘E.symm) (E '' ((⋃i,V i)∪W))∧
      DifferentiableOn ℂ E {z:ℂ|R<‖z‖}:=by
  let O:=⋃i,V i
  have hO:IsOpen O:=isOpen_iUnion hV
  let μ:ℂ→ℂ:=O.indicator (beltrami H)
  have hμm:Measurable μ:=(measurable_beltrami H).indicator hO.measurableSet
  have hAe(i:ι):∀ᵐ z∂volume,z∈V i→beltrami H z=(β i).μ z:=by
    let Ei:ℂ≃ₜℂ:=(hQC i).1.1.homeomorph (F i)
    have hEi:NoWanderingDomains.IsQCAnalytic Ei (β i):=hQC i
    filter_upwards [GeneralMultibrot.RigidityMRMT.qc_good_differential hEi] with z hz hzi
    have hEq:H=ᶠ[𝓝 z]F i:=Filter.eventually_of_mem ((hV i).mem_nhds hzi) (hHF i)
    have hDer:=hEq.fderiv_eq (𝕜:=ℝ)
    have hZ:dz H z=dz (F i) z:=by unfold dz;rw [hDer]
    have hZb:dzbar H z=dzbar (F i) z:=by unfold dzbar;rw [hDer]
    obtain ⟨_,_,hz0,_,hβ⟩:=hz
    change dz (F i) z≠0 at hz0
    change dzbar (F i) z=(β i).μ z*dz (F i) z at hβ
    rw [beltrami,hZ,hZb,hβ,mul_div_cancel_right₀ _ hz0]
  have hμbd:∀ᵐ z∂volume,‖μ z‖≤k:=by
    filter_upwards [ae_all_iff.2 hAe,ae_all_iff.2 (fun i=>GeneralMultibrot.RigidityMRMT.ae_norm_le_normInf (β i))] with z hz hNorm
    by_cases h:z∈O
    · obtain ⟨i,hi⟩:=mem_iUnion.1 h
      rw [show μ z=beltrami H z from indicator_of_mem h _,hz i hi]
      exact (hNorm i).trans (hB i)
    · rw [show μ z=0 from indicator_of_notMem h _,norm_zero];exact hk0
  let βE:NoWanderingDomains.BeltramiCoeff:=⟨μ,hμm,
    (eLpNormEssSup_le_of_ae_bound hμbd).trans_lt (ENNReal.ofReal_lt_one.mpr hk)⟩
  have hZero(z:ℂ)(hz:R<‖z‖):βE.μ z=0:=by
    apply indicator_of_notMem
    exact fun he=>hz.not_ge (mem_closedBall_zero_iff.1 (hBound he))
  obtain ⟨E₀,hE₀⟩:=NoWanderingDomains.exists_isPrincipalSolution βE hZero
  let E:=hE₀.isQCAnalytic.1.1.homeomorph E₀
  have hE:NoWanderingDomains.IsQCAnalytic E βE:=hE₀.isQCAnalytic
  have hSame(i:ι):∀ᵐ z∂volume,z∈V i→(β i).μ z=βE.μ z:=by
    filter_upwards [hAe i] with z hz hzi
    change (β i).μ z=μ z
    rw [show μ z=beltrami H z from indicator_of_mem (mem_iUnion.2 ⟨i,hzi⟩) _,hz hzi]
  have hZW:∀ᵐ z∂volume,z∈W→βE.μ z=0:=by
    filter_upwards with z hz
    by_cases he:z∈O
    · change μ z=0
      rw [show μ z=beltrami H z from indicator_of_mem he _]
      unfold beltrami
      rw [dzbar_eq_zero_of_differentiableAt_complex (hWanalytic.differentiableAt (hW.mem_nhds hz)),zero_div]
    · exact indicator_of_notMem he _
  have hEO:DifferentiableOn ℂ (H∘E.symm) (E '' O):=by
    intro z hz
    obtain ⟨p,hp,rfl⟩:=hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hp
    have hHol:=actual_local_QC_quotient_holomorphic (hQC i) hE (hV i) (hSame i)
    have hVo:IsOpen (E '' V i):=E.isOpenMap _ (hV i)
    have hImg:E p∈E '' V i:=mem_image_of_mem _ hi
    have hEq:(H∘E.symm)=ᶠ[𝓝 (E p)](F i∘E.symm):=by
      filter_upwards [hVo.mem_nhds hImg] with w hw
      obtain ⟨q,hq,rfl⟩:=hw
      simp only [Function.comp_apply,E.symm_apply_apply]
      exact hHF i hq
    exact ((hHol.differentiableAt (hVo.mem_nhds hImg)).congr_of_eventuallyEq hEq).differentiableWithinAt
  have hEW:DifferentiableOn ℂ (H∘E.symm) (E '' W):=
    hWanalytic.comp (actual_zero_coefficient_inverse_holomorphic hE hW hZW)
      (by rintro _ ⟨p,hp,rfl⟩;simpa using hp)
  have hAll:DifferentiableOn ℂ (H∘E.symm) (E '' (O∪W)):=by
    rw [image_union]
    intro z hz
    rcases hz with hz|hz
    · exact (hEO.differentiableAt ((E.isOpenMap O hO).mem_nhds hz)).differentiableWithinAt
    · exact (hEW.differentiableAt ((E.isOpenMap W hW).mem_nhds hz)).differentiableWithinAt
  have hEout:DifferentiableOn ℂ E {z:ℂ|R<‖z‖}:=by
    have hU:IsOpen {z:ℂ|R<‖z‖}:=isOpen_lt continuous_const continuous_norm
    have hD:∀ᵐ z ∂volume,z∈{z:ℂ|R<‖z‖}→DifferentiableAt ℂ E z:=by
      filter_upwards [hE.ae_differentiableAt,hE.2.2] with z hz hCoef hOut
      apply differentiableAt_complex_of_dzbar_zero hz
      change dzbar E z=βE.μ z*dz E z at hCoef
      rw [hCoef,hZero z hOut,zero_mul]
    have hWeak:WeakActualGradientOn E {z:ℂ|R<‖z‖}:=by
      intro φ hφ hc hs v
      exact qc_weakActualGradient hE φ hφ hc (subset_univ _) v
    exact holomorphicOn_of_weakGradient_ae_complex hU E.continuous.continuousOn hWeak hD
  exact ⟨E,βE,hE,hAll,hEout⟩

end GeneralMultibrot.ActualAKLSFiniteLocalQCStraightener

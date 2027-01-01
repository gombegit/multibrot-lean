/-
Actual global quasiconformal extension of an arbitrary holomorphically
embedded closed disk into a larger round disk. The extension is exactly
the prescribed analytic embedding on the inner round disk and exactly
identity outside. This is the geometric extension needed for
polynomial-like straightening, not a postulated motion extension.
-/
module
public import GeneralMultibrot.ActualAmbientLipschitz
public import GeneralMultibrot.QCCircularSeams

@[expose] public section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real NNReal ComplexConjugate
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.AnnularTurnLift
open GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.AnalyticStripReflectionBound GeneralMultibrot.AnalyticRingInterpolation
open GeneralMultibrot.ActualAnalyticDiskRing GeneralMultibrot.ActualRingBoundaryContinuation
open GeneralMultibrot.ActualAnnularInterpolationMap GeneralMultibrot.ActualAnnularInterpolationRegularity
open GeneralMultibrot.ActualAmbientInterpolation GeneralMultibrot.ActualAmbientLipschitz
open GeneralMultibrot.AnalyticRingInterpolationQC GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.ActualClosedAnnularQuotient GeneralMultibrot.QCCircularSeams
noncomputable section
namespace GeneralMultibrot.ActualAnalyticDiskQCExtension
set_option maxHeartbeats 1000000

/-- Explicit true compactly supported QC extension, derived from the
entire actual physical disk/annulus geometry, conformal reflection,
radial interpolation, and circular-seam ACL. -/
theorem actual_qc_analytic_disk_extension {m:ℂ→ℂ} {r ρ c:ℝ}
    (hr:1<r) (hc:0<c) (hcρ:c<ρ)
    (hm:DifferentiableOn ℂ m (ball (0:ℂ) r)) (hi:InjOn m (ball (0:ℂ) r))
    (hmap:MapsTo m (ball (0:ℂ) r) (ball 0 ρ)) :
    ∃ Ω:ℂ→ℂ,∃ μ:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic Ω μ ∧
      (∀z:ℂ,‖z‖≤c→Ω z=m (z/(c:ℂ))) ∧
      (∀z:ℂ,ρ≤‖z‖→Ω z=z) := by
  have hρ : 0<ρ := hc.trans hcρ
  have hc0 : (c:ℂ)≠0 := by exact_mod_cast hc.ne'
  let K := m '' closedBall (0:ℂ) 1
  obtain ⟨hK,_,_,_⟩ := analytic_disk_full hr hm hi
  have hKU : K⊆ball (0:ℂ) ρ := image_subset_iff.mpr (fun z hz=>hmap (closedBall_subset_ball hr hz))
  obtain ⟨q,hq,hmax⟩ := hK.exists_isMaxOn ⟨m 0,mem_image_of_mem _ (by simp)⟩ continuous_norm.continuousOn
  let a := (‖q‖+ρ)/2
  have hqρ := mem_ball_zero_iff.mp (hKU hq)
  have ha : 0<a := by dsimp [a]; linarith [norm_nonneg q]
  have haρ : a<ρ := by dsimp [a]; linarith
  have hKa : K⊆ball (0:ℂ) a := fun z hz=>mem_ball_zero_iff.mpr (by
    have hx := hmax hz
    change ‖z‖≤‖q‖ at hx
    dsimp [a]
    linarith)
  obtain ⟨R,h,D⟩ := actual_disk_ring hr hρ hm hi hmap
  have hh := D.cover.pos
  obtain ⟨P,W,A,B,hWo,hW,hPd,hPR,hPper,hAc,hBc,hAi,hBi,hAp,hBp,hAd,hBd,hPL,hPU⟩ :=
    actual_analytic_ring_boundary hr ha haρ hm hi hmap hKa D
  let b:=Real.log (ρ/c)/(2*Real.pi)
  have hratio : 1<ρ/c := (one_lt_div hc).mpr hcρ
  have hb : 0<b := div_pos (Real.log_pos hratio) (by positivity)
  have hscale : c*Real.exp (2*Real.pi*b)=ρ := by
    dsimp [b]
    rw [mul_div_cancel₀ _ (show 2*Real.pi≠0 by positivity),Real.exp_log (by linarith)]
    field_simp
  obtain ⟨k,hk,hHdist⟩ := mixStrip_uniform_distortion hb hh hAc hBc hAp hBp hAd hBd
  let G := P ∘ mixStrip b h A B ∘ normalizedLog
  obtain ⟨hGc,hGexp,hGb,hGL,hGU⟩ := actual_annular_interpolation_map hb D
    (hPd.continuousOn.mono hW) hPR hPper hAc.continuous hBc.continuous hAi hBi hAp hBp hPL hPU
  obtain ⟨Ω,hΩ,hΩL,hΩM,hΩO⟩ := actual_ambient_interpolation hr hc hcρ hb hscale hm hi hmap
    hGc hGb hGL hGU
  have hGExt : ∀w∈closedAnnulus b,∃ O:Set ℂ,∃ F:ℂ→ℂ,IsOpen O ∧ w∈O ∧
      ContDiffOn ℝ 1 F O ∧ EqOn F G (O∩closedAnnulus b) := by
    intro w hw
    exact actual_annulus_local_smooth (R:=R) hb hh hWo hW hPd hAc hBc hAi hBi hAp hBp hGexp hw
  obtain ⟨Klip,hLip⟩ := actual_ambient_interpolation_lipschitz hr hc hcρ hscale hm hΩL hΩM hΩO hGL hGU hGExt
  have hGdist : ∀w∈roundAnnulus b,DifferentiableAt ℝ G w ∧ dz G w≠0 ∧
      ‖dzbar G w‖≤k*‖dz G w‖ := by
    intro w hw
    exact actual_annulus_distortion hb hh hWo hW hPd hAc hBc hAi hBi hAp hBp hGexp hPR D.cover.deriv_ne hk.1 hHdist hw
  have hnorm : ∀z:ℂ,‖z/(c:ℂ)‖=‖z‖/c := by intro z; rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hc.le]
  have hscale' : ρ/c=Real.exp (2*Real.pi*b) := (div_eq_iff hc.ne').mpr (by nlinarith [hscale])
  have hloc : ∀z:ℂ,‖z‖≠c→‖z‖≠ρ→DifferentiableAt ℝ Ω z ∧ dz Ω z≠0 ∧
      ‖dzbar Ω z‖≤k*‖dz Ω z‖ := by
    intro z hz₀ hz₁
    by_cases hzc:‖z‖<c
    · let L : ℂ→ℂ := fun z=>m (z/(c:ℂ))
      have harg : z/(c:ℂ)∈ball (0:ℂ) r := by
        rw [mem_ball_zero_iff,hnorm]
        exact ((div_lt_one hc).mpr hzc).trans hr
      have hmd := (hm.differentiableAt (isOpen_ball.mem_nhds harg)).hasDerivAt
      have hLd := HasDerivAt.comp (h₂:=m) (h:=fun z:ℂ=>z/(c:ℂ)) z hmd
        ((hasDerivAt_id' z).div_const (c:ℂ))
      have hLne : deriv L z≠0 := by
        change deriv (m ∘ fun w:ℂ=>w/(c:ℂ)) z≠0
        rw [hLd.deriv]
        simp only [one_div]
        exact mul_ne_zero (GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hm hi harg) (inv_ne_zero hc0)
      have he : Ω=ᶠ[𝓝 z] L := Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hzc))
        (fun w hw=>hΩL w (mem_ball_zero_iff.mp hw).le)
      have hΩd := hLd.differentiableAt.congr_of_eventuallyEq he
      have hΩne : deriv Ω z≠0 := by rwa [he.deriv_eq]
      refine ⟨hΩd.restrictScalars ℝ,?_,?_⟩
      · rwa [dz_eq_deriv_of_differentiableAt_complex hΩd]
      · rw [dzbar_eq_zero_of_differentiableAt_complex hΩd,norm_zero]
        exact mul_nonneg hk.1 (norm_nonneg _)
    · have hcz : c<‖z‖ := lt_of_le_of_ne (le_of_not_gt hzc) hz₀.symm
      by_cases hzρ:‖z‖<ρ
      · let scale : ℂ→ℂ := fun w=>w/(c:ℂ)
        have harg : scale z∈roundAnnulus b := by
          change 1<‖z/(c:ℂ)‖ ∧ ‖z/(c:ℂ)‖<Real.exp (2*Real.pi*b)
          rw [hnorm,←hscale']
          exact ⟨(one_lt_div hc).mpr hcz,(div_lt_div_iff_of_pos_right hc).mpr hzρ⟩
        let M : ℂ→ℂ := G ∘ scale
        obtain ⟨hGd,hGn,hGbnd⟩ := hGdist _ harg
        have hsd : DifferentiableAt ℂ scale z := differentiableAt_id.div_const _
        have hsder : deriv scale z=(c:ℂ)⁻¹ := by
          change deriv (fun w:ℂ=>w/(c:ℂ)) z=(c:ℂ)⁻¹
          rw [((hasDerivAt_id' z).div_const (c:ℂ)).deriv,one_div]
        have he : Ω=ᶠ[𝓝 z] M := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const) |>.mem_nhds ⟨hcz,hzρ⟩] with w hw
          exact hΩM w hw.1 hw.2
        have hMd : DifferentiableAt ℝ M z := hGd.comp z (hsd.restrictScalars ℝ)
        have hcomp := wirtinger_comp (F:=G) (G:=scale) hGd (hsd.restrictScalars ℝ)
        rw [dz_eq_deriv_of_differentiableAt_complex hsd,dzbar_eq_zero_of_differentiableAt_complex hsd,hsder] at hcomp
        simp only [map_zero,zero_mul,mul_zero,zero_add,add_zero] at hcomp
        have hdEq : dz Ω z=dz M z := by unfold dz; rw [he.fderiv_eq]
        have hBq : dzbar Ω z=dzbar M z := by unfold dzbar; rw [he.fderiv_eq]
        rw [hdEq,hBq]
        change DifferentiableAt ℝ Ω z ∧ dz (fun w=>G (scale w)) z≠0 ∧
          ‖dzbar (fun w=>G (scale w)) z‖≤k*‖dz (fun w=>G (scale w)) z‖
        rw [hcomp.1,hcomp.2]
        refine ⟨hMd.congr_of_eventuallyEq he,mul_ne_zero hGn (inv_ne_zero hc0),?_⟩
        rw [norm_mul,norm_mul,Complex.norm_conj,←mul_assoc]
        exact mul_le_mul_of_nonneg_right hGbnd (norm_nonneg _)
      · have hρz : ρ<‖z‖ := lt_of_le_of_ne (le_of_not_gt hzρ) hz₁.symm
        have he : Ω=ᶠ[𝓝 z] id := Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hρz)
          (fun w hw=>hΩO w hw.le)
        have hΩd : DifferentiableAt ℂ Ω z := differentiableAt_id.congr_of_eventuallyEq he
        have hne : deriv Ω z≠0 := by rw [he.deriv_eq,deriv_id]; norm_num
        refine ⟨hΩd.restrictScalars ℝ,?_,?_⟩
        · rwa [dz_eq_deriv_of_differentiableAt_complex hΩd]
        · rw [dzbar_eq_zero_of_differentiableAt_complex hΩd,norm_zero]
          exact mul_nonneg hk.1 (norm_nonneg _)
  obtain ⟨μ,hμ⟩ := qc_of_lipschitz_off_circles hΩ hLip hk.1 hk.2 hloc
  exact ⟨Ω,μ,hμ,hΩL,hΩO⟩

end GeneralMultibrot.ActualAnalyticDiskQCExtension

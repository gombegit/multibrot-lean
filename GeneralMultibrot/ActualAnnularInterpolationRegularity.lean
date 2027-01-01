/-
The physical interpolation is locally real C¹ even on neighborhoods of
both boundary circles when taken from the annular side, and has exactly
the strip's uniform Beltrami ratio in the open annulus.
-/
module
public import GeneralMultibrot.ActualAnnularInterpolationMap

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.AnnularTurnLift
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.ActualAnalyticDiskRing
open GeneralMultibrot.ActualClosedAnnularQuotient GeneralMultibrot.ActualAnnularInterpolationMap
open GeneralMultibrot.AnalyticStripReflectionBound GeneralMultibrot.AnalyticRingInterpolation
open GeneralMultibrot.AnalyticRingInterpolationQC GeneralMultibrot.RigidityBeltrami
noncomputable section
namespace GeneralMultibrot.ActualAnnularInterpolationRegularity
set_option maxHeartbeats 1000000

/-- Local analytic logarithmic coordinate at every point of the closed
physical annulus, including points on the principal branch cut. -/
theorem annulus_local_log {b:ℝ} {w:ℂ} (hw:w∈closedAnnulus b) :
    ∃ L:ℂ→ℂ,∃ O:Set ℂ,IsOpen O ∧ w∈O ∧
      DifferentiableOn ℂ L O ∧
      (∀u∈O,annularExp (L u)=u) ∧
      (∀u∈O∩closedAnnulus b,L u∈closedStripBand 0 b) ∧
      (∀u∈O∩roundAnnulus b,L u∈verticalStrip b) ∧
      ∀u∈O,deriv L u≠0 := by
  have hw0 : w≠0 := norm_pos_iff.mp (by linarith [hw.1])
  let O := (fun u:ℂ=>u/w) ⁻¹' slitPlane
  have hOo : IsOpen O := isOpen_slitPlane.preimage (by fun_prop)
  have hwO : w∈O := by
    change w/w∈slitPlane
    rw [div_self hw0]
    simp
  let L : ℂ→ℂ := fun u=>normalizedLog w+normalizedLog (u/w)
  have hLd : DifferentiableOn ℂ L O := (differentiableOn_const _).add
    (((differentiableOn_id.div_const w).clog (fun u hu=>hu)).div_const _)
  have hLE : ∀u∈O,annularExp (L u)=u := by
    intro u hu
    have hu0 : u/w≠0 := slitPlane_ne_zero hu
    unfold L annularExp
    rw [mul_add,exp_add]
    change annularExp (normalizedLog w)*annularExp (normalizedLog (u/w))=u
    rw [annularExp_normalizedLog hw0,annularExp_normalizedLog hu0]
    field_simp
  have hLm : ∀u∈O∩closedAnnulus b,L u∈closedStripBand 0 b := by
    intro u hu
    have hnorm := annular_exp_norm (L u)
    rw [hLE u hu.1] at hnorm
    change 0≤(L u).re ∧ (L u).re≤b
    exact ⟨by
      have h1 := hu.2.1
      rw [hnorm,Real.one_le_exp_iff] at h1
      exact nonneg_of_mul_nonneg_right h1 (by positivity),
      by
      have h1 := hu.2.2
      rw [hnorm,Real.exp_le_exp] at h1
      exact le_of_mul_le_mul_left h1 (by positivity)⟩
  have hLmo : ∀u∈O∩roundAnnulus b,L u∈verticalStrip b := by
    intro u hu
    have hnorm := annular_exp_norm (L u)
    rw [hLE u hu.1] at hnorm
    change 0<(L u).re ∧ (L u).re<b
    exact ⟨by
      have h1 := hu.2.1
      rw [hnorm,Real.one_lt_exp_iff] at h1
      exact pos_of_mul_pos_right h1 (by positivity),
      by
      have h1 := hu.2.2
      rw [hnorm,Real.exp_lt_exp] at h1
      exact lt_of_mul_lt_mul_left h1 (by positivity)⟩
  refine ⟨L,O,hOo,hwO,hLd,hLE,hLm,hLmo,?_⟩
  intro u hu hn
  have hd := (annularExp_deriv (L u)).comp u
    (hLd.differentiableAt (hOo.mem_nhds hu)).hasDerivAt
  have he : (annularExp ∘ L)=ᶠ[𝓝 u] id := Filter.eventually_of_mem (hOo.mem_nhds hu) (fun u hu=>hLE u hu)
  have hd' := (hd.congr_of_eventuallyEq he.symm).deriv
  rw [hn,mul_zero] at hd'
  simpa using hd'

/-- Real C¹ extension of the actual physical annular interpolation on a
neighborhood of any point of its closed annulus. Its local extension
agrees with the global quotient, not a chosen branch on a cut. -/
theorem actual_annulus_local_smooth {P R G:ℂ→ℂ} {W:Set ℂ} {b h:ℝ}
    (hb:0<b) (hh:0<h)
    (hWo:IsOpen W) (hW:closedStripBand 0 h⊆W) (hPd:DifferentiableOn ℂ P W)
    {A B:ℝ→ℝ} (hAc:ContDiff ℝ 1 A) (hBc:ContDiff ℝ 1 B)
    (hAi:StrictMono A) (hBi:StrictMono B)
    (hAp:∀t:ℝ,A (t+1)=A t+1) (hBp:∀t:ℝ,B (t+1)=B t+1)
    (hG:∀z∈closedStripBand 0 b,G (annularExp z)=P (mixStrip b h A B z))
    {w:ℂ} (hw:w∈closedAnnulus b) :
    ∃ O:Set ℂ,∃ F:ℂ→ℂ,IsOpen O ∧ w∈O ∧ ContDiffOn ℝ 1 F O ∧
      EqOn F G (O∩closedAnnulus b) := by
  let H := mixStrip b h A B
  have hHc := mixStrip_smooth (b:=b) (h:=h) hAc hBc
  have hHm := (mixStrip_closed_bijOn hb hh hAc.continuous hBc.continuous hAi hBi hAp hBp).mapsTo
  obtain ⟨L,O₀,hO₀,hwO₀,hLd,hLE,hLm,_,_⟩ := annulus_local_log hw
  let O := O₀ ∩ (H ∘ L) ⁻¹' W
  have hHLc : ContinuousOn (H ∘ L) O₀ := hHc.continuous.comp_continuousOn hLd.continuousOn
  have hOo : IsOpen O := hHLc.isOpen_inter_preimage hO₀ hWo
  have hwO : w∈O := ⟨hwO₀,hW (hHm (hLm w ⟨hwO₀,hw⟩))⟩
  let F := P ∘ H ∘ L
  have hFd : ContDiffOn ℝ 1 F O := by
    intro u hu
    have hPcd : ContDiffAt ℝ 1 P (H (L u)) :=
      ((hPd.analyticAt (hWo.mem_nhds hu.2)).contDiffAt : ContDiffAt ℂ 1 P _).restrict_scalars ℝ
    have hLcd : ContDiffAt ℝ 1 L u :=
      ((hLd.analyticAt (hO₀.mem_nhds hu.1)).contDiffAt : ContDiffAt ℂ 1 L _).restrict_scalars ℝ
    exact (hPcd.comp u (hHc.contDiffAt.comp u hLcd)).contDiffWithinAt
  refine ⟨O,F,hOo,hwO,hFd,?_⟩
  intro u hu
  change P (H (L u))=G u
  calc
    P (H (L u))=G (annularExp (L u)) := (hG _ (hLm u ⟨hu.1.1,hu.2⟩)).symm
    _=G u := congrArg G (hLE u hu.1.1)

/-- Pointwise physical distortion is exactly the interpolated
strip distortion up to pre/post conformal scale. -/
theorem actual_annulus_distortion {P R G:ℂ→ℂ} {W:Set ℂ} {b h:ℝ}
    (hb:0<b) (hh:0<h)
    (hWo:IsOpen W) (hW:closedStripBand 0 h⊆W) (hPd:DifferentiableOn ℂ P W)
    {A B:ℝ→ℝ} (hAc:ContDiff ℝ 1 A) (hBc:ContDiff ℝ 1 B)
    (hAi:StrictMono A) (hBi:StrictMono B)
    (hAp:∀t:ℝ,A (t+1)=A t+1) (hBp:∀t:ℝ,B (t+1)=B t+1)
    (hG:∀z∈closedStripBand 0 b,G (annularExp z)=P (mixStrip b h A B z))
    (hPR:EqOn P R (verticalStrip h))
    (hRne:∀z∈verticalStrip h,deriv R z≠0)
    {k:ℝ} (hk:0≤k)
    (hHdist:∀z∈closedStripBand 0 b,dz (mixStrip b h A B) z≠0 ∧
      ‖dzbar (mixStrip b h A B) z‖≤k*‖dz (mixStrip b h A B) z‖)
    {w:ℂ} (hw:w∈roundAnnulus b) :
    DifferentiableAt ℝ G w ∧ dz G w≠0 ∧ ‖dzbar G w‖≤k*‖dz G w‖ := by
  let H := mixStrip b h A B
  have hHd := (mixStrip_smooth (b:=b) (h:=h) hAc hBc).differentiable (by norm_num)
  have hHm := (mixStrip_open_bijOn hb hh hAc.continuous hBc.continuous hAi hBi hAp hBp).mapsTo
  have hsub : verticalStrip b⊆closedStripBand 0 b := stripBand_subset_closed 0 b
  obtain ⟨L,O,hOo,hwO,hLd,hLE,hLm,hLmo,hLn⟩ := annulus_local_log (show w∈closedAnnulus b from ⟨hw.1.le,hw.2.le⟩)
  let F := P ∘ H ∘ L
  have hLz := hLmo w ⟨hwO,hw⟩
  have hPL := hHm hLz
  have hPd' := hPd.differentiableAt (hWo.mem_nhds (hW ⟨hPL.1.le,hPL.2.le⟩))
  have hPne : deriv P (H (L w))≠0 := by
    have he : P=ᶠ[𝓝 (H (L w))] R :=
      hPR.eventuallyEq_of_mem ((stripBand_open 0 h).mem_nhds hPL)
    rw [he.deriv_eq]
    exact hRne _ hPL
  have hLd' := hLd.differentiableAt (hOo.mem_nhds hwO)
  have hFeq : F =ᶠ[𝓝 w] G := by
    filter_upwards [(hOo.inter (roundAnnulus_open b)).mem_nhds ⟨hwO,hw⟩] with u hu
    change P (H (L u))=G u
    calc
      P (H (L u))=G (annularExp (L u)) := (hG _ (hsub (hLmo u hu))).symm
      _=G u := congrArg G (hLE u hu.1)
  have hFd : DifferentiableAt ℝ F w :=
    (hPd'.restrictScalars ℝ).comp w ((hHd (L w)).comp w (hLd'.restrictScalars ℝ))
  have hHL := wirtinger_comp (F:=H) (G:=L) (hHd (L w)) (hLd'.restrictScalars ℝ)
  have hPH := wirtinger_comp (F:=P) (G:=fun u=>H (L u)) (hPd'.restrictScalars ℝ) ((hHd (L w)).comp w (hLd'.restrictScalars ℝ))
  have hLdz := dz_eq_deriv_of_differentiableAt_complex hLd'
  have hLbar := dzbar_eq_zero_of_differentiableAt_complex hLd'
  have hPdz := dz_eq_deriv_of_differentiableAt_complex hPd'
  have hPbar := dzbar_eq_zero_of_differentiableAt_complex hPd'
  rw [hLdz,hLbar] at hHL
  simp only [map_zero,mul_zero,zero_mul,add_zero,zero_add] at hHL
  rw [hPdz,hPbar] at hPH
  simp only [zero_mul,add_zero,zero_add] at hPH
  rw [hHL.1,hHL.2] at hPH
  have heD : dz G w=dz F w := by unfold dz; rw [hFeq.fderiv_eq]
  have heB : dzbar G w=dzbar F w := by unfold dzbar; rw [hFeq.fderiv_eq]
  rw [heD,heB]
  change DifferentiableAt ℝ G w ∧
    dz (fun u=>P (H (L u))) w≠0 ∧
    ‖dzbar (fun u=>P (H (L u))) w‖≤k*‖dz (fun u=>P (H (L u))) w‖
  rw [hPH.1,hPH.2]
  have hdist := hHdist (L w) (hsub hLz)
  refine ⟨hFd.congr_of_eventuallyEq hFeq.symm, mul_ne_zero hPne (mul_ne_zero hdist.1 (hLn w hwO)),?_⟩
  simp only [norm_mul,Complex.norm_conj]
  calc
    ‖deriv P (H (L w))‖*(‖dzbar H (L w)‖*‖deriv L w‖)
        ≤ ‖deriv P (H (L w))‖*((k*‖dz H (L w)‖)*‖deriv L w‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdist.2 (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

end GeneralMultibrot.ActualAnnularInterpolationRegularity

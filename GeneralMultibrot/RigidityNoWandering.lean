/- All-degree boundary no-wandering obstruction, with exact verified
MRMT and smooth disk seed, following the logic of pinned Kurik PcA--PcC. -/
module

public import GeneralMultibrot.RigidityWanderingDisk
public import GeneralMultibrot.FatouComponentCover

@[expose] public section

open Set Filter Topology Metric Function Complex MeasureTheory
open scoped ComplexConjugate ENNReal
open GeneralMultibrot.RigidityCoefficientSpread
open GeneralMultibrot.RigidityWanderingDisk
open GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.RigidityWeyl

namespace GeneralMultibrot.RigidityNoWandering

/-- The actual principal solution of an exterior-zero coefficient is
    holomorphic on that exterior, via the verified weak CR theorem. -/
theorem qc_holomorphic_of_zero_coeff {F : ℂ → ℂ}
    {b : NoWanderingDomains.BeltramiCoeff} (hF : NoWanderingDomains.IsQCAnalytic F b)
    {U : Set ℂ} (hU : IsOpen U) (hzero : ∀ᵐ z ∂volume, z ∈ U → b.μ z = 0) :
    DifferentiableOn ℂ F U := by
  have hAE : ∀ᵐ z ∂volume, z ∈ U → DifferentiableAt ℂ F z := by
    filter_upwards [hF.ae_differentiableAt,hF.2.2,hzero] with z h1 h2 h0 hz
    apply differentiableAt_complex_of_dzbar_zero h1
    change NoWanderingDomains.dzbar F z = 0
    rw [h2,h0 hz,zero_mul]
  have hweak : WeakActualGradientOn F U := by
    intro φ hφ hcs hsub v
    exact qc_weakActualGradient hF φ hφ hcs (subset_univ _) v
  exact holomorphicOn_of_weakGradient_ae_complex hU hF.1.1.continuous.continuousOn hweak hAE

/-- Explicit analytic obstruction to an actual wandering open component:
    given the orbit-disjointness and univalence of the actual forward
    iterates, no such open W can occur at a boundary parameter. The
    entire coefficient deformation, boundary no-motion and disk
    contradiction are proved, not assumed. -/
theorem no_wandering_injective_component (d : ℕ) (hd : 2 ≤ d) {c : ℂ}
    (hc : c ∈ frontier (multibrotSet d))
    {W : Set ℂ} (hW : IsOpen W) (hWne : W.Nonempty)
    (hWK : W ⊆ filledJuliaSet d c)
    (hfr : frontier W ⊆ closure ((filledJuliaSet d c)ᶜ))
    (hwand : ∀ i j : ℕ, i ≠ j →
      Disjoint ((criticalIter d c)^[i] '' W) ((criticalIter d c)^[j] '' W))
    (hinj : ∀ j, InjOn (criticalIter d c)^[j] W) : False := by
  classical
  obtain ⟨a,ha⟩ := hWne
  obtain ⟨ρ,hρ,hD⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds ha)
  let D := closedBall a ρ
  obtain ⟨A,bA,ε,hA,hε,hε',hin,hout⟩ := exists_disk_test_qc a hρ
  let κ := bA.normInf
  have hκ0 : 0 ≤ κ := bA.normInf_nonneg
  have hκ : κ < 1 := bA.normInf_lt_one
  let S : Set ℂ := {z | ‖bA.μ z‖ ≤ κ}
  have hSm : MeasurableSet S := measurableSet_le bA.measurable.norm measurable_const
  let ν0 := S.indicator bA.μ
  have hν0 : Measurable ν0 := bA.measurable.indicator hSm
  have hνbound : ∀ z, ‖ν0 z‖ ≤ κ := by
    intro z
    by_cases hz : z ∈ S
    · rw [show ν0 z = bA.μ z from indicator_of_mem hz _]
      exact hz
    · rw [show ν0 z = 0 from indicator_of_notMem hz _,norm_zero]
      exact hκ0
  have hνeq : ν0 =ᵐ[volume] bA.μ := by
    filter_upwards [RigidityMRMT.ae_norm_le_normInf bA] with z hz
    exact indicator_of_mem (show z ∈ S from hz) _
  obtain ⟨μ,hμ,hμb,hμoff,hμinv,hμD,hμW⟩ :=
    spread d hd c hWK (isCompact_closedBall a ρ) hD hwand hinj hν0 hκ0 hνbound
  have hcoeff : ∀ᵐ z ∂volume, z ∈ W → μ z = bA.μ z := by
    let hhomeo := hA.1.1.homeomorph A
    have hAE : ∀ᵐ z ∂volume, NoWanderingDomains.dz A z ≠ 0 := by
      have he : (⇑hhomeo : ℂ → ℂ) = A := funext (fun z => by unfold hhomeo; exact IsHomeomorph.homeomorph_apply A hA.1.1 z)
      have hA' : NoWanderingDomains.IsQCAnalytic hhomeo bA := by rw [he]; exact hA
      rw [← he]
      exact (RigidityMRMT.qc_good_differential hA').mono (fun _ hz => hz.2.2.1)
    filter_upwards [hνeq,hA.2.2,hAE] with z hz hbel hdz hzW
    by_cases hzD : z ∈ D
    · rw [hμD z hzD,hz]
    · rw [hμW z hzW hzD]
      have hlt : ρ < ‖z-a‖ := by rwa [mem_closedBall,dist_eq_norm,not_le] at hzD
      have hne : z-a ≠ 0 := norm_pos_iff.1 (hρ.trans hlt)
      have hh : DifferentiableAt ℂ (fun w : ℂ => w+(ε:ℂ)*(ρ:ℂ)^2/(w-a)) z := by fun_prop
      have hAhol := hh.congr_of_eventuallyEq (by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hzD] with w hw
        exact hout w (by rw [mem_compl_iff,mem_closedBall,dist_eq_norm,not_le] at hw; exact hw.le))
      have hzero := dzbar_eq_zero_of_differentiableAt_complex hAhol
      change NoWanderingDomains.dzbar A z = 0 at hzero
      rw [hbel] at hzero
      exact ((mul_eq_zero.mp hzero).resolve_right hdz).symm
  obtain ⟨b,hb⟩ := RigidityMRMT.exists_beltramiCoeff hμ hκ (Filter.Eventually.of_forall hμb)
  have hsupp : ∀ z : ℂ, 1+‖c‖ < ‖z‖ → b.μ z = 0 := by
    intro z hz
    rw [hb]
    apply hμoff
    intro h
    have hh := filledJuliaSet_subset_closedBall hd c h
    rw [mem_closedBall,dist_zero_right] at hh
    linarith
  obtain ⟨r,F,hr,hinit,hinf,hparam,hprincipal,_,_⟩ := RigidityMRMT.exists_principal_QC_family b hsupp
  have hConjhol : ∀ t ∈ ball (0:ℂ) r, ∀ w : ℂ, w ≠ F t 0 →
      DifferentiableAt ℂ (conjugateIter d c (F t)) w := by
    intro t ht w hw
    obtain ⟨ht',hsol⟩ := hprincipal t ht
    have hInv : ∀ᵐ z ∂volume, (b.scale t ht').μ (criticalIter d c z) *
        conj ((d:ℂ)*z^(d-1)) = (b.scale t ht').μ z*((d:ℂ)*z^(d-1)) := by
      filter_upwards with z
      change (t*b.μ (criticalIter d c z))*conj (dd d z) = (t*b.μ z)*dd d z
      rw [hb]
      linear_combination t*hμinv z
    exact (qc_invariant_conjugate_holomorphic hd hsol.isQCAnalytic hInv).differentiableAt
      (isClosed_singleton.isOpen_compl.mem_nhds hw)
  have h1r : (1:ℂ) ∈ ball 0 r := by simpa using hr
  have hmotion := principal_deformation_boundary_no_motion d hd hc (by linarith : 0 < r)
    F hinit hinf hConjhol hparam 1 h1r
  let E := F 1
  have hEprincipal : NoWanderingDomains.IsQCAnalytic E b := by
    obtain ⟨ht',hsol⟩ := hprincipal 1 h1r
    have he : b.scale 1 ht' = b := by
      cases b
      simp [NoWanderingDomains.BeltramiCoeff.scale]
    exact he ▸ hsol.isQCAnalytic
  let H := centerHomeomorph E
  have hHhol : ∀ w : ℂ, w ≠ 0 → DifferentiableAt ℂ (conjugateIter d c H) w := by
    intro w hw
    have hw' : w+E 0 ≠ E 0 := by intro he; exact hw (by linear_combination he)
    have hD := hConjhol 1 h1r (w+E 0) hw'
    have hT : DifferentiableAt ℂ (fun u : ℂ => u+E 0) w := differentiableAt_id.add_const _
    have hC := (hD.comp w hT).sub_const (E 0)
    have heq : conjugateIter d c H =
        (fun u => conjugateIter d c E (u+E 0)-E 0) := funext (conjugateIter_centerHomeomorph d c E)
    rwa [heq]
  have hHnorm := center_ratio_tendsto_one E (hinf 1 h1r)
  have hHself : ∀ z, H (criticalIter d c z) = criticalIter d c (H z) := by
    have h := normalized_conjugacy d hd c H (centerHomeomorph_zero E) hHnorm hHhol
    have hHc : H c = c := hmotion
    simpa only [hHc] using h
  have hEhol : DifferentiableOn ℂ E (filledJuliaSet d c)ᶜ :=
    qc_holomorphic_of_zero_coeff hEprincipal (isClosed_filledJuliaSet hd c).isOpen_compl
      (Filter.Eventually.of_forall (fun z hz => by rw [hb]; exact hμoff z hz))
  have hHhol' : DifferentiableOn ℂ H (filledJuliaSet d c)ᶜ := hEhol.sub_const _
  have hHid := exterior_self_conjugacy_identity d hd ((isClosed_multibrotSet d).frontier_subset hc)
    hHself hHhol' hHnorm
  have hFar : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ∉ filledJuliaSet d c :=
    Bornology.isBounded_def.mp (isCompact_filledJuliaSet hd c).isBounded
  have hE0 : E 0 = 0 := by
    have hlim : Tendsto (fun _ : ℂ => E 0) (Bornology.cobounded ℂ) (nhds 0) := by
      refine (hinf 1 h1r).congr' ?_
      filter_upwards [hFar] with z hz
      have he := hHid (subset_closure hz)
      change E z-E 0 = z at he
      change E z-z = E 0
      linear_combination he
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  have hEfr : ∀ z ∈ frontier W, E z = z := by
    intro z hz
    have he := hHid (hfr hz)
    change E z-E 0 = z at he
    simpa [hE0] using he
  have hEcoeff : ∀ᵐ z ∂volume, z ∈ W → bA.μ z = b.μ z := by
    filter_upwards [hcoeff] with z hz hzw
    rw [hb]
    exact (hz hzw).symm
  exact no_disk_correction hρ hA hε hε' hin hout hEprincipal hW
    ((isCompact_filledJuliaSet hd c).isBounded.subset hWK) hD hEfr hEcoeff

open GeneralMultibrot.FatouComponentCover

theorem iterate_interior_filled {d : ℕ} (hd : 2 ≤ d) {c z : ℂ}
    (hz : z ∈ interior (filledJuliaSet d c)) (n : ℕ) :
    (criticalIter d c)^[n] z ∈ interior (filledJuliaSet d c) := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [iterate_succ_apply']
    rw [← preimage_interior_filled hd c] at ih
    exact ih

/-- Genuine all-degree no wandering theorem at a boundary parameter for
    components of the actual filled-Julia interior. The forward component
    surjectivity and noncritical iterate univalence are checked in
    FatouComponentCover, so these are no longer hypotheses. -/
theorem no_wandering_actual_fatou_component {d : ℕ} (hd : 2 ≤ d) {c z : ℂ}
    (hc : c ∈ frontier (multibrotSet d)) (hz : z ∈ interior (filledJuliaSet d c))
    (hwand : ∀ i j : ℕ, i ≠ j →
      Disjoint (fatouComponent d c ((criticalIter d c)^[i] z))
        (fatouComponent d c ((criticalIter d c)^[j] z))) :
    False := by
  wlog havoid : ∀ i : ℕ, (0 : ℂ) ∉ fatouComponent d c ((criticalIter d c)^[i] z) generalizing z
  · push Not at havoid
    obtain ⟨m,hm⟩ := havoid
    refine this (z := (criticalIter d c)^[m+1] z) (iterate_interior_filled hd hz _) (fun i j hij => ?_) (fun i hi => ?_)
    · rw [← iterate_add_apply,← iterate_add_apply]
      exact hwand _ _ (by omega)
    · rw [← iterate_add_apply] at hi
      exact disjoint_left.1 (hwand _ m (by omega)) hi hm
  let W := fatouComponent d c z
  have hW : IsOpen W := fatouComponent_isOpen d c z
  have hWne : W.Nonempty := ⟨z,mem_connectedComponentIn hz⟩
  have hWK : W ⊆ filledJuliaSet d c := (connectedComponentIn_subset _ _).trans interior_subset
  have hWfr : frontier W ⊆ closure ((filledJuliaSet d c)ᶜ) := by
    have hcl : closure W ⊆ W ∪ (interior (filledJuliaSet d c))ᶜ := by
      simpa [W,fatouComponent] using CutTopology.closure_comp (X := ℂ) isOpen_interior.isClosed_compl z
    intro x hx
    rw [hW.frontier_eq] at hx
    rcases hcl hx.1 with h | h
    · exact False.elim (hx.2 h)
    · rwa [closure_compl]
  have hdj : ∀ i j : ℕ, i ≠ j →
      Disjoint ((criticalIter d c)^[i] '' W) ((criticalIter d c)^[j] '' W) := by
    intro i j hij
    rw [iterate_image_fatouComponent hd hz i,iterate_image_fatouComponent hd hz j]
    exact hwand i j hij
  have hInj : ∀ n, InjOn (criticalIter d c)^[n] W :=
    fun n => (noncritical_iterates_bijOn hd hz n (fun i _ => havoid i)).injOn
  exact no_wandering_injective_component d hd hc hW hWne hWK hWfr hdj hInj

/-- Every actual interior component eventually repeats at a boundary
    parameter, stated with exact iterate images. -/
theorem actual_fatou_component_eventually_periodic {d : ℕ} (hd : 2 ≤ d) {c z : ℂ}
    (hc : c ∈ frontier (multibrotSet d)) (hz : z ∈ interior (filledJuliaSet d c)) :
    ∃ i j : ℕ, i < j ∧
      fatouComponent d c ((criticalIter d c)^[i] z) =
      fatouComponent d c ((criticalIter d c)^[j] z) := by
  by_contra! h
  apply no_wandering_actual_fatou_component hd hc hz
  intro i j hij
  rw [disjoint_left]
  intro w hi hj
  have hEq : fatouComponent d c ((criticalIter d c)^[i] z) =
      fatouComponent d c ((criticalIter d c)^[j] z) := by
    unfold fatouComponent
    exact (connectedComponentIn_eq hi).trans (connectedComponentIn_eq hj).symm
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h i j hlt hEq
  · exact h j i hgt hEq.symm

end GeneralMultibrot.RigidityNoWandering

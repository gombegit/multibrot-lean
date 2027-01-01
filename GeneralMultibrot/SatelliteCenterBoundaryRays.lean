/- Actual shared center phase contacts are genuine Julia cutpoints
with at least two true external rays fixed by the ambient p-return.
No assumption about their exact angular period is needed. -/
module
public import GeneralMultibrot.CenterSharedContactCut
public import GeneralMultibrot.CenterPrimitiveRayDivider
public import GeneralMultibrot.CenterFixedMarkRayPeriod

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterContactDynamics GeneralMultibrot.CenterContactClassification
open GeneralMultibrot.CenterSharedContactCut GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterInternalFixedMarks GeneralMultibrot.CenterFixedMarkRayPeriod
open GeneralMultibrot.CenterDynamicalLC GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.ActualCutPointTwoRays GeneralMultibrot.ActualFiniteLandingPortrait
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.RepellingAccessibility GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalBoettcher
namespace GeneralMultibrot.SatelliteCenterBoundaryRays
set_option maxHeartbeats 1200000

theorem actual_shared_center_boundary_rays {d p:ℕ} (hd:2≤d) {c q:ℂ}
    (hc:IsCenter d c p) (hp:2≤p) (hq:q∈phaseContacts d c p 1) :
    q∈frontier (fatouComponent d c c) ∧
    (criticalIter d c)^[p] q=q ∧
    1<‖cycleMultiplier d c q p‖ ∧
    ∃ α β:ℝ,α<β ∧ β<α+1 ∧
      α∈landingAngles d hd c q ∧ β∈landingAngles d hd c q ∧
      phaseAngle α≠phaseAngle β ∧
      phaseAngle α^(d^p)=phaseAngle α ∧ phaseAngle β^(d^p)=phaseAngle β := by
  obtain ⟨M⟩ := actual_marked_coordinates hd hc
  have hCut := actual_phase_contact_is_cut hd hc M (show 1<p by omega) hq
  have hqJ := actual_phase_contact_frontier hd hc hq
  have hqK : q∈filledJuliaSet d c := by
    have h:=frontier_subset_closure hqJ
    rwa [(isClosed_filledJuliaSet hd c).closure_eq] at h
  have hqFix : q∈phaseBoundaryFixed d p c 1 := actual_phase_contacts_subset_boundary_fixed hd hc 1 hq
  have hqFr : q∈frontier (fatouComponent d c c) := by
    have h := hqFix.1
    change q∈frontier (fatouComponent d c ((criticalIter d c)^[1] 0)) at h
    simpa [criticalIter,zero_pow (by omega:d≠0)] using h
  have hqPer : PeriodicPointOfPeriod d c q p := ⟨hc.1,hqFix.2⟩
  let g := minimalPeriod (criticalIter d c) q
  have hg : ExactPeriodicPoint d c q g := periodicPoint_minimalPeriod hqPer
  have hgDiv : g∣p := (show IsPeriodicPt (criticalIter d c) p q from hqPer.2).minimalPeriod_dvd
  have hqRepG := center_periodic_julia_repelling hd hc hqJ hg
  have hqRepP : 1<‖cycleMultiplier d c q p‖ := by
    obtain ⟨k,hk⟩ := hgDiv
    have hk0 : k≠0 := by intro h;rw [h,mul_zero] at hk;omega
    rw [hk,cycleMultiplier_multiple hg.periodic,norm_pow]
    exact one_lt_pow₀ hqRepG hk0
  have hcM := (center_finite_interiority hd hc).2.2
  obtain ⟨α,β,hAB,hB1,hA,hB,hne⟩ := actual_cutpoint_has_two_rays hd hcM hqK hCut
  obtain ⟨u,hu,⟨n,hn,hnper⟩,huL⟩ := repelling_periodic_ray_accessible hd hg.1
    (globalChart d hd) hcM hg.periodic.2 hqRepG
  have hμ : cycleMultiplier d c q g≠0 := norm_pos_iff.mp (zero_lt_one.trans hqRepG)
  have hAper := periodic_anchor_forces_every_landing_phase hd hcM hg hμ hn hu (norm_phaseAngle α) huL hA hnper
  have hBper := periodic_anchor_forces_every_landing_phase hd hcM hg hμ hn hu (norm_phaseAngle β) huL hB hnper
  have force (θ:ℝ) (hθ:θ∈landingAngles d hd c q) (hper:phaseAngle θ^(d^n)=phaseAngle θ) :
      phaseAngle θ^(d^p)=phaseAngle θ := by
    have hpr : IsPeriodicPt (fun z:ℂ=>z^(d^p)) n (phaseAngle θ) := by
      have he (k:ℕ) : (fun z:ℂ=>z^(d^p))^[k] (phaseAngle θ)=phaseAngle θ^(d^(p*k)) := by
        induction k with
        | zero=>simp
        | succ k ih=>rw [Function.iterate_succ_apply',ih,Nat.mul_succ,pow_add,pow_mul,←pow_mul]
      have he' (k:ℕ) : phaseAngle θ^(d^(n*k))=phaseAngle θ := by
        induction k with
        | zero=>simp
        | succ k ih=>rw [Nat.mul_succ,pow_add,pow_mul,ih,hper]
      change (fun z:ℂ=>z^(d^p))^[n] (phaseAngle θ)=phaseAngle θ
      rw [he,Nat.mul_comm,he']
    exact actual_center_fixed_mark_ray_return hd hc 1 (by omega) hqFix hθ hn hpr
  exact ⟨hqFr,hqFix.2,hqRepP,α,β,hAB,hB1,hA,hB,hne,force α hA hAper,force β hB hBper⟩

end GeneralMultibrot.SatelliteCenterBoundaryRays

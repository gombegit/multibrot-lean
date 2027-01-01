/-
Choose the actual coherent internal-chart family by its true common
satellite contact, simultaneously at every periodic phase. The
choice is merely one fixed internal root-of-unity direction.
-/
module
public import GeneralMultibrot.UnboundedActualRotatedBasedReturn
public import GeneralMultibrot.UnboundedActualPartialArmShift
public import GeneralMultibrot.CenterContactClassification

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterInternalFixedMarks
open GeneralMultibrot.CenterContactDynamics GeneralMultibrot.CenterContactClassification
open GeneralMultibrot.UnboundedActualRotatedBasedReturn GeneralMultibrot.UnboundedActualPartialArmShift
namespace GeneralMultibrot.UnboundedActualMarkedContactFamily
set_option maxHeartbeats 1700000

theorem actual_contact_marked_phase_family {d n:ℕ} (hd:2≤d) {c q:ℂ}
    (hc:IsCenter d c n) (hq:q∈phaseContacts d c n 0):
    ∃ G:MarkedPhaseFamily d n c,∀ j<n,G.H j 1=orbitPoint d c q j:=by
  obtain ⟨G⟩:=actual_marked_phase_family hd hc
  obtain ⟨C,hC⟩:=G.chart 0 (Nat.zero_le n)
  obtain ⟨ω,hω,hωq⟩:=C.bijClosed.surjOn hq.1
  have hqJ:=actual_phase_contact_frontier hd hc hq
  have hωN:‖ω‖=1:=by
    have hle:=mem_closedBall_zero_iff.mp hω
    by_contra hne
    have hlt:‖ω‖<1:=lt_of_le_of_ne hle hne
    have hmem:q∈phaseFatou d c 0:=hωq ▸ C.bijInner.mapsTo (mem_ball_zero_iff.mpr hlt)
    exact hqJ.2 (connectedComponentIn_subset _ _ hmem)
  have hqFix:orbitPoint d c q n=q:=(actual_phase_contacts_subset_boundary_fixed hd hc 0 hq).2
  have hωFix:ω^d=ω:=by
    apply C.bijClosed.injOn (mem_closedBall_zero_iff.mpr (by rw [norm_pow,hωN,one_pow])) hω
    rw [←hC,←actual_marked_phase_return hc.periodic.1 G 0 hc.1 ω hω,hC,hωq]
    exact hqFix
  let G':=rotated_family G hωN hωFix
  have hGq:G'.H 0 1=q:=by change G.H 0 (ω*1)=q;rw [mul_one,hC,hωq]
  refine ⟨G',?_⟩
  intro j hj
  have he:=actual_partial_phase_power hd hc.1 G' (j:=0) (m:=j) hc.1 hj.le (1:ℂ) (by simp)
  rw [hGq,one_pow,zero_add,Nat.mod_eq_of_lt hj] at he
  exact he.symm

end GeneralMultibrot.UnboundedActualMarkedContactFamily

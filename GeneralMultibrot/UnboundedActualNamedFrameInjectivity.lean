/- Actual uniform injection for named satellite frames and their shifted
portrait disks, with no exact-old-period premise left open. -/
module
public import GeneralMultibrot.UnboundedActualFrameInjectivity
public import GeneralMultibrot.UnboundedActualFrameContactPeriod
public import GeneralMultibrot.UnboundedActualNamedSatelliteFull
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualNamedFrameInjectivity
open UnboundedCuspTheory (CuspDegree)
open UnboundedActualCenterFrame UnboundedActualCenterWind
open UnboundedActualFrameInjectivity UnboundedActualFrameContactPeriod
open UnboundedActualCenterCuspFamily CenterPhaseDynamics CenterContactDynamics UnboundedCenterIntegerIndex
open ActualParameterBoettcher ActualDynamicalBoettcher ParameterRaysCore
open UnboundedNearRoot UnboundedNearRoot.Cyc ParamRays
variable [Deg : CuspDegree]
set_option maxHeartbeats 1200000

theorem actual_uniform_named_frame_injectivity {C : ℝ} (hC : 1≤C) :
    ∃ A : ℝ,∃ k₀ : ℕ,6≤A ∧ ∀ (F : Frame C),k₀≤F.k→∀ (E : ExteriorData Deg.d),
      (∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)→
      ∀ c r b : ℂ,IsCenter Deg.d c F.n→
      r∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c)→
      ExactPeriodicPoint Deg.d r b F.nm→IsPrimitiveRoot (cycleMultiplier Deg.d r b F.nm) F.k→
      (F.S:Set ℂ)=centerMarks Deg.d c→
      (∀ i,F.P i 0∈phaseContacts Deg.d c F.n (idx F.n i)) →
      ∀ (G : MarkedPhaseFamily Deg.d F.n c) (T : ℤ→CuspTuple),
      (∀ i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i)) →
      (∀ i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i) →
      ∀ a : ℝ,A≤a→
      (∀ i,InjOn (F.P i) {u | ‖u‖≤1-a/F.k})∧
      ∀ i j,F.P i 0≠F.P j 0→Disjoint (F.P i '' {u | ‖u‖≤1-a/F.k})
        (F.P j '' {u | ‖u‖≤1-a/F.k}) := by
  obtain ⟨A,k₀,hA,h⟩ := actual_uniform_frame_based_injectivity hC
  refine ⟨A,k₀,hA,?_⟩
  intro F hk E hE c r b hc hr hb hPrim hS hContacts G T hT hTau a ha
  exact h F hk c hc hS (actual_named_frame_contact_period F E hE hc hr hb hPrim hContacts) G T hT hTau a ha

/-- Uniform center based-disk injection transfers exactly along the
physical cyclic shift from Frame to the actual moving portrait Disks. -/
theorem actual_shifted_portrait_disk_injective {C K Λ a : ℝ} (F : Frame C) {X : Full K Λ}
    (D : Disks X.sat) (hK : X.k=F.k) {j : ℤ}
    (hCov : ∀ i : ℤ,D.cov i=F.P (i+j))
    (hInj : ∀ i,InjOn (F.P i) {u | ‖u‖≤1-a/F.k}) :
    ∀ i,InjOn (D.cov i) (ball 0 (1-a/X.Y.k)) := by
  intro i
  rw [hCov i,show X.Y.k=F.k from hK]
  exact (hInj _).mono fun u hu=>(mem_ball_zero_iff.1 hu).le

end GeneralMultibrot.UnboundedActualNamedFrameInjectivity

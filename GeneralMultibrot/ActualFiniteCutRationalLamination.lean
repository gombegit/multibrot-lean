/-
Full actual rational dynamical-lamination invariance for repelling
infinite-orbit parameter pairs indistinguishable by finite physical
cuts. In particular the final MLC reduction requires only actual
pairwise rational combinatorial rigidity on this class.
-/
module
public import GeneralMultibrot.ActualEventualLandingMotion

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualEventualLandingMotion
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.RepellingRayStability GeneralMultibrot.MovingOrbitInverse
open GeneralMultibrot.RationalRayLanding GeneralMultibrot.UnbrokenPeriodicProfile
namespace GeneralMultibrot.ActualFiniteCutRationalLamination
set_option maxHeartbeats 2500000

/-- Two continuous genuine regular preperiodic endpoint branches
agree or disagree locally, provided their actual periodic targets
are repelling. No global analytically labeled branch is assumed. -/
theorem preperiodic_endpoint_equality_locally_constant {d m n:ℕ}
    {U:Set ℂ} {Y Z:U→ℂ} (hY:Continuous Y) (hZ:Continuous Z)
    (hYS:∀c:U,PeriodicPointOfPeriod d c (orbitPoint d c (Y c) m) n ∧
      1<‖cycleMultiplier d c (orbitPoint d c (Y c) m) n‖ ∧ cycleMultiplier d c (Y c) m≠0)
    (hZS:∀c:U,PeriodicPointOfPeriod d c (orbitPoint d c (Z c) m) n ∧
      1<‖cycleMultiplier d c (orbitPoint d c (Z c) m) n‖ ∧ cycleMultiplier d c (Z c) m≠0)
    {a:U} (he:Y a=Z a):
    ∀ᶠ b in 𝓝 a,Y b=Z b:=by
  let A:U→ℂ:=fun c=>orbitPoint d c (Y c) m
  let B:U→ℂ:=fun c=>orbitPoint d c (Z c) m
  have hA:Continuous A:=(continuous_orbitPoint_joint d m).comp (continuous_subtype_val.prodMk hY)
  have hB:Continuous B:=(continuous_orbitPoint_joint d m).comp (continuous_subtype_val.prodMk hZ)
  have hAB:A a=B a:=by dsimp [A,B];rw [he]
  let S:U→ℂ:=fun c=>secant d c (A c) (B c) n
  have hS:Continuous S:=(continuous_secant_joint d n).comp (continuous_subtype_val.prodMk (hA.prodMk hB))
  have hs:S a≠1:=by
    dsimp [S]
    rw [←hAB,secant_diagonal]
    intro h
    have hR:1<‖cycleMultiplier d a (A a) n‖:=(hYS a).2.1
    rw [h,norm_one] at hR
    exact (lt_irrefl 1) hR
  have hNear:∀ᶠ b in 𝓝 a,S b≠1:=hS.continuousAt.eventually_ne hs
  have hEQ:∀ᶠ b in 𝓝 a,A b=B b:=by
    filter_upwards [hNear] with b hb
    have h:=secant_sub_identity d b (A b) (B b) n
    rw [(hYS b).1.2,(hZS b).1.2] at h
    change A b-B b=(A b-B b)*S b at h
    by_contra hne
    have hN:A b-B b≠0:=sub_ne_zero.mpr hne
    exact hb (mul_left_cancel₀ hN (by simpa using h.symm))
  obtain ⟨η,hη,r,hr,hinj⟩:=moving_orbit_locally_injective (hYS a).2.2
  have hParam:∀ᶠ b:U in 𝓝 a,(b:ℂ)∈ball (a:ℂ) η:=
    continuous_subtype_val.continuousAt.tendsto.eventually (ball_mem_nhds _ hη)
  have hYN:∀ᶠ b in 𝓝 a,Y b∈closedBall (Y a) r:=
    hY.continuousAt.tendsto.eventually (closedBall_mem_nhds _ hr)
  have hZN:∀ᶠ b in 𝓝 a,Z b∈closedBall (Y a) r:=by
    rw [he]
    exact hZ.continuousAt.tendsto.eventually (closedBall_mem_nhds _ hr)
  filter_upwards [hEQ,hParam,hYN,hZN] with b hb hbP hbY hbZ
  exact hinj b hbP hbY hbZ hb

/-- The two genuine eventual-phase landing functions have a locally
constant equality relation on their whole allowed domain. -/
theorem actual_eventual_colanding_invariant_on_preconnected_domain {d m n:ℕ}
    {U:Set ℂ} {Y Z:U→ℂ} (hY:Continuous Y) (hZ:Continuous Z)
    (hYS:∀c:U,PeriodicPointOfPeriod d c (orbitPoint d c (Y c) m) n ∧
      1<‖cycleMultiplier d c (orbitPoint d c (Y c) m) n‖ ∧ cycleMultiplier d c (Y c) m≠0)
    (hZS:∀c:U,PeriodicPointOfPeriod d c (orbitPoint d c (Z c) m) n ∧
      1<‖cycleMultiplier d c (orbitPoint d c (Z c) m) n‖ ∧ cycleMultiplier d c (Z c) m≠0)
    {W:Set U} (hW:IsPreconnected W) {a b:U} (ha:a∈W) (hb:b∈W):
    Y a=Z a ↔ Y b=Z b:=by
  refine hW.induction₂ (fun a b=>Y a=Z a ↔ Y b=Z b) (fun a ha=>?_)
    (fun _ _ _ _ _ _ h h'=>h.trans h') (fun _ _ _ _ h=>h.symm) ha hb
  by_cases h:Y a=Z a
  · filter_upwards [nhdsWithin_le_nhds (preperiodic_endpoint_equality_locally_constant hY hZ hYS hZS h)] with b hb
    exact ⟨fun _=>hb,fun _=>h⟩
  · filter_upwards [nhdsWithin_le_nhds ((hY.continuousAt.ne_iff_eventually_ne hZ.continuousAt).1 h)] with b hb
    exact ⟨fun hh=>False.elim (h hh),fun hh=>False.elim (hb hh)⟩

/-- Complete actual eventual-periodic colanding invariance on a
finite-cut indistinguishable genuine pair. No premise on an entire
rational fiber. -/
theorem actual_eventual_lamination_of_indistinguishable {d m n:ℕ} (hd:2≤d) (hn:0<n)
    {u v:ℂ} (hu:u∈eventualPhaseSet d m n) (hv:v∈eventualPhaseSet d m n)
    {a b:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d)
    (hCut:Indistinguishable d a b):
    ActualColand d hd a u v↔ActualColand d hd b u v:=by
  let F:=eventualForbidden d hd m n
  let U:=motionDomain d hd m n
  let W:=connectedComponentIn Fᶜ a
  have hFa:a∉F:=eventualForbidden_avoids_repelling hd hn ha
  have hFb:b∉F:=eventualForbidden_avoids_repelling hd hn hb
  have haU:a∈U:=hFa
  have hbU:b∈U:=hFb
  have haW:a∈W:=mem_connectedComponentIn hFa
  have hbW:b∈W:=hCut F (eventualForbidden_closed hd hn) (eventualForbidden_finite_on_M hd hn) hFa hFb
  have hWU:W⊆U:=connectedComponentIn_subset _ _
  let V:Set U:=Subtype.val ⁻¹' W
  have hV:IsPreconnected V:=by
    rw [←Topology.IsInducing.subtypeVal.isPreconnected_image,Subtype.image_preimage_coe,inter_eq_right.mpr hWU]
    exact isPreconnected_connectedComponentIn
  obtain ⟨Y,hYc,hYS,hYL⟩:=exists_actual_eventual_landing_motion hd hn hu
  obtain ⟨Z,hZc,hZS,hZL⟩:=exists_actual_eventual_landing_motion hd hn hv
  have hEq(c:U)(hc:(c:ℂ)∈multibrotSet d):
      ActualColand d hd c u v↔Y c=Z c:=by
    constructor
    · rintro ⟨z,hU,hV⟩
      exact (tendsto_nhds_unique (hYL c hc) hU).trans (tendsto_nhds_unique hV (hZL c hc))
    · intro h
      exact ⟨Y c,hYL c hc,h.symm ▸ hZL c hc⟩
  rw [hEq ⟨a,haU⟩ ha.1,hEq ⟨b,hbU⟩ hb.1]
  exact actual_eventual_colanding_invariant_on_preconnected_domain hYc hZc hYS hZS hV haW hbW

/-- Genuine rational phases of unity. -/
def RationalPhase (u:ℂ):Prop:=∃q:ℕ,0<q∧u^q=1

/-- The actual rational landing relation of the particular polynomial.
Both phases are actual rational circle points. -/
def RationalLamination (d:ℕ) (hd:2≤d) (c:ℂ):Set (ℂ × ℂ):=
  {uv | RationalPhase uv.1 ∧ RationalPhase uv.2 ∧ ActualColand d hd c uv.1 uv.2}

theorem rational_phase_norm {u:ℂ} (h:RationalPhase u):‖u‖=1:=by
  obtain ⟨q,hq,hP⟩:=h
  have he:=congrArg norm hP
  rw [norm_pow,norm_one] at he
  apply (pow_left_inj₀ (norm_nonneg _) (zero_le_one : (0:ℝ)≤1) hq.ne').mp
  simpa using he

theorem eventualPhaseSet_period_mul {d m n:ℕ} {u:ℂ}
    (hu:u∈eventualPhaseSet d m n) (k:ℕ):
    u∈eventualPhaseSet d m (n*k):=by
  refine ⟨hu.1,?_⟩
  have h:IsPeriodicPt (fun z:ℂ=>z^d) n (u^(d^m)):=by
    change (fun z:ℂ=>z^d)^[n] (u^(d^m))=u^(d^m)
    rw [iterate_phase_power,hu.2]
  have he:=h.mul_const k
  change (fun z:ℂ=>z^d)^[n*k] (u^(d^m))=u^(d^m) at he
  simpa only [iterate_phase_power] using he

/-- Actual full rational lamination is invariant for the genuine
repelling infinite-orbit pair supplied by any hypothetical
local-connectivity failure. -/
theorem actual_rational_lamination_eq_of_indistinguishable {d:ℕ} (hd:2≤d)
    {a b:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d)
    (hCut:Indistinguishable d a b):
    RationalLamination d hd a=RationalLamination d hd b:=by
  ext uv
  let u:=uv.1
  let v:=uv.2
  change (RationalPhase u∧RationalPhase v∧ActualColand d hd a u v)↔
    (RationalPhase u∧RationalPhase v∧ActualColand d hd b u v)
  by_cases hu:RationalPhase u
  swap
  · simp [hu]
  by_cases hv:RationalPhase v
  swap
  · simp [hv]
  have hu0:=hu
  have hv0:=hv
  obtain ⟨q,hq,hqP⟩:=hu
  obtain ⟨q',hq',hqP'⟩:=hv
  obtain ⟨m,n,hn,hP⟩:=root_of_unity_eventually_periodic d hq hqP
  obtain ⟨m',n',hn',hP'⟩:=root_of_unity_eventually_periodic d hq' hqP'
  let M:=max m m'
  let N:=n*n'
  have hN:0<N:=Nat.mul_pos hn hn'
  have hU0:u∈eventualPhaseSet d M n:=eventualPhaseSet_of_early_periodicity (le_max_left _ _) (rational_phase_norm hu0) hP
  have hV0:v∈eventualPhaseSet d M n':=eventualPhaseSet_of_early_periodicity (le_max_right _ _) (rational_phase_norm hv0) hP'
  have hU:u∈eventualPhaseSet d M N:=eventualPhaseSet_period_mul hU0 n'
  have hV:v∈eventualPhaseSet d M N:=by
    dsimp [N]
    rw [Nat.mul_comm]
    exact eventualPhaseSet_period_mul hV0 n
  simpa only [hu0,hv0,true_and] using actual_eventual_lamination_of_indistinguishable hd hN hU hV ha hb hCut

/-- Entire actual all-degree MLC reduces to pairwise actual rational
combinatorial rigidity of repelling infinite-orbit parameters. In
particular neither entire-fiber classification nor a separate proof
at irrational-neutral points remains a premise. -/
theorem actual_multibrot_lc_of_repelling_rational_lamination_rigidity {d:ℕ} (hd:2≤d)
    (h:∀a b:ℂ,a∈RepellingInfinite d→b∈RepellingInfinite d→
      RationalLamination d hd a=RationalLamination d hd b→a=b):
    LocallyConnectedSpace (multibrotSet d):=
  actual_multibrot_lc_of_repelling_finite_cut_separation hd fun a b ha hb hCut=>
    h a b ha hb (actual_rational_lamination_eq_of_indistinguishable hd ha hb hCut)

end GeneralMultibrot.ActualFiniteCutRationalLamination

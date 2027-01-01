/-
Actual finite-cut equivalent repelling parameters have identical
periodic ray landing relations. The excluded set is built from actual
escaping parameter rays and the finite multiplier-one return locus,
so continuity across connected parameter sets of arbitrary Fatou type
is not assumed. This is stronger than applying a motion theorem only
when an entire fiber consists of repelling parameters.
-/
module
public import GeneralMultibrot.ActualRepellingPairFiniteCutReduction
public import GeneralMultibrot.ActualRepellingColandingLocus

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualRepellingColandingLocus GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ParameterRaysCore
namespace GeneralMultibrot.ActualFiniteCutPeriodicLamination
set_option maxHeartbeats 2500000

/-- The finite physical slit and parabolic locus for a true pair of
periodic angle phases. Its intersection with M is finite. -/
def forbiddenPeriodicPhaseSet (d:ℕ) (hd:2≤d) (n:ℕ) (u:ℂ):Set ℂ:=
  parabolicReturnParameters d n ∪ ⋃i:Fin n,closure
    (phaseParameters d (fun p=>globalPhi d hd p.1 p.2) (u^(d^i.val)))

theorem forbiddenPeriodicPhaseSet_closed {d n:ℕ} (hd:2≤d) (hn:0<n) (u:ℂ):
    IsClosed (forbiddenPeriodicPhaseSet d hd n u):=
  (parabolicReturnParameters_finite hd hn).isClosed.union (isClosed_iUnion_of_finite fun _=>isClosed_closure)

theorem forbiddenPeriodicPhaseSet_on_M {d n:ℕ} (hd:2≤d) (hn:0<n)
    (E:ExteriorData d) (hE:∀c,E.chart c=parameterPhi d hd c) {u:ℂ}
    (hu:‖u‖=1) (hpu:u^(d^n)=u):
    multibrotSet d∩forbiddenPeriodicPhaseSet d hd n u⊆parabolicReturnParameters d n:=by
  intro c hc
  rcases hc.2 with hp|hR
  · exact hp
  · obtain ⟨i,hi⟩:=mem_iUnion.mp hR
    have hNorm:‖u^(d^i.val)‖=1:=by simp [norm_pow,hu]
    have hPer:(u^(d^i.val))^(d^n)=u^(d^i.val):=by rw [←pow_mul,mul_comm,pow_mul,hpu]
    rcases phase_closure_subset_phase_or_parabolic hd E hE hNorm hn hPer hi with hi'|hi'
    · exact False.elim (hi'.1 hc.1)
    · exact hi'

theorem forbiddenPeriodicPhaseSet_avoids_repelling {d n:ℕ} (hd:2≤d) (hn:0<n)
    (E:ExteriorData d) (hE:∀c,E.chart c=parameterPhi d hd c) {u:ℂ}
    (hu:‖u‖=1) (hpu:u^(d^n)=u) {c:ℂ} (hc:c∈RepellingInfinite d):
    c∉forbiddenPeriodicPhaseSet d hd n u:=by
  intro h
  obtain ⟨z,hz,hμ⟩:=forbiddenPeriodicPhaseSet_on_M hd hn E hE hu hpu ⟨hc.1,h⟩
  have hR:=hc.2.1 z n hz
  rw [hμ,norm_one] at hR
  exact (lt_irrefl 1) hR

theorem landingDomain_of_avoids_forbiddenPeriodicPhaseSet {d n:ℕ} (hd:2≤d) (hn:0<n)
    {u c:ℂ} (hpu:u^(d^n)=u) (hc:c∉forbiddenPeriodicPhaseSet d hd n u):
    c∈LandingDomain d (fun p=>globalPhi d hd p.1 p.2) u n:=by
  refine ⟨?_,fun h=>hc (Or.inl h)⟩
  intro i hi
  rw [periodic_phase_mod hd hpu i] at hi
  exact hc (Or.inr (mem_iUnion.mpr ⟨⟨i%n,Nat.mod_lt _ hn⟩,subset_closure hi⟩))

/-- On the genuine common finite-cut class, true periodic repelling
co-landing is invariant. The proof uses a connected component of the
actual plane with finite physical slits, not a possibly disconnected
repelling subset of the parameter fiber. -/
theorem actual_periodic_colanding_locus_invariant {d n:ℕ} (hd:2≤d) (hn:0<n)
    (E:ExteriorData d) (hE:∀c,E.chart c=parameterPhi d hd c) {u v:ℂ}
    (hu:‖u‖=1) (hv:‖v‖=1) (hpu:u^(d^n)=u) (hpv:v^(d^n)=v)
    {a b:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d)
    (hCut:Indistinguishable d a b) :
    a∈repellingColandingLocus d hd n u v→b∈repellingColandingLocus d hd n u v:=by
  intro haL
  let F:=forbiddenPeriodicPhaseSet d hd n u∪forbiddenPeriodicPhaseSet d hd n v
  have hF:IsClosed F:=(forbiddenPeriodicPhaseSet_closed hd hn u).union (forbiddenPeriodicPhaseSet_closed hd hn v)
  have hFfin:(multibrotSet d∩F).Finite:=(parabolicReturnParameters_finite hd hn).subset (by
    intro c hc
    rcases hc.2 with h|h
    · exact forbiddenPeriodicPhaseSet_on_M hd hn E hE hu hpu ⟨hc.1,h⟩
    · exact forbiddenPeriodicPhaseSet_on_M hd hn E hE hv hpv ⟨hc.1,h⟩)
  have hAvoid(c:ℂ)(hc:c∈RepellingInfinite d):c∉F:=by
    rintro (h|h)
    · exact forbiddenPeriodicPhaseSet_avoids_repelling hd hn E hE hu hpu hc h
    · exact forbiddenPeriodicPhaseSet_avoids_repelling hd hn E hE hv hpv hc h
  let W:=connectedComponentIn Fᶜ a
  have haW:a∈W:=mem_connectedComponentIn (hAvoid a ha)
  have hbW:b∈W:=hCut F hF hFfin (hAvoid a ha) (hAvoid b hb)
  have hWdomain:W⊆LandingDomain d (fun p=>globalPhi d hd p.1 p.2) u n∩
      LandingDomain d (fun p=>globalPhi d hd p.1 p.2) v n:=by
    intro c hc
    have hF':c∉F:=connectedComponentIn_subset _ _ hc
    exact ⟨landingDomain_of_avoids_forbiddenPeriodicPhaseSet hd hn hpu (fun h=>hF' (Or.inl h)),
      landingDomain_of_avoids_forbiddenPeriodicPhaseSet hd hn hpv (fun h=>hF' (Or.inr h))⟩
  let S:=repellingColandingLocus d hd n u v
  obtain ⟨hSo,hSc⟩:=actual_repellingColanding_open_relative_closed hd E hE hu hv hn hpu hpv
  have hCov:W⊆S∪(closure S)ᶜ:=by
    intro c hc
    by_cases h:c∈closure S
    · exact Or.inl (hSc ⟨h,hWdomain hc⟩)
    · exact Or.inr h
  have hDis:W∩(S∩(closure S)ᶜ)=∅:=by
    rw [eq_empty_iff_forall_notMem]
    rintro c ⟨_,h,h'⟩
    exact h' (subset_closure h)
  have hW:IsPreconnected W:=isPreconnected_connectedComponentIn
  rcases (isPreconnected_iff_subset_of_disjoint.mp hW) S (closure S)ᶜ hSo isClosed_closure.isOpen_compl hCov hDis with h|h
  · exact h hbW
  · exact False.elim ((h haW) (subset_closure haL))

/-- Concrete actual periodic lamination relation for two genuine
external phases. -/
def ActualColand (d:ℕ) (hd:2≤d) (c u v:ℂ):Prop:=
  ∃z:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 z)∧
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c v) (𝓝[>] 0) (𝓝 z)

theorem unbroken_periodic_ray_eq_connected {d n:ℕ} (hd:2≤d) {c:ℂ}
    (hc:c∈multibrotSet d) (u:ℂ):
    actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u n=
      rayPt (fun p=>globalChi d hd p.1 p.2) c u:=by
  classical
  funext t
  rw [actualPeriodicRay,dite_eq_left hc]

/-- Every two distinct actual repelling infinite-orbit parameters
indistinguishable by finite cuts have exactly the same periodic ray
equivalence, for every true common positive angular period. -/
theorem actual_periodic_lamination_of_indistinguishable {d n:ℕ} (hd:2≤d) (hn:0<n)
    (E:ExteriorData d) (hE:∀c,E.chart c=parameterPhi d hd c) {u v:ℂ}
    (hu:‖u‖=1) (hv:‖v‖=1) (hpu:u^(d^n)=u) (hpv:v^(d^n)=v)
    {a b:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d)
    (hCut:Indistinguishable d a b):
    ActualColand d hd a u v ↔ ActualColand d hd b u v:=by
  have hRel(c:ℂ)(hc:c∈RepellingInfinite d):
      ActualColand d hd c u v↔c∈repellingColandingLocus d hd n u v:=by
    constructor
    · rintro ⟨z,huL,hvL⟩
      have h:=image_ray_lands hd (globalChart d hd) hc.1 hu n huL
      rw [hpu] at h
      have hfix:orbitPoint d c z n=z:=tendsto_nhds_unique h huL
      exact ⟨landingDomain_of_avoids_forbiddenPeriodicPhaseSet hd hn hpu
        (forbiddenPeriodicPhaseSet_avoids_repelling hd hn E hE hu hpu hc),
        landingDomain_of_avoids_forbiddenPeriodicPhaseSet hd hn hpv
        (forbiddenPeriodicPhaseSet_avoids_repelling hd hn E hE hv hpv hc),
        z,⟨hn,hfix⟩,hc.2.1 z n ⟨hn,hfix⟩,
        by rwa [unbroken_periodic_ray_eq_connected hd hc.1 u],
        by rwa [unbroken_periodic_ray_eq_connected hd hc.1 v]⟩
    · rintro ⟨_,_,z,_,_,huL,hvL⟩
      rw [unbroken_periodic_ray_eq_connected hd hc.1 u] at huL
      rw [unbroken_periodic_ray_eq_connected hd hc.1 v] at hvL
      exact ⟨z,huL,hvL⟩
  rw [hRel a ha,hRel b hb]
  exact ⟨actual_periodic_colanding_locus_invariant hd hn E hE hu hv hpu hpv ha hb hCut,
    actual_periodic_colanding_locus_invariant hd hn E hE hu hv hpu hpv hb ha (indistinguishable_symm hCut)⟩

end GeneralMultibrot.ActualFiniteCutPeriodicLamination

/- All uses of local connectivity and
hyperbolic-component maximality are explicit. The latter is discharged
by the separately proved interior-component theorem, not an axiom. -/
module
public import GeneralMultibrot.PrimitiveRegulatedTopology
public import GeneralMultibrot.HyperbolicBoundaryJordan
public import GeneralMultibrot.ActualParameterCensus
public import GeneralMultibrot.Fullness

@[expose] public section
noncomputable section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.PrimitiveRegulatedCore
open GeneralMultibrot.PrimitiveRegulatedTopology
open GeneralMultibrot.ActualParameterCensus
open GeneralMultibrot.NonrepellingClosure

namespace GeneralMultibrot.DensityContactCountable

/-- A Jordan interior component of a locally connected full compact
planar set has at most one common closure point with any other
component of the interior. Only the selected component needs a
closed-disk chart; the other component need not be Jordan. -/
theorem closure_comp_contact_subsingleton {K U H : Set ℂ}
    (hK : IsCompact K) (hLC : LocallyConnectedSpace K)
    (hFull : IsPreconnected Kᶜ)
    (hU : Comp K U) (hH : Comp K H) (hne : U ≠ H)
    {g : ℂ → ℂ} (hgc : ContinuousOn g (closedBall 0 1))
    (hgi : InjOn g (closedBall 0 1))
    (hgH : g '' ball 0 1 = H) (hcl : g '' closedBall 0 1 = closure H) :
    (closure U ∩ closure H).Subsingleton := by
  obtain ⟨w, hw⟩ := hU.nonempty
  have hSub : U ⊆ K \ closure H := fun x hx =>
    ⟨hU.sub hx, fun hxH => disjoint_left.1 (hU.disj hH hne) hx hxH⟩
  have hSubComp : U ⊆ connectedComponentIn (K \ closure H) w :=
    hU.conn.subset_connectedComponentIn hw hSub
  have hOne :=
    GeneralMultibrot.PrimitiveRegulatedTopology.one
      GeneralMultibrot.PrimitiveRegulatedTopology.jordanFact
      GeneralMultibrot.PrimitivePathArcs.arcFact
      hK (LC.of_space hLC) hFull hH hgc hgi hgH hcl (w := w)
  apply hOne.anti
  intro x hx
  exact ⟨closure_mono hSubComp hx.1, hx.2⟩

/-- The existing global multiplier chart extends to a continuous
injective closed-disk chart whose open-disk image is the same genuine
hyperbolic component. -/
theorem hyperbolicComponent_closedDisk_chart {d : ℕ}
    (hd : 2 ≤ d) {a : ℂ} (ha : a ∈ hyperbolicLocus d) :
    ∃ g : ℂ → ℂ, ContinuousOn g (closedBall 0 1) ∧
      InjOn g (closedBall 0 1) ∧
      g '' ball 0 1 = connectedComponentIn (hyperbolicLocus d) a ∧
      g '' closedBall 0 1 = closure (connectedComponentIn (hyperbolicLocus d) a) := by
  have haUnion : a ∈ ⋃ p, attractingPeriodLocus d p := by
    rwa [← hyperbolicLocus_eq_iUnion]
  obtain ⟨p, hp⟩ := mem_iUnion.1 haUnion
  obtain ⟨A⟩ := hyperbolicComponent_biholomorphic_multiplier_chart hd hp
  obtain ⟨g, hg, hEq, hgi, hcl, _, _⟩ :=
    A.continuous_injective_closedDisk_extension hd hp
  have hBall : g '' ball 0 1 = connectedComponentIn (hyperbolicLocus d) a := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hEq hz]
      exact A.ψ_maps hz
    · intro hx
      exact ⟨A.χ x, A.χ_maps hx, (hEq (A.χ_maps hx)).trans (A.right_inverse hx)⟩
  exact ⟨g, hg, hgi, hBall, hcl⟩

/-- A center has a repeated critical orbit, so the existing countability
of repeating-critical parameters suffices to index all hyperbolic
components. -/
theorem center_mem_repeatingCriticalExceptional {d p : ℕ} {a : ℂ}
    (ha : IsCenter d a p) : a ∈ repeatingCriticalExceptional d := by
  change ¬ Injective (criticalOrbit d a)
  intro hInj
  have he : criticalOrbit d a p = 0 := ha.periodic.2
  have hp : p = 0 := hInj (he.trans (criticalOrbit_zero d a).symm)
  exact ha.1.ne' hp

/-- Countable contact locus of a nonhyperbolic interior component with
the closure union of genuine hyperbolic components. The hypothesis hComp
is the interior-component theorem (proved separately using normal
families), not a density or rigidity assumption. -/
theorem hyperbolicClosure_contacts_countable {d : ℕ}
    (hd : 2 ≤ d) (hLC : LocallyConnectedSpace (multibrotSet d))
    {u : ℂ} (hu : u ∈ interior (multibrotSet d))
    (hNo : u ∉ hyperbolicLocus d)
    (hComp : ∀ a ∈ hyperbolicLocus d,
      Comp (multibrotSet d) (connectedComponentIn (hyperbolicLocus d) a)) :
    {x : ℂ | x ∈ closure (connectedComponentIn (interior (multibrotSet d)) u) ∧
      ∃ a ∈ hyperbolicLocus d,
        x ∈ closure (connectedComponentIn (hyperbolicLocus d) a)}.Countable := by
  classical
  let K := multibrotSet d
  let U := connectedComponentIn (interior K) u
  let S := repeatingCriticalExceptional d ∩ hyperbolicLocus d
  have hU : Comp K U := ⟨u, hu, rfl⟩
  have huU : u ∈ U := mem_connectedComponentIn hu
  have hS : S.Countable :=
    (repeatingCriticalExceptional_countable hd).mono inter_subset_left
  have hEach : ∀ a ∈ S,
      (closure U ∩ closure (connectedComponentIn (hyperbolicLocus d) a)).Countable := by
    intro a ha
    have haH : a ∈ hyperbolicLocus d := ha.2
    have hH : Comp K (connectedComponentIn (hyperbolicLocus d) a) := hComp a haH
    have hne : U ≠ connectedComponentIn (hyperbolicLocus d) a := by
      intro he
      have huH : u ∈ connectedComponentIn (hyperbolicLocus d) a := by
        rw [← he]
        exact huU
      exact hNo (connectedComponentIn_subset _ _ huH)
    obtain ⟨g, hgc, hgi, hgH, hcl⟩ := hyperbolicComponent_closedDisk_chart hd haH
    exact (closure_comp_contact_subsingleton
      (isCompact_multibrotSet_of_two_le hd) hLC
      (multibrotSet_compl_connected hd).isPreconnected
      hU hH hne hgc hgi hgH hcl).countable
  have hAll : (⋃ a ∈ S,
      closure U ∩ closure (connectedComponentIn (hyperbolicLocus d) a)).Countable :=
    hS.biUnion hEach
  apply hAll.mono
  rintro x ⟨hxU, a, ha, hxa⟩
  obtain ⟨p, t, ht, hCenter⟩ := hyperbolicComponent_contains_center hd ha
  have htH : t ∈ hyperbolicLocus d := connectedComponentIn_subset _ _ ht
  have htS : t ∈ S := ⟨center_mem_repeatingCriticalExceptional hCenter, htH⟩
  have he : connectedComponentIn (hyperbolicLocus d) a =
      connectedComponentIn (hyperbolicLocus d) t := connectedComponentIn_eq ht
  have hxt : x ∈ closure (connectedComponentIn (hyperbolicLocus d) t) := by
    rw [← he]
    exact hxa
  exact mem_iUnion₂.2 ⟨t, htS, hxU, hxt⟩

/-- Every point on that closure carrying any nonrepelling finite cycle
belongs to the countable contact locus, by the already formalized
nonrepelling-cycle characterization of hyperbolic component closures. -/
theorem nonrepellingClosure_contacts_countable {d : ℕ}
    (hd : 2 ≤ d) (hLC : LocallyConnectedSpace (multibrotSet d))
    {u : ℂ} (hu : u ∈ interior (multibrotSet d))
    (hNo : u ∉ hyperbolicLocus d)
    (hComp : ∀ a ∈ hyperbolicLocus d,
      Comp (multibrotSet d) (connectedComponentIn (hyperbolicLocus d) a)) :
    {x : ℂ | x ∈ closure (connectedComponentIn (interior (multibrotSet d)) u) ∧
      ∃ p z, PeriodicPointOfPeriod d x z p ∧ ‖cycleMultiplier d x z p‖ ≤ 1}.Countable := by
  refine (hyperbolicClosure_contacts_countable hd hLC hu hNo hComp).mono ?_
  rintro x ⟨hx, hCycle⟩
  exact ⟨hx, (nonrepelling_iff_in_hyperbolic_closure hd).1 hCycle⟩

end GeneralMultibrot.DensityContactCountable

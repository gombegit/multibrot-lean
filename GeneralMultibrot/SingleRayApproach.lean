/- Complement of the actual single parameter ray has preconnected
approach at its endpoint; this is stronger than plane nonseparation. -/
module
public import GeneralMultibrot.PeriodicLandingMonodromy
public import GeneralMultibrot.ActualDynamicalSectorSeparation
public import GeneralMultibrot.PlanarTopologyFacts
public import GeneralMultibrot.TauCeti.Topology.ClusterSet
public import GeneralMultibrot.TauCeti.Analysis.Complex.PlaneSeparation.Basic

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function TauCeti
open GeneralMultibrot.PrimitiveExteriorSeparation GeneralMultibrot.PlanarTopologyFacts
open GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ParameterRaysCore

namespace GeneralMultibrot.SingleRayApproach
set_option maxHeartbeats 1000000

/-- The complement of a finite embedded arc has preconnected local
approach at its initial endpoint. Janiszewski combines the nonseparating
arc and a small circle plus compact terminal subarc. -/
theorem simple_arc_endpoint_approach {γ : ℝ→ℂ} {H : ℝ} (hH : 0<H)
    (hγ : Continuous γ) (hInj : InjOn γ (Icc 0 H)) :
    IsPreconnectedApproachAt (γ '' Icc 0 H)ᶜ (γ 0) := by
  let a := γ 0
  let S := γ '' Icc 0 H
  have hSc : IsCompact S := isCompact_Icc.image hγ
  have hSpre : IsPreconnected Sᶜ := simple_arc_full _ _ _ hH.le hγ.continuousOn hInj
  apply isPreconnectedApproachAt_of_forall_exists_isPreconnected_superset
  intro ε hε
  obtain ⟨η,hη,hηmap⟩ := Metric.eventually_nhds_iff_ball.1
    (hγ.continuousAt.tendsto.eventually (ball_mem_nhds a hε))
  let τ := min H η/2
  have hτ : 0<τ := half_pos (lt_min hH hη)
  have hτH : τ≤H := (half_le_self (le_of_lt (lt_min hH hη))).trans (min_le_left _ _)
  have hτη : τ<η := (half_lt_self (lt_min hH hη)).trans_le (min_le_right _ _)
  let L := γ '' Icc τ H
  have hLc : IsCompact L := isCompact_Icc.image hγ
  have hLpre : IsPreconnected L := isPreconnected_Icc.image _ hγ.continuousOn
  have hLS : L⊆S := image_mono (Icc_subset_Icc hτ.le le_rfl)
  have haL : a∉L := by
    rintro ⟨t,ht,he⟩
    have htS : t∈Icc 0 H := ⟨hτ.le.trans ht.1,ht.2⟩
    have ht0 := hInj htS ⟨le_rfl,hH.le⟩ he
    linarith [ht.1]
  obtain ⟨δ,hδ,hδL⟩ := Metric.isOpen_iff.mp hLc.isClosed.isOpen_compl a haL
  let ρ := min δ ε
  have hρ : 0<ρ := lt_min hδ hε
  have hρδ : ρ≤δ := min_le_left _ _
  have hρε : ρ≤ε := min_le_right _ _
  let T := sphere a ε∪L
  have hST : S∩T=L := by
    apply subset_antisymm
    · rintro z ⟨⟨t,ht,rfl⟩,htS|htL⟩
      · by_cases hτt : τ≤t
        · exact ⟨t,⟨hτt,ht.2⟩,rfl⟩
        · have htη : t∈ball (0:ℝ) η := by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]; linarith
          have hz := hηmap t htη
          exact False.elim ((ne_of_lt (mem_ball.mp hz)) (mem_sphere.mp htS))
      · exact htL
    · exact fun z hz=>⟨hLS hz,Or.inr hz⟩
  refine ⟨ρ,hρ,?_⟩
  rcases (Sᶜ∩ball a ρ).eq_empty_or_nonempty with he|⟨x,hxS,hxρ⟩
  · exact ⟨∅,empty_subset _,isPreconnected_empty,he.subset⟩
  let W := connectedComponentIn (S∪T)ᶜ x
  have hW : W⊆Sᶜ∩ball a ε := by
    refine subset_inter (fun z hz h=>connectedComponentIn_subset _ _ hz (Or.inl h)) ?_
    exact connectedComponentIn_subset_of_frontier_subset (ball_subset_ball hρε hxρ)
      (fun z hz=>Or.inr (Or.inl (by rwa [frontier_ball _ hε.ne'] at hz)))
  refine ⟨W,hW,isPreconnected_connectedComponentIn,?_⟩
  rintro y ⟨hyS,hyρ⟩
  have hSepS : y∈connectedComponentIn Sᶜ x :=
    hSpre.subset_connectedComponentIn hxS subset_rfl hyS
  have hSepT : y∈connectedComponentIn Tᶜ x := by
    refine (convex_ball a ρ).isPreconnected.subset_connectedComponentIn hxρ ?_ hyρ
    rintro z hz (hs|hl)
    · exact (ne_of_lt (mem_ball.mp (ball_subset_ball hρε hz))) (mem_sphere.mp hs)
    · exact hδL (ball_subset_ball hρδ hz) hl
  exact TauCeti.janiszewski hSc.isClosed (isClosed_sphere.union hLc.isClosed)
    hSc.isBounded (isBounded_sphere.union hLc.isBounded) (hST ▸ hLpre) hSepS hSepT

/-- Actual slit complement at a landed parameter ray. Positive Green
height excludes the entire remote tail, so the compact arc endpoint
argument applies to the full unbounded ray. -/
theorem single_parameter_ray_approach {d : ℕ} (hd : 2≤d) (E : ExteriorData d)
    {u c : ℂ} (hu : ‖u‖=1) (hland : Tendsto (rayPt E u) (𝓝[>] 0) (𝓝 c)) :
    IsPreconnectedApproachAt (closedRay E u c)ᶜ c := by
  let γ := extendLanding (rayPt E u) c
  have hγ : Continuous γ := continuous_extendLanding (continuousOn_rayPt hd E hu) hland
  have hc : c∈multibrotSet d := ray_landing_mem hd E hu hland
  have hγ0 : γ 0=c := by simp [γ,extendLanding]
  have hγG (t : ℝ) (ht : 0≤t) : greenPotential d (γ t) 0=t := by
    rcases ht.eq_or_lt with h|h
    · subst t
      rw [hγ0,(greenPotential_zero_iff_mem hd).2 hc]
    · rw [show γ t=rayPt E u t from if_pos h,rayPt_green hd E hu h]
  have hInj : InjOn γ (Icc (0:ℝ) 1) := by
    intro t ht s hs he
    have h := congrArg (fun z=>greenPotential d z 0) he
    rwa [hγG t ht.1,hγG s hs.1] at h
  let S := γ '' Icc (0:ℝ) 1
  have hA := simple_arc_endpoint_approach one_pos hγ hInj
  rw [hγ0] at hA
  have hSub : S⊆closedRay E u c := by
    rintro _ ⟨t,ht,rfl⟩
    rcases ht.1.eq_or_lt with h|h
    · subst t; exact Or.inl hγ0
    · exact Or.inr ⟨t,h,by simp [γ,extendLanding,h]⟩
  have hNear : ∀ᶠ z in 𝓝 c,greenPotential d z 0<1 := by
    exact (continuous_parameterPotential d hd).continuousAt.tendsto.eventually
      (Iio_mem_nhds (by rw [(greenPotential_zero_iff_mem hd).2 hc];norm_num))
  rw [isPreconnectedApproachAt_def] at hA ⊢
  intro s hs
  let s' := s∩{z : ℂ|greenPotential d z 0<1}
  have hs' : s'∈𝓝 c := inter_mem hs hNear
  obtain ⟨t,ht,htS,hpre⟩ := hA _ hs'
  have he : (closedRay E u c)ᶜ∩t=Sᶜ∩t := by
    ext z
    constructor
    · rintro ⟨hz,htz⟩; exact ⟨fun he=>hz (hSub he),htz⟩
    · rintro ⟨hz,htz⟩
      refine ⟨?_,htz⟩
      rintro (hc'|⟨r,hr,rfl⟩)
      · apply hz
        exact ⟨0,by norm_num,hγ0.trans hc'.symm⟩
      · have hp := (htS htz).2
        change greenPotential d (rayPt E u r) 0<1 at hp
        rw [rayPt_green hd E hu hr] at hp
        exact hz ⟨r,⟨hr.le,hp.le⟩,by simp [γ,extendLanding,show 0<r from hr]⟩
  exact ⟨t,ht,htS.trans inter_subset_left,he ▸ hpre⟩

end GeneralMultibrot.SingleRayApproach

/-
Private general-degree Multibrot.
Exact ordinary circular marking of a genuine landed physical arc, and
exclusion of a distinct landed vertical arc from the fan attachment
mark. The trace is the whole closed physical arc minus the old hole;
not merely one selected radial approach.
-/
module
public import GeneralMultibrot.CanonicalAccessInverseUniqueness

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)

/-- A compact physical approach arc which meets the old continuum only
at its initial point has a genuine common circular coordinate for all
its approaches. -/
theorem actual_landed_arc_direction {K : Set ℂ} {φ θ : ℂ→ℂ} (E : ExteriorPair K φ θ)
    (hK : IsCompact K) {γ : ℝ→ℂ} (hγ : Continuous γ)
    (hp : γ 0∈K) (hγout : ∀ t∈Ioc 0 1,γ t∈Kᶜ) :
    ∃ q : ℂ,‖q‖=1 ∧ Tendsto (θ∘γ) (𝓝[>] 0) (𝓝 q) ∧
      ∀ w∈closure (θ '' (γ '' Ioc 0 1)),‖w‖=1→w=q := by
  let B := γ '' Ioc 0 1
  have hBK : B⊆Kᶜ := by rintro z ⟨t,ht,rfl⟩; exact hγout t ht
  have hBb : IsBounded B := ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).image hγ).isBounded.subset
    (image_mono Ioc_subset_Icc_self)
  have hBcl : closure B=γ '' Icc 0 1 := by
    apply Subset.antisymm
    · exact closure_minimal (image_mono Ioc_subset_Icc_self) (isCompact_Icc.image hγ).isClosed
    · rw [←closure_Ioc (by norm_num : (0:ℝ)≠1)]
      exact image_closure_subset_closure_image hγ
  have hpB : γ 0∈closure B := by rw [hBcl]; exact ⟨0,by norm_num,rfl⟩
  have hcontact : ∀ z∈closure B,z∈K→z=γ 0 := by
    intro z hz hzK
    rw [hBcl] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    by_cases he : t=0
    · rw [he]
    · exact False.elim (hγout t ⟨lt_of_le_of_ne ht.1 (Ne.symm he),ht.2⟩ hzK)
  have hApproach : TauCeti.IsPreconnectedApproachAt B (γ 0) := by
    apply TauCeti.isPreconnectedApproachAt_of_forall_exists_isPreconnected_superset
    intro ε hε
    obtain ⟨a,ha,hsmall⟩ := Metric.mem_nhds_iff.mp
      (hγ.continuousAt.tendsto.eventually (ball_mem_nhds (γ 0) hε))
    let s := min a 1/2
    have hs : 0<s := half_pos (lt_min ha one_pos)
    have hsa : s<a := (half_lt_self (lt_min ha one_pos)).trans_le (min_le_left _ _)
    have hs1 : s≤1 := (half_le_self (lt_min ha one_pos).le).trans (min_le_right _ _)
    let C := γ '' Ioc 0 s
    let D := γ '' Icc s 1
    have hDc : IsCompact D := isCompact_Icc.image hγ
    have hpD : γ 0∉D := by
      rintro ⟨t,ht,he⟩
      exact hγout t ⟨hs.trans_le ht.1,ht.2⟩ (he.symm ▸ hp)
    obtain ⟨δ,hδ,hδD⟩ := Metric.isOpen_iff.mp hDc.isClosed.isOpen_compl _ hpD
    refine ⟨δ,hδ,C,?_,isPreconnected_Ioc.image _ hγ.continuousOn,?_⟩
    · rintro z ⟨t,ht,rfl⟩
      exact ⟨⟨t,⟨ht.1,ht.2.trans hs1⟩,rfl⟩,hsmall
        (mem_ball.mpr (by rw [Real.dist_eq,sub_zero,abs_of_pos ht.1]; exact ht.2.trans_lt hsa))⟩
    · rintro z ⟨⟨t,ht,rfl⟩,hz⟩
      by_cases ht' : t≤s
      · exact ⟨t,⟨ht.1,ht'⟩,rfl⟩
      · exact False.elim (hδD hz ⟨t,⟨(lt_of_not_ge ht').le,ht.2⟩,rfl⟩)
  obtain ⟨q,hq,hl,hside⟩ := actual_bounded_sector_one_circular_attachment
    E hK hp hBb hBK hpB hcontact hApproach
  have hγB : Tendsto γ (𝓝[>] 0) (𝓝[B] (γ 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (gt_mem_nhds one_pos)] with t ht ht1
    exact ⟨t,⟨ht,ht1.le⟩,rfl⟩
  exact ⟨q,hq,hl.comp hγB,hside⟩

/-- Distinct physical landing points give distinct circular directions
for their genuine landed arcs. -/
theorem actual_landed_arcs_distinct_direction {K : Set ℂ} {φ θ : ℂ→ℂ}
    (E : ExteriorPair K φ θ) {γ η : ℝ→ℂ} (hγ : Continuous γ) (hη : Continuous η)
    (hγout : ∀ t∈Ioc 0 1,γ t∈Kᶜ) (hηout : ∀ t∈Ioc 0 1,η t∈Kᶜ)
    {q q' : ℂ} (hq : ‖q‖=1) (hq' : ‖q'‖=1)
    (hγq : Tendsto (θ∘γ) (𝓝[>] 0) (𝓝 q)) (hηq : Tendsto (θ∘η) (𝓝[>] 0) (𝓝 q'))
    (hne : γ 0≠η 0) (hK : IsCompact K) : q≠q' := by
  intro e
  subst q'
  let α : ℝ→ℂ := fun t=>θ (γ (min t 1))
  let β : ℝ→ℂ := fun t=>θ (η (min t 1))
  have hm : ∀ t>0,min t 1∈Ioc (0:ℝ) 1 := fun t ht=>⟨lt_min ht one_pos,min_le_right _ _⟩
  have hα : ContinuousOn α (Ioi 0) := E.theta_diff.continuousOn.comp
    (hγ.comp (continuous_id.min continuous_const)).continuousOn
    (fun t ht=>hγout _ (hm t ht))
  have hβ : ContinuousOn β (Ioi 0) := E.theta_diff.continuousOn.comp
    (hη.comp (continuous_id.min continuous_const)).continuousOn
    (fun t ht=>hηout _ (hm t ht))
  have hαout : ∀ t>0,α t∈exterior := fun t ht=>E.theta_maps (hγout _ (hm t ht))
  have hβout : ∀ t>0,β t∈exterior := fun t ht=>E.theta_maps (hηout _ (hm t ht))
  have heγ : (θ∘γ)=ᶠ[𝓝[>] (0:ℝ)] α := by
    filter_upwards [nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (gt_mem_nhds one_pos)] with t ht
    change θ (γ t)=θ (γ (min t 1)); rw [min_eq_left ht.le]
  have heη : (θ∘η)=ᶠ[𝓝[>] (0:ℝ)] β := by
    filter_upwards [nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (gt_mem_nhds one_pos)] with t ht
    change θ (η t)=θ (η (min t 1)); rw [min_eq_left ht.le]
  have heγφ : γ=ᶠ[𝓝[>] (0:ℝ)] (φ∘α) := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (gt_mem_nhds one_pos)] with t ht ht1
    change γ t=φ (θ (γ (min t 1)))
    rw [min_eq_left ht1.le,E.right _ (hγout t ⟨ht,ht1.le⟩)]
  have heηφ : η=ᶠ[𝓝[>] (0:ℝ)] (φ∘β) := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (gt_mem_nhds one_pos)] with t ht ht1
    change η t=φ (θ (η (min t 1)))
    rw [min_eq_left ht1.le,E.right _ (hηout t ⟨ht,ht1.le⟩)]
  exact hne (actual_inverse_landing_unique E hq hα hβ hαout hβout (hγq.congr' heγ) (hηq.congr' heη)
    ((hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heγφ)
    ((hη.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heηφ))

/-- Exact hqH input for fan-neighborhood construction, for a genuine
vertical arc landing away from the fan's cusp. The fan sector's two
actual cusp rays share its proved q: use either one, lying in closure B
and outside K away from its endpoint. -/
theorem distinct_vertical_trace_avoids_fan_mark {K B : Set ℂ} {φ θ : ℂ→ℂ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K) {γ η : ℝ→ℂ}
    (hγ : Continuous γ) (hη : Continuous η) (hp : γ 0∈K) (hr : η 0∈K)
    (hγout : ∀ t∈Ioc 0 1,γ t∈Kᶜ) (hηout : ∀ t∈Ioc 0 1,η t∈Kᶜ)
    (hγB : ∀ t∈Ioc 0 1,γ t∈closure B) (hBK : B⊆Kᶜ)
    (hne : γ 0≠η 0) {q : ℂ} (hq : ‖q‖=1)
    (hside : ∀ w∈closure (θ '' B),‖w‖=1→w=q) :
    q∉closure (θ '' ((η '' Icc 0 1)\K)) := by
  obtain ⟨q₁,h1,hγq,hγside⟩ := actual_landed_arc_direction E hK hγ hp hγout
  obtain ⟨q₂,h2,hηq,hηside⟩ := actual_landed_arc_direction E hK hη hr hηout
  have hγθ : θ '' (γ '' Ioc 0 1)⊆closure (θ '' B) := by
    rintro w ⟨z,⟨t,ht,rfl⟩,rfl⟩
    have hc : ContinuousAt θ (γ t) := E.theta_diff.continuousOn.continuousAt
      (hK.isClosed.isOpen_compl.mem_nhds (hγout t ht))
    exact mem_closure_image hc (hγB t ht)
  have hq₁ : q₁∈closure (θ '' (γ '' Ioc 0 1)) := by
    apply mem_closure_of_tendsto hγq
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (gt_mem_nhds one_pos)] with t ht ht1
    exact ⟨γ t,⟨t,⟨ht,ht1.le⟩,rfl⟩,rfl⟩
  have he : q₁=q := hside q₁ (closure_minimal hγθ isClosed_closure hq₁) h1
  have hqq : q≠q₂ := by
    rw [←he]
    exact actual_landed_arcs_distinct_direction E hγ hη hγout hηout h1 h2 hγq hηq hne hK
  intro h
  have heH : (η '' Icc 0 1)\K=η '' Ioc 0 1 := by
    ext z; constructor
    · rintro ⟨⟨t,ht,rfl⟩,hk⟩
      have hn : t≠0 := fun e=>hk (e.symm ▸ hr)
      exact ⟨t,⟨lt_of_le_of_ne ht.1 hn.symm,ht.2⟩,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t,⟨ht.1.le,ht.2⟩,rfl⟩,hηout t ht⟩
  rw [heH] at h
  exact hqq (hηside q h hq)

end GeneralMultibrot.CanonicalFullContinuum

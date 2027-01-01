/-
Private general-degree Multibrot.
A genuine bounded physical sector with sole point p of an old compact
continuum in its closure has exactly one circular attachment in the
ordinary exterior chart, once connected approach is known. Thus the
zero-angle side is established without any assumption on the remainder
of the continuum boundary.
-/
module
public import GeneralMultibrot.CanonicalActualAccessLimit

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum

/-- All limiting unit-circle coordinates of a bounded physical sector
with sole physical contact p equal its checked access coordinate q. -/
theorem circular_closure_of_bounded_landing_sector {K B : Set ℂ}
    {φ θ : ℂ→ℂ} (E : ExteriorPair K φ θ) {p q : ℂ}
    (hBb : IsBounded B) (hBK : B⊆Kᶜ)
    (hcontact : ∀ z∈closure B,z∈K→z=p)
    (hlim : Tendsto θ (𝓝[B] p) (𝓝 q)) :
    ∀ w∈closure (θ '' B),‖w‖=1→w=q := by
  intro w hw hwN
  by_contra hh
  let ε := dist w q/2
  have hε : 0<ε := half_pos (dist_pos.mpr hh)
  have he := hlim.eventually (ball_mem_nhds q hε)
  obtain ⟨δ,hδ,hδB⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
  let C : Set ℂ := closure B\ball p δ
  have hC : IsCompact C := hBb.isCompact_closure.inter_right isOpen_ball.isClosed_compl
  have hCK : C⊆Kᶜ := fun z hz hzk=>hz.2 (by rw [hcontact z hz.1 hzk]; exact mem_ball_self hδ)
  have hI : IsCompact (θ '' C) := hC.image_of_continuousOn (E.theta_diff.continuousOn.mono hCK)
  have hsub : θ '' B⊆ball q ε∪θ '' C := by
    rintro u ⟨z,hz,rfl⟩
    by_cases he : z∈ball p δ
    · exact Or.inl (mem_ball.mpr (hδB hz (mem_ball.mp he)))
    · exact Or.inr ⟨z,⟨subset_closure hz,he⟩,rfl⟩
  have hw' := closure_mono hsub hw
  rw [closure_union,hI.isClosed.closure_eq,closure_ball _ hε.ne'] at hw'
  rcases hw' with h|⟨z,hz,hzw⟩
  · have h' := mem_closedBall.mp h
    dsimp [ε] at h'
    linarith [dist_pos.mpr hh]
  · have e : 1<‖θ z‖ := E.theta_maps (hCK hz)
    rw [hzw,hwN] at e
    exact (lt_irrefl _) e

theorem actual_bounded_sector_one_circular_attachment {K B : Set ℂ}
    {φ θ : ℂ→ℂ} (E : ExteriorPair K φ θ) (hK : IsCompact K)
    {p : ℂ} (hp : p∈K) (hBb : IsBounded B) (hBK : B⊆Kᶜ)
    (hpB : p∈closure B) (hcontact : ∀ z∈closure B,z∈K→z=p)
    (hApproach : TauCeti.IsPreconnectedApproachAt B p) :
    ∃ q : ℂ,‖q‖=1 ∧ Tendsto θ (𝓝[B] p) (𝓝 q) ∧
      ∀ w∈closure (θ '' B),‖w‖=1→w=q := by
  obtain ⟨q,hq,hl⟩ := unique_direction_of_connected_approach E hK hp hBK hpB hApproach
  exact ⟨q,hq,hl,circular_closure_of_bounded_landing_sector E hBb hBK hcontact hl⟩

end GeneralMultibrot.CanonicalFullContinuum

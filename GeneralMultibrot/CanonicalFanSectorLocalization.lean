/-
Private general-degree Multibrot.
Uniform low-collar localization at a marked fan side, without LC. A
bounded genuine sector whose old ordinary chart has only one circular
boundary mark cannot approach any part of the periodic continuum
outside the preserved fan-neighborhood cap. We use compactness in the
ordinary chart, rather than asserting continuous extension everywhere.
-/
module
public import GeneralMultibrot.CanonicalFanAvoidingPhysical

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)

theorem marked_sector_low_into_fan_domain {K G A B U D : Set ℂ}
    {φ θ : ℂ→ℂ} (E : ExteriorPair K φ θ) {p q : ℂ} (hp : p∈K)
    (hBb : IsBounded B) (hBK : B⊆Kᶜ) (hBU : θ '' B⊆U)
    (hside : ∀ w∈closure U,‖w‖=1→w=q)
    (hD : IsOpen D) (hGD : G\{p}⊆D) {δ : ℝ} (hδ : 0<δ)
    (hcap : φ '' (ball q δ\closedBall (0:ℂ) 1)⊆D)
    (hA : A∩closure B⊆K∪G) :
    ∃ V : Set ℂ,IsOpen V ∧ A⊆V ∧ B∩V⊆D := by
  obtain ⟨R,hR⟩ := hBb.exists_norm_le
  obtain ⟨M,hM⟩ := E.theta_bdd (R+1)
  let C : Set ℂ := closedBall 0 M ∩ closure U ∩ (ball q δ)ᶜ ∩ {w | 1≤‖w‖}
  have hC : IsCompact C := (((isCompact_closedBall _ _).inter_right isClosed_closure).inter_right
    isOpen_ball.isClosed_compl).inter_right (isClosed_le continuous_const continuous_norm)
  have hCe : C⊆exterior := by
    intro w hw
    change 1<‖w‖
    have hn : 1≤‖w‖ := hw.2
    rcases hn.eq_or_lt with he|he
    · have hwq := hside w hw.1.1.2 he.symm
      exact False.elim (hw.1.2 (by rw [hwq]; exact mem_ball_self hδ))
    · exact he
  have hP : IsCompact (φ '' C) := hC.image_of_continuousOn (E.phi_diff.continuousOn.mono hCe)
  have hPC : B\D⊆φ '' C := by
    intro z hz
    have hzK := hBK hz.1
    have hEx : 1<‖θ z‖ := E.theta_maps hzK
    have ht : θ z∉ball q δ := fun he=>hz.2 (hcap
      ⟨θ z,⟨he,fun hx=>not_le_of_gt hEx (mem_closedBall_zero_iff.mp hx)⟩,E.right _ hzK⟩)
    refine ⟨θ z,⟨⟨⟨mem_closedBall_zero_iff.mpr (hM z hzK (by linarith [hR z hz.1])),
      subset_closure (hBU ⟨z,hz.1,rfl⟩)⟩,ht⟩,hEx.le⟩,E.right _ hzK⟩
  have hClP : closure (B\D)⊆φ '' C := closure_minimal hPC hP.isClosed
  have hClK : Disjoint (closure (B\D)) K := disjoint_left.mpr fun z hz hzk=>by
    obtain ⟨w,hw,rfl⟩ := hClP hz
    exact E.phi_maps (hCe hw) hzk
  have hClD : closure (B\D)⊆Dᶜ := closure_minimal (fun _ hz=>hz.2) hD.isClosed_compl
  have hClB : closure (B\D)⊆closure B := closure_mono sdiff_subset
  let V := (closure (B\D))ᶜ
  refine ⟨V,isClosed_closure.isOpen_compl,?_,?_⟩
  · intro z hz
    intro h
    rcases hA ⟨hz,hClB h⟩ with hzK|hzG
    · exact disjoint_left.mp hClK h hzK
    · by_cases he : z=p
      · exact disjoint_left.mp hClK h (he.symm ▸ hp)
      · exact hClD h (hGD ⟨hzG,he⟩)
  · intro z hz
    by_contra! he
    exact hz.2 (subset_closure ⟨hz.1,he⟩)

/-- Uniform physical approach along the marked side of an actual finer
island. In its ordinary exterior coordinates, all sufficiently low
points whose physical location is inside that side lie in the
avoidance domain. -/
theorem marked_sector_actual_low {K G A B U D : Set ℂ}
    {φ θ ψ ξ : ℂ→ℂ} (E : ExteriorPair K φ θ) (E' : ExteriorPair A ψ ξ)
    {p q : ℂ} (hp : p∈K) (hBb : IsBounded B) (hBK : B⊆Kᶜ)
    (hBU : θ '' B⊆U) (hside : ∀ w∈closure U,‖w‖=1→w=q)
    (hD : IsOpen D) (hGD : G\{p}⊆D) {δ : ℝ} (hδ : 0<δ)
    (hcap : φ '' (ball q δ\closedBall (0:ℂ) 1)⊆D)
    (hA : A∩closure B⊆K∪G) :
    ∃ ε>0,∀ w∈exterior, ‖w‖<Real.exp ε→ψ w∈B→ψ w∈D := by
  obtain ⟨V,hV,hAV,hBD⟩ := marked_sector_low_into_fan_domain E hp hBb hBK hBU hside hD hGD hδ hcap hA
  obtain ⟨ε,hε,hLow⟩ := E'.low hV hAV
  exact ⟨ε,hε,fun w hw hn hB=>hBD ⟨hB,hLow w hw hn⟩⟩

end GeneralMultibrot.CanonicalFullContinuum

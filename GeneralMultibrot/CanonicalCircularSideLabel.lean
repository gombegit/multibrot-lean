/-
Private general-degree Multibrot. Exact zero-angle side of a pair of
ordinary prime-end cuts meeting one point of the round ideal circle.
The other side is identified by one genuine exterior access to a distinct
point. This avoids a false assumption that a physical non-LC boundary
has a circle neighborhood or that an arbitrary access image extends.
-/
module
public import GeneralMultibrot.CanonicalFanComponent
public import GeneralMultibrot.TauCeti.Topology.JordanCurve.Separation

@[expose] public section
open Set Filter Topology Metric Complex Function
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum

/-- Any full sufficiently small exterior cap accumulates at its circular
boundary point. -/
lemma circle_point_closure_cap {A : Set ℂ} {w : ℂ} (hw : ‖w‖=1)
    {δ : ℝ} (hδ : 0<δ) (hA : ball w δ\closedBall (0:ℂ) 1⊆A) : w∈closure A := by
  have hwC : w∈closure (closedBall (0:ℂ) 1)ᶜ := by
    rw [closure_compl,interior_closedBall _ one_ne_zero]
    exact fun e=>(mem_ball_zero_iff.mp e).ne hw
  rw [mem_closure_iff_nhds]
  intro O hO
  have he := mem_closure_iff_nhds.mp hwC (O∩ball w δ) (inter_mem hO (ball_mem_nhds _ hδ))
  obtain ⟨x,hx,hx'⟩ := he
  exact ⟨x,hx.1,hA ⟨hx.2,hx'⟩⟩

/-- Closed circular attachment side. Suppose two disjoint actual open
sides of an exterior collar are separated by cuts all approaching the
circle only at p. If the second side has a genuine access to any distinct
point q of the circle, then the first side's entire circular closure is
contained in {p}. -/
theorem zero_angle_side {r : ℝ} (hr : 1<r) {p q : ℂ} (hp : ‖p‖=1)
    (hq : ‖q‖=1) (hpq : p≠q) {U V Cuts : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hdis : Disjoint U V)
    (cover : U∪V={z : ℂ|1<‖z‖ ∧ ‖z‖<r}\Cuts)
    (hCuts : ∀ z∈closure Cuts,‖z‖=1→z=p) (hqV : q∈closure V) :
    ∀ z∈closure U,‖z‖=1→z=p := by
  let J := sphere (0:ℂ) 1\{p}
  have hJp : IsPathConnected J := TauCeti.isPathConnected_sphere_sdiff_singleton
    (0:ℂ) (by norm_num : 0<(1:ℝ)) p
  have hJ : IsPreconnected J := hJp.isConnected.isPreconnected
  have hUout : U⊆(closedBall (0:ℂ) 1)ᶜ := fun z hz=>by
    have he : z∈U∪V := Or.inl hz
    rw [cover] at he
    exact fun e=>not_le_of_gt he.1.1 (mem_closedBall_zero_iff.mp e)
  have hVout : V⊆(closedBall (0:ℂ) 1)ᶜ := fun z hz=>by
    have he : z∈U∪V := Or.inr hz
    rw [cover] at he
    exact fun e=>not_le_of_gt he.1.1 (mem_closedBall_zero_iff.mp e)
  have hlocal : ∀ z∈J,(z∈closure U∨z∈closure V) ∧ ¬(z∈closure U ∧ z∈closure V) := by
    intro z hz
    have hzN := mem_sphere_zero_iff_norm.mp hz.1
    let O : Set ℂ := ball 0 r ∩ (closure Cuts)ᶜ
    have hO : IsOpen O := isOpen_ball.inter isClosed_closure.isOpen_compl
    have hzO : z∈O := ⟨mem_ball_zero_iff.mpr (hzN.symm ▸ hr),fun e=>hz.2 (hCuts z e hzN)⟩
    obtain ⟨A,hA,hAn,hAo,δ,hδ,hcap⟩ := circular_cap hO hzO hzN
    have hAs : A⊆U∪V := by
      rw [cover]
      intro w hw
      have e := hAo hw
      exact ⟨⟨lt_of_not_ge (fun h=>e.2 (mem_closedBall_zero_iff.mpr h)),mem_ball_zero_iff.mp e.1.1⟩,
        fun h=>e.1.2 (subset_closure h)⟩
    have hAz : z∈closure A := circle_point_closure_cap hzN hδ hcap
    have hcover : z∈closure U∪closure V := by rw [← closure_union]; exact closure_mono hAs hAz
    refine ⟨hcover,fun hh=>?_⟩
    obtain ⟨u,huδ,huU⟩ := mem_closure_iff_nhds.mp hh.1 (ball z δ) (ball_mem_nhds _ hδ)
    obtain ⟨v,hvδ,hvV⟩ := mem_closure_iff_nhds.mp hh.2 (ball z δ) (ball_mem_nhds _ hδ)
    have huA := hcap ⟨huδ,hUout huU⟩
    have hvA := hcap ⟨hvδ,hVout hvV⟩
    have hAU := hA.subset_left_of_subset_union hU hV hdis hAs ⟨u,huA,huU⟩
    exact disjoint_left.mp hdis (hAU hvA) hvV
  intro z hz hzN
  by_contra! hzp
  have hzJ : z∈J := ⟨mem_sphere_zero_iff_norm.mpr hzN,hzp⟩
  have hqJ : q∈J := ⟨mem_sphere_zero_iff_norm.mpr hq,hpq.symm⟩
  obtain ⟨w,hwJ,hw⟩ := isPreconnected_closed_iff.mp hJ (closure U) (closure V)
    isClosed_closure isClosed_closure (fun w hw=>(hlocal w hw).1) ⟨z,hzJ,hz⟩ ⟨q,hqJ,hqV⟩
  exact (hlocal _ hwJ).2 hw

end GeneralMultibrot.CanonicalFullContinuum

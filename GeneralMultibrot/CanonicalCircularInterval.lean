/-
Private general-degree Multibrot.
Exact labels on compact mark-free intervals of the ordinary ideal circle.
The round collar is the true transformed physical one, and no global
boundary extension is assumed. Connected side propagation and compact
uniform collar inclusion are both proved.
-/
module
public import GeneralMultibrot.CanonicalActualDynamicalFan
public import GeneralMultibrot.CanonicalCircularSideLabel

@[expose] public section
open Set Filter Topology Metric Complex Function
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum

theorem circular_local_labels {r : ℝ} (hr : 1<r) {U V Cuts : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hdis : Disjoint U V)
    (cover : U∪V={z : ℂ|1<‖z‖ ∧ ‖z‖<r}\Cuts)
    {z : ℂ} (hzN : ‖z‖=1) (hzC : z∉closure Cuts) :
    (z∈closure U∨z∈closure V) ∧ ¬(z∈closure U ∧ z∈closure V) := by
  have hUout : U⊆(closedBall (0:ℂ) 1)ᶜ := fun z hz=>by
    have he : z∈U∪V := Or.inl hz
    rw [cover] at he
    exact fun e=>not_le_of_gt he.1.1 (mem_closedBall_zero_iff.mp e)
  have hVout : V⊆(closedBall (0:ℂ) 1)ᶜ := fun z hz=>by
    have he : z∈U∪V := Or.inr hz
    rw [cover] at he
    exact fun e=>not_le_of_gt he.1.1 (mem_closedBall_zero_iff.mp e)
  let O : Set ℂ := ball 0 r ∩ (closure Cuts)ᶜ
  have hO : IsOpen O := isOpen_ball.inter isClosed_closure.isOpen_compl
  have hzO : z∈O := ⟨mem_ball_zero_iff.mpr (hzN.symm ▸ hr),hzC⟩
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

/-- Circular labels are constant on any connected mark-free interval
once one actual physical-side witness is known. -/
theorem circular_interval_label {r : ℝ} (hr : 1<r) {U V Cuts J : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hdis : Disjoint U V)
    (cover : U∪V={z : ℂ|1<‖z‖ ∧ ‖z‖<r}\Cuts)
    (hJ : IsPreconnected J) (hJN : ∀ z∈J,‖z‖=1)
    (hJC : Disjoint J (closure Cuts)) {q : ℂ} (hq : q∈J∩closure U) :
    J⊆closure U\closure V := by
  have hlocal : ∀ z∈J,(z∈closure U∨z∈closure V) ∧ ¬(z∈closure U∧z∈closure V) :=
    fun z hz=>circular_local_labels hr hU hV hdis cover (hJN z hz) (fun he=>disjoint_left.mp hJC hz he)
  intro z hz
  have hzV : z∉closure V := by
    intro he
    obtain ⟨w,hw,hwUV⟩ := isPreconnected_closed_iff.mp hJ (closure U) (closure V)
      isClosed_closure isClosed_closure (fun w hw=>(hlocal w hw).1) ⟨q,hq.1,hq.2⟩ ⟨z,hz,he⟩
    exact (hlocal w hw).2 hwUV
  exact ⟨((hlocal z hz).1).resolve_right hzV,hzV⟩

/-- A compact subinterval of a known mark-free side has a uniform
whole low radial collar in that same actual physical side. -/
theorem compact_circular_interval_low {r : ℝ} (hr : 1<r) {U V Cuts J : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hdis : Disjoint U V)
    (cover : U∪V={z : ℂ|1<‖z‖ ∧ ‖z‖<r}\Cuts)
    (hJc : IsCompact J) (hJN : ∀ z∈J,‖z‖=1)
    (hJC : Disjoint J (closure Cuts)) (hJV : Disjoint J (closure V)) :
    ∃ δ>0,∀ z∈J,∀ s : ℝ,1<s→s<1+δ→(s:ℂ)*z∈U := by
  let O : Set ℂ := ball 0 r ∩ (closure Cuts)ᶜ ∩ (closure V)ᶜ
  have hO : IsOpen O := (isOpen_ball.inter isClosed_closure.isOpen_compl).inter isClosed_closure.isOpen_compl
  have hJO : J⊆O := fun z hz=>⟨⟨mem_ball_zero_iff.mpr (hJN z hz ▸ hr),
    fun he=>disjoint_left.mp hJC hz he⟩,fun he=>disjoint_left.mp hJV hz he⟩
  obtain ⟨δ,hδ,hδO⟩ := hJc.exists_thickening_subset_open hO hJO
  refine ⟨δ,hδ,fun z hz s hs hsd=>?_⟩
  have hzn := hJN z hz
  have ht : (s:ℂ)*z∈Metric.thickening δ J := by
    refine Metric.mem_thickening_iff.mpr ⟨z,hz,?_⟩
    rw [dist_eq_norm,show (s:ℂ)*z-z=((s:ℂ)-1)*z by ring,norm_mul,hzn,mul_one,
      ← ofReal_one,← ofReal_sub,norm_real,Real.norm_of_nonneg (by linarith : 0≤s-1)]
    linarith
  have hWO := hδO ht
  have hWUV : (s:ℂ)*z∈U∪V := by
    rw [cover]
    refine ⟨⟨?_,mem_ball_zero_iff.mp hWO.1.1⟩,fun he=>hWO.1.2 (subset_closure he)⟩
    rw [norm_mul,norm_real,Real.norm_of_nonneg (by linarith : 0≤s),hzn,mul_one]
    exact hs
  exact hWUV.resolve_right fun he=>hWO.2 (subset_closure he)

end GeneralMultibrot.CanonicalFullContinuum

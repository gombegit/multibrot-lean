/- Global continuous clamped multiplier coordinate built from a
genuine local univalent parameter chart. This permits whole-copy
boundary bumping without any global analytic multiplier branch. -/
module
public import GeneralMultibrot.WholeCopy
public import GeneralMultibrot.ActualReturnAnalyticCollars

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.WholeCopy
namespace GeneralMultibrot.UnboundedClampedCopy
set_option maxHeartbeats 1000000

/-- A local univalent parameter chart on a ball has a continuous
clamped inverse radius on the entire complex plane. Its small
sublevel sets are exactly the images of the corresponding closed
multiplier disks. -/
theorem exists_clamped_inverse_radius {P:ℂ→ℂ} {ξ:ℂ} {R r:ℝ}
    (hr:0<r) (hrR:r<R)
    (hP:DifferentiableOn ℂ P (ball ξ R)) (hInj:InjOn P (ball ξ R)) :
    ∃ u:ℂ→ℝ,Continuous u ∧ u (P ξ)=0 ∧
      (∀ ρ:ℝ,0≤ρ→ρ<r→{c|u c≤ρ}=P '' closedBall ξ ρ) ∧
      (∀ w∈closedBall ξ r,u (P w)=‖w-ξ‖) := by
  classical
  let D := ball ξ R
  let K := P '' closedBall ξ r
  let O := P '' ball ξ r
  let Q := invFunOn P D
  let u := fun c:ℂ=>if c∈K then ‖Q c-ξ‖ else r
  have hKD : closedBall ξ r⊆D := closedBall_subset_ball hrR
  have hOD : ball ξ r⊆D := ball_subset_ball hrR.le
  have hKc : IsCompact K := (isCompact_closedBall ξ r).image_of_continuousOn (hP.continuousOn.mono hKD)
  have hOo : IsOpen O := TauCeti.isOpen_image_of_differentiableOn_of_injOn
    isOpen_ball (hP.mono hOD) (hInj.mono hOD)
  have hQh : DifferentiableOn ℂ Q (P '' D) := DifferentiableOn.invFunOn hP isOpen_ball hInj
  have hQleft : LeftInvOn Q P D := hInj.leftInvOn_invFunOn
  have hQK : ContinuousOn Q K := hQh.continuousOn.mono (image_mono hKD)
  have huK : ContinuousOn u K := ((hQK.sub (continuousOn_const : ContinuousOn (fun _ : ℂ => ξ) K)).norm).congr
    (fun c hc=>by simp [u,hc])
  have hOutside (c:ℂ) (hc:c∈Oᶜ) : u c=r := by
    by_cases h:c∈K
    · obtain ⟨w,hw,rfl⟩ := h
      have hwN : ‖w-ξ‖=r := by
        apply le_antisymm (mem_closedBall_iff_norm.mp hw)
        by_contra! hbad
        exact hc ⟨w,mem_ball_iff_norm.mpr hbad,rfl⟩
      rw [show u (P w)=‖Q (P w)-ξ‖ by simp [u,show P w∈K from ⟨w,hw,rfl⟩],hQleft (hKD hw),hwN]
    · simp [u,h]
  have huOut : ContinuousOn u Oᶜ := (continuousOn_const : ContinuousOn (fun _ : ℂ => r) Oᶜ).congr hOutside
  have hCover : K∪Oᶜ=univ := by
    ext c
    simp only [mem_union,mem_compl_iff,mem_univ,iff_true]
    by_cases hc:c∈O
    · exact Or.inl (image_mono ball_subset_closedBall hc)
    · exact Or.inr hc
  have hu : Continuous u := continuousOn_univ.1
    (hCover ▸ huK.union_of_isClosed huOut hKc.isClosed hOo.isClosed_compl)
  have huEval (w:ℂ) (hw:w∈closedBall ξ r) : u (P w)=‖w-ξ‖ := by
    rw [show u (P w)=‖Q (P w)-ξ‖ by simp [u,show P w∈K from ⟨w,hw,rfl⟩],hQleft (hKD hw)]
  have hu0 : u (P ξ)=0 := by rw [huEval ξ (mem_closedBall_self hr.le),sub_self,norm_zero]
  refine ⟨u,hu,hu0,?_,huEval⟩
  intro ρ hρ hρr
  ext c;constructor
  · intro hc
    have h : c∈K := by
      by_contra hn
      have h' : u c≤ρ := hc
      simp only [u,if_neg hn] at h'
      linarith
    obtain ⟨w,hw,rfl⟩ := h
    have h' : u (P w)≤ρ := hc
    rw [huEval w hw] at h'
    exact ⟨w,mem_closedBall_iff_norm.mpr h',rfl⟩
  · rintro ⟨w,hw,rfl⟩
    have hwr : w∈closedBall ξ r := closedBall_subset_closedBall hρr.le hw
    change u (P w)≤ρ
    rw [huEval w hwr]
    exact mem_closedBall_iff_norm.mp hw

/-- No global analytic μ on the child copy is required. A strict
multiplier-radius improvement on the actual root component of the
local chart sublevel forces the ENTIRE compact connected copy inside
the improved local chart image and gives the actual physical diameter. -/
theorem actual_copy_shrink_by_clamped_chart {N:Set ℂ}
    (hN:IsCompact N) (hConn:IsPreconnected N) {P:ℂ→ℂ} {ξ:ℂ}
    (ha:P ξ∈N) {R r ρ σ B:ℝ} (hr:0<r) (hrR:r<R)
    (hρ:0<ρ) (hρr:ρ<r) (hσ:0≤σ) (hσρ:σ<ρ)
    (hB:0≤B) (hP:DifferentiableOn ℂ P (ball ξ R))
    (hInj:InjOn P (ball ξ R))
    (hPDer:∀ w∈closedBall ξ ρ,‖deriv P w‖≤B)
    (hImprove:∀ w∈closedBall ξ ρ,
      P w∈connectedComponentIn (N∩P '' closedBall ξ ρ) (P ξ)→
        w≠ξ→‖w-ξ‖≤σ) :
    N⊆P '' closedBall ξ σ ∧ N⊆closedBall (P ξ) (B*σ) ∧
      ∀ x∈N,∀ y∈N,‖x-y‖≤2*B*σ := by
  obtain ⟨u,hu,hu0,hSub,hEval⟩ := exists_clamped_inverse_radius hr hrR hP hInj
  have hK : {c∈N|u c≤ρ}=N∩P '' closedBall ξ ρ := by
    rw [←hSub ρ hρ.le hρr]
    rfl
  have hNo : ∀ c∈connectedComponentIn {c∈N|u c≤ρ} (P ξ),u c≠ρ := by
    intro c hc
    rw [hK] at hc
    have hsub := connectedComponentIn_subset _ _ hc
    obtain ⟨w,hw,rfl⟩ := hsub.2
    have hwr := closedBall_subset_closedBall hρr.le hw
    rw [hEval w hwr]
    by_cases he:w=ξ
    · simp only [he,sub_self,norm_zero]
      exact ne_of_lt hρ
    · exact ((hImprove w hw hc he).trans_lt hσρ).ne
  obtain ⟨hρBound,hQ⟩ := lt_of_component hN hConn hu.continuousOn ha (by rw [hu0];exact hρ.le) hNo
  have hσBound : N⊆P '' closedBall ξ σ := by
    intro c hc
    have huρ := hρBound c hc
    have hsub : c∈{c|u c≤ρ} := huρ.le
    rw [hSub ρ hρ.le hρr] at hsub
    obtain ⟨w,hw,rfl⟩ := hsub
    refine ⟨w,mem_closedBall_iff_norm.mpr ?_,rfl⟩
    by_cases h:w=ξ
    · simpa [h] using hσ
    · apply hImprove w hw _ h
      rw [←hK,hQ]
      exact hc
  have hNball (c:ℂ) (hc:c∈N) : ‖c-P ξ‖≤B*σ := by
    obtain ⟨w,hw,rfl⟩ := hσBound hc
    have hwr : w∈closedBall ξ ρ := closedBall_subset_closedBall hσρ.le hw
    have hDiff (v:ℂ) (hv:v∈closedBall ξ ρ) : DifferentiableAt ℂ P v :=
      hP.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball (hρr.trans hrR) hv))
    have h := (convex_closedBall ξ ρ).norm_image_sub_le_of_norm_deriv_le hDiff hPDer
      (mem_closedBall_self hρ.le) hwr
    exact h.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hw) hB)
  refine ⟨hσBound,fun c hc=>mem_closedBall_iff_norm.mpr (hNball c hc),?_⟩
  intro x hx y hy
  have h := norm_sub_le (x-P ξ) (y-P ξ)
  rw [sub_sub_sub_cancel_right] at h
  nlinarith [hNball x hx,hNball y hy]

end GeneralMultibrot.UnboundedClampedCopy

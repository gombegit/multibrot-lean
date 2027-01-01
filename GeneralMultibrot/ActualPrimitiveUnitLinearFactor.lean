/- A removable linear factor of actual near-identity analytic inverse
charts. The use of the true derivative at zero is essential; naively
dividing by w would not give locally uniform convergence there. -/
module
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Normed.Field.Lemmas
@[expose] public section
noncomputable section
open Set Function Filter Topology Metric Complex
namespace GeneralMultibrot.ActualPrimitiveUnitLinearFactor
set_option maxHeartbeats 2500000

def linearFactor (u:ℂ→ℂ) (w:ℂ):ℂ :=
  if w=0 then deriv u 0 else u w / w

theorem actual_linear_factor_eq {u:ℂ→ℂ}(h0:u 0=0):
    ∀w,u w=w*linearFactor u w:=by
  intro w
  by_cases hw:w=0
  · simp [hw,h0]
  · simp [linearFactor,hw,mul_div_cancel₀ _ hw]

theorem actual_linear_factor_analytic {O:Set ℂ}(hO:IsOpen O) (hO0:0∈O)
    {u:ℂ→ℂ}(hd:DifferentiableOn ℂ u O) (h0:u 0=0):
    DifferentiableOn ℂ (linearFactor u) O:=by
  have hSame:∀z:ℂ,linearFactor u z=dslope u 0 z:=by
    intro z
    by_cases he:z=0
    · simp[he,linearFactor,dslope_same]
    · rw[dslope_of_ne u he,slope_def_field]
      simp[linearFactor,he,h0]
  exact ((Complex.differentiableOn_dslope (hO.mem_nhds hO0)).2 hd).congr (fun z hz=>hSame z)

/-- Exact linear factors converge locally uniformly to one, including
at the removable center. -/
theorem actual_linear_factor_limit {O:Set ℂ}(hO:IsOpen O) (hO0:0∈O)
    {u:ℕ→ℂ→ℂ}(hd:∀ᶠ j in atTop,DifferentiableOn ℂ (u j) O)
    (h0:∀ᶠ j in atTop,u j 0=0)
    (hConv:TendstoLocallyUniformlyOn u id atTop O):
    (∀ᶠ j in atTop,DifferentiableOn ℂ (linearFactor (u j)) O) ∧
    TendstoLocallyUniformlyOn (fun j=>linearFactor (u j)) (fun _=>1) atTop O:=by
  have hQ:∀ᶠ j in atTop,DifferentiableOn ℂ (linearFactor (u j)) O:=by
    filter_upwards[hd,h0] with j hj hzero
    exact actual_linear_factor_analytic hO hO0 hj hzero
  refine ⟨hQ,?_⟩
  apply Metric.tendstoLocallyUniformlyOn_iff.2
  intro ε hε x hx
  by_cases hx0:x=0
  · subst x
    obtain ⟨R,hR,hRO⟩:=Metric.mem_nhds_iff.1 (hO.mem_nhds hO0)
    let r:=R/2
    have hr:0<r:=half_pos hR
    have hrR:r<R:=half_lt_self hR
    have hSub:closedBall (0:ℂ) r⊆O:=(closedBall_subset_ball hrR).trans hRO
    let δ:=ε*r/4
    have hδ:0<δ:=by dsimp[δ];positivity
    have hu:TendstoUniformlyOn u id atTop (closedBall 0 r):=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall _ _)).1
        (hConv.mono hSub)
    refine ⟨ball 0 r,nhdsWithin_le_nhds (ball_mem_nhds _ hr),?_⟩
    filter_upwards[hQ,h0,Metric.tendstoUniformlyOn_iff.1 hu δ hδ] with j hj hzero hdist z hz
    have hB:∀z∈closedBall (0:ℂ) r,‖u j z-id z‖≤δ:=by
      intro w hw
      exact (by simpa[dist_eq_norm,norm_sub_rev] using (hdist w hw).le)
    have hD:DiffContOnCl ℂ (fun w=>linearFactor (u j) w-1) (ball 0 r):=
      ((hj.sub_const _).mono (by rw[closure_ball _ hr.ne'];exact hSub)).diffContOnCl
    have hMax:=Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hD
      (C:=δ/r) (fun w hw=>by
        have hs:w∈sphere (0:ℂ) r:=by rwa[frontier_ball _ hr.ne'] at hw
        have hwN:‖w‖=r:=mem_sphere_zero_iff_norm.1 hs
        have hw0:w≠0:=norm_ne_zero_iff.1 (hwN.symm▸hr.ne')
        change ‖linearFactor (u j) w-1‖≤δ/r
        rw[linearFactor,if_neg hw0,show u j w/w-1=(u j w-w)/w by field_simp,norm_div,hwN]
        exact div_le_div_of_nonneg_right (hB w (sphere_subset_closedBall hs)) hr.le)
      (z:=z) (by rw[closure_ball _ hr.ne'];exact ball_subset_closedBall hz)
    have hδE:δ/r=ε/4:=by dsimp[δ];field_simp
    have hf:‖linearFactor (u j) z-1‖≤ε/4:=hδE▸hMax
    simpa[dist_eq_norm,norm_sub_rev] using hf.trans_lt (show ε/4<ε by linarith)
  · let U:=O∩({0}:Set ℂ)ᶜ
    have hU:IsOpen U:=hO.inter isOpen_compl_singleton
    have hxU:x∈U:=⟨hx,hx0⟩
    have hC:TendstoLocallyUniformlyOn (fun _ : ℕ => (id : ℂ→ℂ)) id atTop U:=
      Metric.tendstoLocallyUniformlyOn_iff.2 (fun δ hδ w hw=>
        ⟨U,self_mem_nhdsWithin,Eventually.of_forall (fun j z hz=>by simpa using hδ)⟩)
    have hR:= (hConv.mono (inter_subset_left : U⊆O)).div₀ hC continuous_id.continuousOn
      continuous_id.continuousOn (fun w hw=>hw.2)
    have hL:TendstoLocallyUniformlyOn (fun j=>linearFactor (u j)) (fun _=>1) atTop U:=by
      have hR':TendstoLocallyUniformlyOn (fun j=>linearFactor (u j)) (id/id:ℂ→ℂ) atTop U:=hR.congr (by
        intro j w hw
        simp [linearFactor,show w≠0 from hw.2])
      exact hR'.congr_right (by intro w hw;simp [show w≠0 from hw.2])
    obtain ⟨V,hV,hD⟩:=Metric.tendstoLocallyUniformlyOn_iff.1 hL ε hε x hxU
    exact ⟨V,by simpa[hU.nhdsWithin_eq hxU,hO.nhdsWithin_eq hx] using hV,hD⟩

end GeneralMultibrot.ActualPrimitiveUnitLinearFactor

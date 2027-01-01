/- SPDX-License-Identifier: Apache-2.0
Closed Riemann charts carried by a genuine holomorphic motion:
joint open-chart continuity upgrades to joint closed-chart continuity
at every interior motion time. Uniform radial estimates are derived
from the checked analytic half-time theorem after actual rebasing;
no boundary continuity assumption on a varying chart family enters. -/
module
public import GeneralMultibrot.SatelliteClosedMotionRebase
public import GeneralMultibrot.ActualBasinRadialInvariant

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.Slod GeneralMultibrot.ActualBasinBlaschke
open GeneralMultibrot.ActualMotionQuasisymmetry GeneralMultibrot.SatelliteClosedMotionRebase
namespace GeneralMultibrot.SatelliteMovingClosedChart
noncomputable section
set_option maxHeartbeats 2600000

lemma closed_chart_open_bij {U:Set ℂ}{z:ℂ}(B:ClosedBasinDisc U z):
    BijOn B.Ψ (ball 0 1) U:=by
  refine ⟨B.ψbij.mapsTo.congr B.eqOpen.symm, B.bij.injOn.mono ball_subset_closedBall,?_⟩
  intro y hy
  obtain ⟨w,hw,hwy⟩:=B.ψbij.surjOn hy
  exact ⟨w,hw,(B.eqOpen hw).trans hwy⟩

lemma transfer_homeo_image (M:Motion) {U₀ U V:Set ℂ}{a b:ℂ}
    (ha:M.H a '' U₀=U)(hb:M.H b '' U₀=V):
    ((M.H a).symm.trans (M.H b)) '' U=V:=by
  rw [←ha,←hb]
  ext x
  constructor
  · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨z,hz,by simp [Homeomorph.trans_apply]⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨M.H a z,⟨z,hz,rfl⟩,by simp [Homeomorph.trans_apply]⟩

/-- A family of closed conformal disk charts onto moving bounded
domains with common base point 0 is equicontinuous near each interior
motion parameter. Arbitrary rotational normalization is harmless. -/
theorem actual_closed_chart_local_equicont {α:Type*} [TopologicalSpace α]
    (M:Motion) {μ:α→ℂ} (hμ:Continuous μ) (hDμ:∀ s,‖μ s‖<1)
    {U₀:Set ℂ} {U:α→Set ℂ} (hU:∀ s,M.H (μ s) '' U₀=U s)
    (h0:∀ s,M.H (μ s) 0=0)
    (hUo:∀ s,IsOpen (U s)) (hUb:∀ s,Bornology.IsBounded (U s))
    (B:∀ s,ClosedBasinDisc (U s) 0)
    {D:α→ℂ→ℂ} (hDJ:∀ s,JordanChart (D s))
    (hDB:∀ s,BijOn (D s) (ball 0 1) (U s)) (hD0:∀ s,D s 0=0)
    (s₀:α) {ε:ℝ} (hε:0<ε):
    ∃ δ>0,∀ᶠ s in 𝓝 s₀,∀ x y:ℂ,‖x‖≤1→‖y‖≤1→‖x-y‖≤δ→
        ‖D s x-D s y‖<ε := by
  let b:=μ s₀
  let W:=closure (U s₀)
  let P:=closedBall b ((1-‖b‖)/2)
  let G:ℂ × ℂ→ℂ:=fun p=>M.H p.1 ((M.H b).symm p.2)
  have hb:‖b‖<1:=hDμ s₀
  have hR:0<(1-‖b‖)/2:=by linarith
  have hP:P⊆ball (0:ℂ) 1:=by
    intro x hx
    have hX:=mem_closedBall_iff_norm.1 hx
    change ‖x-b‖≤(1-‖b‖)/2 at hX
    rw [mem_ball_zero_iff]
    have h:=norm_add_le (x-b) b
    rw [sub_add_cancel] at h
    linarith
  have hGc:ContinuousOn G (P×ˢW):=M.cont.comp
    (continuousOn_fst.prodMk ((M.H b).symm.continuous.comp_continuousOn continuousOn_snd))
    (fun p hp=>⟨hP hp.1,mem_univ _⟩)
  have hK:IsCompact (P×ˢW):=(isCompact_closedBall _ _).prod (hUb s₀).isCompact_closure
  obtain ⟨η,hη,hη'⟩:=Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hGc) ε hε
  have hBC:= (isCompact_closedBall (0:ℂ) 1).uniformContinuousOn_of_continuous (B s₀).cont
  obtain ⟨ω,hω,hω'⟩:=Metric.uniformContinuousOn_iff.1 hBC η hη
  obtain ⟨δ,hδ,hδ'⟩:=actual_motion_closed_disk_uniform (ω/2) (by positivity)
  have h(a:α): (U a)ᶜ.Nonempty:=by
    by_contra! he
    have hE:U a=univ:=by simpa using he
    exact NormedSpace.unbounded_univ ℝ ℂ (hE ▸ hUb a)
  have hNear:∀ᶠ s in 𝓝 s₀,μ s∈P:=hμ.continuousAt.eventually (closedBall_mem_nhds _ hR)
  have hTime:Tendsto (fun s=>m (μ s) b) (𝓝 s₀) (𝓝 0):=by
    have hT:= (moebius_joint_cont hb hb).tendsto.comp (hμ.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds)
    simpa only [Function.comp_def,moebius_base_zero hb] using hT
  have hHalf:∀ᶠ s in 𝓝 s₀,‖m (μ s) b‖≤1/2:=hTime.norm.eventually (Iic_mem_nhds (by norm_num))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hNear,hHalf] with s hPs hsHalf
  let a:=μ s
  let T:Motion:=rebase M a (hDμ s)
  let H:ℂ≃ₜℂ:=T.H (m a b)
  have hHe:H=(M.H a).symm.trans (M.H b):=rebase_transition M (hDμ s) hb
  have hImg:H '' U s=U s₀:=by rw [hHe];exact transfer_homeo_image M (hU s) (hU s₀)
  have hH0:H 0=0:=by
    rw [hHe,Homeomorph.trans_apply]
    have he:(M.H a).symm 0=0:=by
      have he:=(M.H a).symm_apply_apply 0
      rwa [show M.H a 0=0 from h0 s] at he
    rw [he];exact h0 s₀
  have hEq0:(B s).Ψ 0=0:=((B s).eqOpen (mem_ball_self one_pos)).trans (B s).ψ0
  have hEq00:(B s₀).Ψ 0=0:=((B s₀).eqOpen (mem_ball_self one_pos)).trans (B s₀).ψ0
  have hMark:H ((B s).Ψ 0)=(B s₀).Ψ 0:=by rwa [hEq0,hEq00]
  obtain ⟨ρ,hρ,hρEq⟩:=actual_closed_chart_rotation (hDJ s) (B s).jordan (hDB s)
    (closed_chart_open_bij (B s)) ((hD0 s).trans hEq0.symm)
  intro x y hx hy hxy
  have hx' : ρ*x∈closedBall (0:ℂ) 1:=by rw [mem_closedBall_zero_iff,norm_mul,hρ,one_mul];exact hx
  have hy' : ρ*y∈closedBall (0:ℂ) 1:=by rw [mem_closedBall_zero_iff,norm_mul,hρ,one_mul];exact hy
  have hDist:‖ρ*x-ρ*y‖≤δ:=by rw [←mul_sub,norm_mul,hρ,one_mul];exact hxy
  let g:=closedConj (B s) (B s₀) H
  have hg:=hδ' T (m a b) hsHalf (hUo s) (h s) (hUo s₀) (B s) (B s₀) hImg
    0 0 (by norm_num) (by norm_num) hMark _ _ (mem_closedBall_zero_iff.mp hx') (mem_closedBall_zero_iff.mp hy') hDist
  have hgX:g (ρ*x)∈closedBall (0:ℂ) 1:=closedConj_maps (B s) (B s₀) H hImg hx'
  have hgY:g (ρ*y)∈closedBall (0:ℂ) 1:=closedConj_maps (B s) (B s₀) H hImg hy'
  let v:=(B s₀).Ψ (g (ρ*x))
  let w:=(B s₀).Ψ (g (ρ*y))
  have hv: v∈W:=(B s₀).bij.mapsTo hgX
  have hw: w∈W:=(B s₀).bij.mapsTo hgY
  have hvw:dist v w<η:=hω' _ hgX _ hgY (by rw [dist_eq_norm];exact (show ‖g (ρ*x)-g (ρ*y)‖≤ω/2 from hg).trans_lt (by linarith))
  have h1:v=H (D s x):=(closedConj_equation (B s) (B s₀) H hImg hx').trans
    (congrArg H (hρEq x (mem_closedBall_zero_iff.2 hx)).symm)
  have h2:w=H (D s y):=(closedConj_equation (B s) (B s₀) H hImg hy').trans
    (congrArg H (hρEq y (mem_closedBall_zero_iff.2 hy)).symm)
  have hInv (u:ℂ):G (a,H u)=u:=by
    rw [show G (a,H u)=M.H a ((M.H b).symm (H u)) from rfl,hHe,Homeomorph.trans_apply,
      (M.H b).symm_apply_apply,(M.H a).apply_symm_apply]
  have hEq1:G (a,v)=D s x:=by rw [h1,hInv]
  have hEq2:G (a,w)=D s y:=by rw [h2,hInv]
  have hG:=hη' (a,v) ⟨hPs,hv⟩ (a,w) ⟨hPs,hw⟩
    (by rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg];exact hvw)
  rwa [hEq1,hEq2,dist_eq_norm] at hG

/-- Genuine collective extension of open joint continuity to closed
charts, by equicontinuity and radial density. -/
theorem actual_closed_chart_joint {α:Type*} [TopologicalSpace α]
    (M:Motion) {μ:α→ℂ} (hμ:Continuous μ) (hDμ:∀ s,‖μ s‖<1)
    {U₀:Set ℂ} {U:α→Set ℂ} (hU:∀ s,M.H (μ s) '' U₀=U s)
    (h0:∀ s,M.H (μ s) 0=0)
    (hUo:∀ s,IsOpen (U s)) (hUb:∀ s,Bornology.IsBounded (U s))
    (B:∀ s,ClosedBasinDisc (U s) 0)
    {D:α→ℂ→ℂ} (hDJ:∀ s,JordanChart (D s))
    (hDB:∀ s,BijOn (D s) (ball 0 1) (U s)) (hD0:∀ s,D s 0=0)
    (hOp:Continuous (fun p:α × ball (0:ℂ) 1=>D p.1 p.2)):
    Continuous (fun p:α × closedBall (0:ℂ) 1=>D p.1 p.2) := by
  apply continuous_iff_continuousAt.2
  intro p
  obtain ⟨s₀,w₀⟩:=p
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ,hδ,hMod⟩:=actual_closed_chart_local_equicont M hμ hDμ hU h0 hUo hUb B hDJ hDB hD0 s₀ (ε:=ε/3) (by positivity)
  have hMod₀:=Filter.Eventually.self_of_nhds hMod
  have hw: w₀.val∈closure (ball (0:ℂ) 1):=by rw [closure_ball _ one_ne_zero];exact w₀.2
  obtain ⟨r,hr,hdr⟩:=Metric.mem_closure_iff.1 hw (δ/3) (by positivity)
  let r':ball (0:ℂ) 1:=⟨r,hr⟩
  have hSlice:Continuous (fun s:α=>D s r):=hOp.comp (f:=fun s:α=>(s,r')) (continuous_id.prodMk continuous_const)
  have hMid:∀ᶠ s in 𝓝 s₀, dist (D s r) (D s₀ r)<ε/3:=
    (Metric.tendsto_nhds.1 hSlice.continuousAt.tendsto) (ε/3) (by positivity)
  have hS: Tendsto Prod.fst (𝓝 (s₀,w₀)) (𝓝 s₀):=continuous_fst.continuousAt.tendsto
  have hY: Tendsto (fun p:α × closedBall (0:ℂ) 1=>p.2.val) (𝓝 (s₀,w₀)) (𝓝 w₀.val):=
    (continuous_subtype_val.comp continuous_snd).tendsto _
  have hW:∀ᶠ p:α × closedBall (0:ℂ) 1 in 𝓝 (s₀,w₀),dist p.2.val w₀.val<δ/3:=
    (Metric.tendsto_nhds.1 hY) (δ/3) (by positivity)
  filter_upwards [hS.eventually hMod,hS.eventually hMid,hW] with p hpM hpMid hpW
  have hpDist:‖p.2.val-r‖≤δ:=by
    rw [←dist_eq_norm]
    linarith [dist_triangle p.2.val w₀.val r]
  have h0Dist:‖r-w₀.val‖≤δ:=by rw [←dist_eq_norm,dist_comm];linarith
  have hpBound:=hpM _ _ (mem_closedBall_zero_iff.1 p.2.2) (mem_ball_zero_iff.1 hr).le hpDist
  have h0Bound:=hMod₀ _ _ (mem_ball_zero_iff.1 hr).le (mem_closedBall_zero_iff.1 w₀.2) h0Dist
  change dist (D p.1 p.2.val) (D s₀ w₀.val)<ε
  rw [←dist_eq_norm] at hpBound h0Bound
  linarith [dist_triangle (D p.1 p.2.val) (D p.1 r) (D s₀ w₀.val),
    dist_triangle (D p.1 r) (D s₀ r) (D s₀ w₀.val)]

end
end GeneralMultibrot.SatelliteMovingClosedChart

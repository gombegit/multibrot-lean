/- Uniform source conformal radius and uniform target derivative
bounds for actual moving mated frames on one compact physical
closure. The source cannot lose a disk at 0 under true normalized
QC compactness; the target derivative bound is direct Cauchy. -/
module
public import GeneralMultibrot.ActualPrimitiveUniformMovingFrameCut
public import GeneralMultibrot.ActualPrimitiveRecoveryFrameBounds
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMovingAnchorsQCUltrafilter
namespace GeneralMultibrot.ActualPrimitiveUniformMovingFrameDerivative
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_uniform_moving_frame_derivative {d:ℕ}(hd:2≤d)
    {X:Set ℂ}{q:ℕ→Tan d X}(L:∀j,Frame d (fn (q j)))
    {y:ℕ→ℂ}{y₀:ℂ}(hy:∀j,y j∈multibrotSet d)(hyLim:Tendsto y atTop (𝓝 y₀))
    (hy₀:y₀≠0)(hyN:∀j,y j≠0)
    {x:ℕ→ℂ}{x₀:ℂ}(hx:∀j,x j≠0)(hxLim:Tendsto x atTop (𝓝 x₀))(hx₀:x₀≠0)
    {H:ℕ→ℂ≃ₜℂ}{Δ:ℝ}(hH:∀j,IsQCGeometric (H j) Δ)
    (hH0:∀j,H j 0=0)(hMark:∀j,H j (x j)=y j)
    {r:ℝ}(hr:0<r)
    (hU:∀j,(L j).U={z:ℂ|greenPotential d (y j) (H j z)<r})
    {C:Set ℂ}(hC:IsCompact C)(hCV:∀j,(L j).V⊆C):
    ∃b M:ℝ,0<b∧0<M∧∀ᶠ j in atTop,b≤‖deriv (L j).source.φ 0‖∧
      ∀α∈closedBall (0:ℂ) (1/2),‖deriv (L j).target.φ α‖≤M:=by
  have hBall:∃b>0,∀ᶠ j in atTop,ball (0:ℂ) b⊆(L j).U:=by
    by_contra! hBad
    have hBadN(n:ℕ):∃j≥n,∃z∈ball (0:ℂ) (1/((n:ℝ)+1)),z∉(L j).U:=by
      obtain ⟨j,hj,hjn⟩:=((hBad (1/((n:ℝ)+1)) (by positivity)).and_eventually (eventually_ge_atTop n)).exists
      exact ⟨j,hjn,Set.not_subset.1 hj⟩
    choose j hj z hz hOut using hBadN
    have hjLim:Tendsto j atTop atTop:=tendsto_atTop_mono hj tendsto_id
    obtain ⟨l,hl⟩:=Filter.exists_ultrafilter_le (atTop:Filter ℕ)
    have hyL:Tendsto (y∘j) l (𝓝 y₀):=(hyLim.comp hjLim).mono_left hl
    have hxL:Tendsto (x∘j) l (𝓝 x₀):=(hxLim.comp hjLim).mono_left hl
    obtain ⟨H₀,hH₀,hH₀0,hHMark,hHJ,hHInv⟩:=actual_moving_anchors_QC_ultrafilter l
      (fun n=>hH (j n)) (fun n=>hH0 (j n)) (x∘j) (y∘j)
      (fun n=>hx (j n)) (fun n=>hyN (j n)) (fun n=>hMark (j n)) hx₀ hy₀ hxL hyL
    have hzL:Tendsto z l (𝓝 0):=by
      apply Metric.tendsto_nhds.2
      intro ε hε
      have ht:Tendsto (fun n:ℕ=>1/((n:ℝ)+1)) l (𝓝 0):=
        tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hl
      exact (ht.eventually (Iio_mem_nhds hε)).mono fun n hn=>(mem_ball.1 (hz n)).trans hn
    have hT:=((continuous_greenPotential d hd).tendsto (y₀,H₀ 0)).comp
      (hyL.prodMk_nhds ((hHJ 0).comp (tendsto_id.prodMk hzL)))
    have hLow:∀n,r≤greenPotential d (y (j n)) (H (j n) (z n)):=by
      intro n
      have hh:=hOut n
      rw[hU] at hh
      exact le_of_not_gt hh
    have h:=ge_of_tendsto' hT hLow
    have hyM:y₀∈multibrotSet d:=(isClosed_multibrotSet d).mem_of_tendsto hyL
      (Eventually.of_forall fun n=>hy (j n))
    rw[hH₀0,greenPotential_zero_of_mem hd hyM] at h
    exact (not_lt_of_ge h) hr
  obtain ⟨b,hb,hRoom⟩:=hBall
  obtain ⟨R,hR⟩:=hC.isBounded.exists_norm_le
  let M:ℝ:=8*(max R 0+1)
  have hM:0<M:=by dsimp[M];positivity
  refine ⟨b,M,hb,hM,?_⟩
  filter_upwards[hRoom] with j hj
  let D:=(L j).source
  have hMap:MapsTo D.ψ (ball (0:ℂ) b) (closedBall (D.ψ 0) 1):=by
    intro z hz
    rw[D.ψ0]
    exact ball_subset_closedBall (D.ψb.mapsTo (hj hz))
  have hBound:=Complex.norm_deriv_le_div_of_mapsTo_ball (D.ψd.mono hj) hMap hb
  have h0U:(0:ℂ)∈(L j).U:=hj (mem_ball_self hb)
  have hProd:deriv D.ψ 0*deriv D.φ 0=1:=by
    have hD:HasDerivAt D.ψ (deriv D.ψ 0) (D.φ 0):=by
      rw[D.φ0];exact (D.ψd.differentiableAt ((L j).Uopen.mem_nhds h0U)).hasDerivAt
    have hF:HasDerivAt D.φ (deriv D.φ 0) 0:=
      (D.φd.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
    have hEq:(D.ψ∘D.φ)=ᶠ[𝓝 (0:ℂ)]id:=by
      filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz
      exact D.right z hz
    rw[←(hD.comp 0 hF).deriv,hEq.deriv_eq,deriv_id]
  have hN:=congrArg norm hProd
  rw[norm_mul,norm_one] at hN
  have hLow:b≤‖deriv D.φ 0‖:=by
    have h:=mul_le_mul_of_nonneg_right hBound (norm_nonneg (deriv D.φ 0))
    rw[hN] at h
    by_contra! hh
    have hh':(1/b)*‖deriv D.φ 0‖<(1/b)*b:=mul_lt_mul_of_pos_left hh (one_div_pos.2 hb)
    rw[one_div_mul_cancel hb.ne'] at hh'
    linarith
  refine ⟨hLow,?_⟩
  intro α hα
  let T:=(L j).target
  have hαB:‖α‖≤1/2:=mem_closedBall_zero_iff.1 hα
  have hSub:ball α (1/4)⊆ball (0:ℂ) 1:=by
    intro w hw
    rw[mem_ball_zero_iff]
    have hL:‖w‖≤‖w-α‖+‖α‖:=by simpa only[sub_add_cancel] using norm_add_le (w-α) α
    have hW:‖w-α‖<1/4:=by simpa only[mem_ball,dist_eq_norm] using hw
    linarith
  have hMapT:MapsTo T.φ (ball α (1/4)) (closedBall (T.φ α) (2*(max R 0+1))):=by
    intro z hz
    rw[mem_closedBall,dist_eq_norm]
    have hzC:=hCV j (T.φb.mapsTo (hSub hz))
    have hαC:=hCV j (T.φb.mapsTo (closedBall_subset_ball (by norm_num) hα))
    exact (norm_sub_le _ _).trans (by linarith[hR _ hzC,hR _ hαC,le_max_left R 0])
  have hDer:=Complex.norm_deriv_le_div_of_mapsTo_ball (T.φd.mono hSub) hMapT (by norm_num:0<(1/4:ℝ))
  exact hDer.trans (by dsimp[M];nlinarith)
end GeneralMultibrot.ActualPrimitiveUniformMovingFrameDerivative

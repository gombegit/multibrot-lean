/- Literal normalized Banach function at zero critical value has exact
order d; its actual composition with fixed univalent frame coordinates
has the same order. Actual norm closeness gives joint continuity
and uniform target-room estimates on compact source subdisks. -/
module
public import GeneralMultibrot.ActualPrimitiveCenterEvaluationResidual
public import GeneralMultibrot.FramedUnicriticalGerm
public import GeneralMultibrot.ActualGRHolomorphicDiskMotion

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Asymptotics
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveCenterEvaluationResidual
open GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualReturnDiskNormalForm
open TauCeti
namespace GeneralMultibrot.ActualPrimitiveCenterBanachOrderRoom
set_option maxHeartbeats 4200000
set_option autoImplicit false

theorem actual_zero_eval_tan_order {d:ℕ}(hd:0<d){X:Set ℂ}(hX:IsOpen X)
    (h0:(0:ℂ)∈X){q:Tan d X}(hq:ev0 h0 q=0):
    analyticOrderAt (fn q) 0=(d:ℕ∞):=by
  have hq0:fn q 0=0:=(ev0_fn hd h0 q).symm.trans hq
  have hN:=fn_nrm hd hX h0 q
  have hB:(fun z=>fn q z-z^d)=O[𝓝 (0:ℂ)] fun z:ℂ=>z^(d+1):=by
    simpa[Nrm,hq0] using hN
  have hL:(fun z=>fn q z-z^d)=o[𝓝 (0:ℂ)] fun z:ℂ=>z^d:=
    hB.trans_isLittleO (Asymptotics.isLittleO_pow_pow (Nat.lt_succ_self d))
  have hTheta:(fn q)=Θ[𝓝 (0:ℂ)] fun z:ℂ=>z^d:=by
    have hh:=hL.right_isTheta_add.symm
    change (fun z => fn q z - z^d + z^d) =Θ[𝓝 (0:ℂ)] (fun z:ℂ=>z^d) at hh
    simpa only[sub_add_cancel] using hh
  have hA:AnalyticAt ℂ (fn q) 0:=(fn_diff q).1.analyticAt (hX.mem_nhds h0)
  rw[hA.analyticOrderAt_eq_of_isTheta (analyticAt_id.pow d) hTheta]
  change analyticOrderAt ((id:ℂ→ℂ)^d) 0=(d:ℕ∞)
  simp[analyticOrderAt_pow analyticAt_id,analyticOrderAt_id]

theorem actual_tan_eval_joint_at {d:ℕ}{X:Set ℂ}(hX:IsOpen X)
    (q₀:Tan d X){z₀:ℂ}(hz₀:z₀∈X):
    ContinuousAt (fun w:Tan d X × ℂ=>fn w.1 w.2) (q₀,z₀):=by
  have hBase:ContinuousAt (fn q₀) z₀:=(fn_diff q₀).1.continuousOn.continuousAt (hX.mem_nhds hz₀)
  apply Metric.tendsto_nhds.2
  intro ε hε
  have h1:∀ᶠ w:Tan d X × ℂ in 𝓝 (q₀,z₀),‖w.1-q₀‖<ε/2:=by
    have hC:Continuous (fun w:Tan d X × ℂ=>‖w.1-q₀‖):=by fun_prop
    exact (hC.continuousAt (x:=(q₀,z₀))).eventually (Iio_mem_nhds (show ‖q₀-q₀‖ < ε/2 by simpa using half_pos hε))
  have h2:∀ᶠ w:Tan d X × ℂ in 𝓝 (q₀,z₀),dist (fn q₀ w.2) (fn q₀ z₀)<ε/2:=
    (hBase.tendsto.comp continuous_snd.continuousAt.tendsto).eventually (ball_mem_nhds _ (half_pos hε))
  have h3:∀ᶠ w:Tan d X × ℂ in 𝓝 (q₀,z₀),w.2∈X:=
    continuous_snd.continuousAt.eventually (hX.mem_nhds hz₀)
  filter_upwards[h1,h2,h3] with w hw₁ hw₂ hw₃
  change dist (fn w.1 w.2) (fn q₀ z₀)<ε
  calc
    _≤dist (fn w.1 w.2) (fn q₀ w.2)+dist (fn q₀ w.2) (fn q₀ z₀):=dist_triangle _ _ _
    _<ε:=by
      have hB:=fn_sub_le w.1 q₀ (subset_closure hw₃)
      rw[←dist_eq_norm] at hB
      linarith

def centerNormal {d:ℕ}{X:Set ℂ}{q₀:Tan d X}(L:Frame d (fn q₀))
    (q:Tan d X)(z:ℂ):ℂ:=L.target.ψ (fn q (L.source.φ z))

/-- On compact source coordinates, all sufficiently close actual Tan
maps stay in the same genuine reference target and their normalized
compositions converge uniformly to the exact reference power. -/
theorem actual_center_normal_room {d:ℕ}(hd:0<d){X:Set ℂ}(hX:IsOpen X)
    {q₀:Tan d X}(L:Frame d (fn q₀))(hUX:closure L.U⊆X)
    {r ε:ℝ}(hr:0<r)(hr1:r<1)(hε:0<ε):
    ∀ᶠ q in 𝓝 q₀,
      (∀z∈closedBall (0:ℂ) r,fn q (L.source.φ z)∈L.V)∧
      DifferentiableOn ℂ (centerNormal L q) (ball 0 r)∧
      (∀z∈closedBall (0:ℂ) r,‖centerNormal L q z-z^d*L.ω‖<ε):=by
  have hSub:closedBall (0:ℂ) r⊆ball 0 1:=closedBall_subset_ball hr1
  have hAll:∀ᶠ q in 𝓝 q₀,∀z∈closedBall (0:ℂ) r,
      fn q (L.source.φ z)∈L.V∧‖centerNormal L q z-z^d*L.ω‖<ε:=by
    apply (isCompact_closedBall (0:ℂ) r).eventually_forall_of_forall_eventually
    intro z hz
    have hZU:=L.source.φb.mapsTo (hSub hz)
    have hZX:=hUX (subset_closure hZU)
    have hZV:fn q₀ (L.source.φ z)∈L.V:=frame_maps hd L hZU
    have hPhi:ContinuousAt L.source.φ z:=
      L.source.φd.continuousOn.continuousAt (isOpen_ball.mem_nhds (hSub hz))
    have hJ:ContinuousAt (fun p:Tan d X × ℂ=>fn p.1 (L.source.φ p.2)) (q₀,z):=
      (actual_tan_eval_joint_at hX q₀ hZX).comp (f:=fun p:Tan d X × ℂ=>(p.1,L.source.φ p.2)) (x:=(q₀,z))
        (continuous_fst.continuousAt.prodMk (hPhi.comp (f:=Prod.snd) (x:=(q₀,z)) continuous_snd.continuousAt))
    have hM:ContinuousAt (fun p:Tan d X × ℂ=>centerNormal L p.1 p.2) (q₀,z):=
      (L.target.ψd.continuousOn.continuousAt (L.Vopen.mem_nhds hZV)).comp (x:=(q₀,z)) (f:=fun p:Tan d X × ℂ=>fn p.1 (L.source.φ p.2)) hJ
    have hR:‖centerNormal L q₀ z-z^d*L.ω‖=0:=by
      have hPower:L.ω*z^d∈ball (0:ℂ) 1:=by
        rw[mem_ball_zero_iff,norm_mul,L.phase,one_mul,norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 (hSub hz)) hd.ne'
      dsimp[centerNormal]
      rw[L.power z (hSub hz),L.target.right _ hPower,mul_comm L.ω,sub_self,norm_zero]
    exact (hJ.eventually (L.Vopen.mem_nhds hZV)).and
      (((hM.sub (show ContinuousAt (fun p:Tan d X × ℂ=>p.2^d*L.ω) (q₀,z) by fun_prop)).norm).eventually (Iio_mem_nhds (show ‖centerNormal L q₀ z-z^d*L.ω‖<ε by rw[hR];exact hε)))
  filter_upwards[hAll] with q hq
  refine ⟨fun z hz=>(hq z hz).1,?_,fun z hz=>(hq z hz).2⟩
  have hD:DifferentiableOn ℂ (fun z=>fn q (L.source.φ z)) (ball 0 r):=
    (fn_diff q).1.comp (L.source.φd.mono (ball_subset_ball hr1.le))
      (fun z hz=>hUX (subset_closure (L.source.φb.mapsTo (hSub (ball_subset_closedBall hz)))))
  exact L.target.ψd.comp hD (fun z hz=>(hq z (ball_subset_closedBall hz)).1)

end GeneralMultibrot.ActualPrimitiveCenterBanachOrderRoom

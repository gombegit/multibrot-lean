/- The genuine unrotated physical Fatou chart is conjugate to the
literal real-radius normalized circle return, with true multiplier
argument and true critical direction. Extension to the closed disk
is of the rational return, NOT of the physical Fatou chart. -/
module
public import GeneralMultibrot.UnboundedActualFamilyAccessData
public import GeneralMultibrot.UnboundedActualFamilyDiskSemi
public import GeneralMultibrot.UnboundedActualSiblingMarkedProduct
public import GeneralMultibrot.UnboundedSiblingBlaschkeFixedGeometry
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.CriticalValueBlaschkeMotion
open UnboundedActualSiblingMarkedProduct UnboundedSiblingBlaschkePolynomials
open UnboundedSiblingBlaschkeModel UnboundedSiblingRootProduct ActualBasinBlaschke
open BasinBlaschkeReal BasinCriticalRadius UnboundedComplexTransfer
set_option maxHeartbeats 2000000

theorem Family.return_continuous_closed {d p:ℕ} (hd:2≤d) {H:Set ℂ}(F:Family d p H)(s:H):
    ContinuousOn (F.returnMap s) (closedBall 0 1):=by
  intro z hz
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hz) with h|h
  · exact ((F.disk_holo hd s).continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h))).continuousWithinAt
  · have hC:ContinuousAt (fun z:ℂ=>(s,z)) z:=continuousAt_const.prodMk continuousAt_id
    have h' := (F.return_joint_local hd s h).1
    exact (ContinuousAt.comp (g:=fun p:H × ℂ =>F.returnMap p.1 p.2) (f:=fun z:ℂ=>(s,z)) h' hC).continuousWithinAt

theorem Family.normalized_closed_product {k p:ℕ} (hk:0<k) {H:Set ℂ}(F:Family (k+1) p H)
    (s:H) (hμ:cycleMultiplier (k+1) (s:ℂ) (F.a s) p≠0):
    ∃ (η:ℂ) (P:Product k),‖η‖=1 ∧ 0<‖F.u s‖ ∧ ‖F.u s‖<1 ∧
      η=F.u s/‖F.u s‖ ∧ P.μ=cycleMultiplier (k+1) (s:ℂ) (F.a s) p ∧
      ‖P.μ‖=criticalMultiplier (k+1) ‖F.u s‖ ∧
      (∀ j,P.a j=rootZero ‖F.u s‖ (ω j.succ)) ∧
      (∀ z∈closedBall (0:ℂ) 1,P.B z=(P.μ/‖P.μ‖)*complexReturn (k+1) (‖F.u s‖:ℂ) z) ∧
      (∀ z∈closedBall (0:ℂ) 1,F.returnMap s (η*z)=η*P.B z) := by
  have hd:2≤k+1:=by omega
  obtain ⟨η,κ,hη,hκ,hu0,hu1,hNorm,hU,hκEq,P,hPmu,hZeros,hPB,hSemi⟩:=
    actual_family_marked_product hk F s hμ
  have hηEq:η=F.u s/‖F.u s‖:=(eq_div_iff (by exact_mod_cast hu0.ne')).2 hU.symm
  have hInside:EqOn (fun z:ℂ=>F.returnMap s (η*z)) (fun z=>η*P.B z) (ball 0 1):=by
    intro z hz
    have hηz:η*z∈ball (0:ℂ) 1:=by rw [mem_ball_zero_iff,norm_mul,hη,one_mul];exact mem_ball_zero_iff.1 hz
    have hPz:P.B z∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 ((P.B_inside_le hk (mem_ball_zero_iff.1 hz)).trans_lt (mem_ball_zero_iff.1 hz))
    have hηP:η*P.B z∈ball (0:ℂ) 1:=by rw [mem_ball_zero_iff,norm_mul,hη,one_mul];exact mem_ball_zero_iff.1 hPz
    apply (F.G s).ψbij.injOn (F.disk_maps hd s hηz) hηP
    rw [←F.disk_semi hd s _ hηz]
    exact hSemi z hz
  have hCL:ContinuousOn (fun z=>F.returnMap s (η*z)) (closedBall 0 1):=
    (F.return_continuous_closed hd s).comp (by fun_prop) (fun z hz=>by
      rw [mem_closedBall_zero_iff,norm_mul,hη,one_mul];exact mem_closedBall_zero_iff.1 hz)
  have hPcont(z:ℂ)(hz:z∈closedBall (0:ℂ) 1):ContinuousAt P.B z:=by
    have hD: (P.D 1).eval z≠0:=P.D_closed_ne hk (mem_closedBall_zero_iff.1 hz) 1
    have he:∀ᶠ w in 𝓝 z,(P.D 1).eval w≠0:=(P.D 1).continuous.continuousAt.eventually_ne hD
    have hEq:P.B=ᶠ[𝓝 z] fun w=>(P.N 1).eval w/(P.D 1).eval w:=
      he.mono fun w hw=>by simpa only [iterate_one] using P.eval_iterate 1 w hw
    exact ((P.N 1).continuous.continuousAt.div (P.D 1).continuous.continuousAt hD).congr hEq.symm
  have hCR:ContinuousOn (fun z=>η*P.B z) (closedBall 0 1):=
    fun z hz=>(continuousAt_const.mul (hPcont z hz)).continuousWithinAt
  have hClosed:EqOn (fun z:ℂ=>F.returnMap s (η*z)) (fun z=>η*P.B z) (closedBall 0 1):=
    hInside.of_subset_closure hCL hCR ball_subset_closedBall (by rw [closure_ball (0:ℂ) (r:=1) (by norm_num)])
  exact ⟨η,P,hη,hu0,hu1,hηEq,hPmu,by rw [hPmu,hNorm],hZeros,
    fun z hz=>by rw [hPB z hz,hκEq,hPmu],hClosed⟩

end GeneralMultibrot.CriticalValueBlaschkeMotion

/-
Actual finite-center lifted arm family, including its canonical
physical cusp endpoints, exact puncture-chart correction on the
whole upper half-plane, and integer period coherence.
-/
module
public import GeneralMultibrot.UnboundedActualMarkedContactFamily
public import GeneralMultibrot.UnboundedActualArmCusp
public import GeneralMultibrot.UnboundedActualCuspEndpoint
public import GeneralMultibrot.UnboundedActualCenterAreaStep
public import GeneralMultibrot.UnboundedCenterIntegerIndex
public import GeneralMultibrot.UnboundedActualCenterSeparation

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedCenterGeometry
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedActualCenterSeparation
open GeneralMultibrot.UnboundedActualBasedReturn GeneralMultibrot.UnboundedActualArmCusp
open GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.UnboundedActualCuspCorrection GeneralMultibrot.UnboundedActualCuspPeriod
open GeneralMultibrot.UnboundedActualCenterAreaStep GeneralMultibrot.UnboundedCenterIntegerIndex
open GeneralMultibrot.UnboundedPunctureCharts
open Function.Periodic (qParam)
namespace GeneralMultibrot.UnboundedActualCenterCuspFamily
set_option maxHeartbeats 2000000

structure CuspTuple where
  A : ℂ→ℂ
  pe : ℂ→ℂ
  B : ℂ→ℂ
  τ : ℂ→ℂ
  η : ℂ
  ξ : ℂ
  y : ℝ

structure GoodCusp (d n:ℕ) (c:ℂ) (G:MarkedPhaseFamily d n c) (j:ℕ)
    (P:ℂ→ℂ) (T:CuspTuple):Prop where
  pe_chart:CuspChart (centerMarks d c) (orbitPoint d c 0 j) T.pe
  η_norm:‖T.η‖=1
  ξ_norm:‖T.ξ‖=1
  y_pos:0<T.y
  B_diff:DifferentiableOn ℂ T.B (ball 0 1)
  B_zero:T.B 0=orbitPoint d c 0 j
  τ_diff:DifferentiableOn ℂ T.τ (ball 0 1)
  τ_im:∀t∈ball (0:ℂ) 1,0≤(T.τ t).im
  phys:∀z∈U,P (cay T.η T.y z)=T.B (exp (K*z))
  cusp_identity:∀z∈U,P (cay T.η T.y z)=T.pe (T.ξ*exp (K*z))
  whole_arm:∀z∈U,P (cay T.η T.y (φ T.τ z))=G.H j (qParam 1 z)
  A_cont:ContinuousOn T.A H
  A_maps:∀z∈H,‖T.A z‖<1
  A_eq:∀z∈H,P (T.A z)=G.H j (exp (-z))
  A_zero:T.A 0=0
  A_real:∀s:ℝ,0<s→T.A ((2*Real.pi*s:ℝ):ℂ)=pt T.η T.y T.τ s

/-- Genuine puncture-coordinate tuple at one actual physical phase. -/
theorem actual_one_center_cusp {d n:ℕ} (hd:2≤d) (hn:2≤n) {c:ℂ}
    (hc:IsCenter d c n) (G:MarkedPhaseFamily d n c) {j:ℕ} (hj:j<n)
    {P:ℂ→ℂ} (hP:Univ (centerMarks d c)ᶜ P) (hP0:P 0=G.H j 1):
    ∃ T:CuspTuple,GoodCusp d n c G j P T:=by
  have hw:orbitPoint d c 0 j∈centerMarks d c:=⟨j,rfl⟩
  obtain ⟨pe,hpe⟩:=actual_cuspChart _ (centerMarks_finite hc) (centerMarks_nontrivial hd hc hn) _ hw
  obtain ⟨C,hC⟩:=G.chart j hj.le
  have hF:DifferentiableOn ℂ (G.H j) (ball 0 1):=hC.symm ▸ C.holo
  have hF0:G.H j 0=orbitPoint d c 0 j:=by rw [hC,C.base];rfl
  have hFd:deriv (G.H j) 0≠0:=by
    rw [hC]
    exact GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn isOpen_ball C.holo C.bijInner.injOn (mem_ball_self one_pos)
  have hFE:∀t∈ball (0:ℂ) 1,t≠0→G.H j t∉centerMarks d c:=fun t ht hne=>
    actual_phase_chart_avoids_marks_except_center hd hc G hj _ (ball_subset_closedBall ht) hne
  obtain ⟨A,hAc,hAm,hAe,hA0⟩:=actual_marked_access_based_lift hd hc G hj hP hP0
  let A₀:ℝ→ℂ:=fun s=>A ((2*Real.pi*s:ℝ):ℂ)
  have hsH:∀s:ℝ,0<s→((2*Real.pi*s:ℝ):ℂ)∈H:=by
    intro s hs
    change 0≤(((2*Real.pi*s:ℝ):ℂ)).re
    rw [ofReal_re];positivity
  have hA₀:ContinuousOn A₀ (Ioi 0):=hAc.comp (by fun_prop : ContinuousOn (fun s:ℝ=>((2*Real.pi*s:ℝ):ℂ)) (Ioi 0)) fun s hs=>hsH s hs
  have hA₀m:∀s>0,A₀ s∈ball (0:ℂ) 1:=fun s hs=>mem_ball_zero_iff.2 (hAm _ (hsH s hs))
  have hA₀e:∀s>0,P (A₀ s)=G.H j (tReal s):=by
    intro s hs
    change P (A ((2*Real.pi*s:ℝ):ℂ))=G.H j (tReal s)
    rw [hAe _ (hsH s hs)]
    congr 1
    unfold tReal
    congr 1
    push_cast;ring
  obtain ⟨η,y,B,τ,hη,hy,hBd,hB0,hBder,⟨ξ,hξ,hBdef⟩,hτd,hτim,hPhys,hWhole,hArm⟩:=
    actual_arm_cusp hP hpe hw hF hF0 hFd hFE hA₀ hA₀m hA₀e
  let T:CuspTuple:={A:=A,pe:=pe,B:=B,τ:=τ,η:=η,ξ:=ξ,y:=y}
  have hPhys':∀z∈U,P (cay η y z)=B (exp (K*z)):=fun z hz=>(hPhys z hz).2
  have hAll:∀z∈U,P (cay η y (φ τ z))=G.H j (qParam 1 z):=by
    intro z hz
    rw [hPhys' _ (φ_mem hτim hz)]
    have he:qParam 1 z=exp (K*z):=by unfold qParam K;norm_num
    have ht:qParam 1 z∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 (Function.Periodic.norm_qParam_lt_one one_pos hz)
    rw [φ,mul_add,exp_add,←he]
    exact hWhole _ ht
  refine ⟨T,⟨hpe,hη,hξ,hy,hBd,hB0,hτd,hτim,hPhys',?_,hAll,hAc,hAm,hAe,hA0,hArm⟩⟩
  intro z hz
  change P (cay η y z)=pe (ξ*exp (K*z))
  rw [hPhys' _ hz,hBdef]

/-- The actual lifted internal radial curve reaches its exact selected
cusp end, not merely a physical puncture. -/
theorem actual_cusp_arm_end_limit {η:ℂ} {y:ℝ} (hy:0<y)
    {τ:ℂ→ℂ} (hτ:∀t∈ball (0:ℂ) 1,0≤(τ t).im):
    Tendsto (pt η y τ) atTop (𝓝 η):=by
  let den:=fun s:ℝ=>Complex.I*(s:ℂ)+τ (tReal s)+I*(y:ℂ)
  have hden:∀s>0,s+y≤(den s).im:=by
    intro s hs
    have hh:=hτ _ (tReal_mem hs)
    dsimp [den]
    simp only [add_im,mul_im,I_re,I_im,ofReal_re,ofReal_im,zero_mul,one_mul,zero_add]
    linarith
  have hdenT:Tendsto den atTop (Bornology.cobounded ℂ):=by
    rw [←tendsto_norm_atTop_iff_cobounded]
    apply Filter.tendsto_atTop.2
    intro B
    filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop B] with s hs hB
    have hh:=hden s hs
    have hN: (den s).im≤‖den s‖:=(le_abs_self _).trans (abs_im_le_norm _)
    linarith
  have hInv:Tendsto (fun s=> (den s)⁻¹) atTop (𝓝 0):=tendsto_inv₀_cobounded.comp hdenT
  have hT:Tendsto (fun s=>η*(1-(2*I*(y:ℂ))*((den s)⁻¹))) atTop (𝓝 (η*(1-(2*I*(y:ℂ))*0))):=
    (tendsto_const_nhds.sub (hInv.const_mul _)).const_mul _
  simp only [mul_zero,sub_zero,mul_one] at hT
  refine hT.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  have hne:den s≠0:=fun h=>by have hh:=hden s hs;rw [h,zero_im] at hh;linarith
  unfold pt cay
  dsimp [den] at hne ⊢
  field_simp [hne]
  <;> ring

/-- Canonically choose all phase tuples on a finite period, then extend
by the actual integer-periodic index. This removes arbitrary varying
deck choices at congruent physical phases. -/
theorem actual_periodic_center_cusps {d n:ℕ} (hd:2≤d) (hn:2≤n) {c:ℂ}
    (hc:IsCenter d c n) (G:MarkedPhaseFamily d n c)
    {P:ℤ→ℂ→ℂ}
    (hP:∀i,Univ (centerMarks d c)ᶜ (P i))
    (hP0:∀i,P i 0=G.H (idx n i) 1)
    (hPidx:∀i,P ((idx n i:ℕ):ℤ)=P i):
    ∃ T:ℤ→CuspTuple,(∀i,GoodCusp d n c G (idx n i) (P i) (T i)) ∧
      (∀i,T (i+n)=T i):=by
  have hn0:0<n:=by omega
  have hidx:∀j<n,idx n (j:ℤ)=j:=by
    intro j hj
    have he:(idx n (j:ℤ):ℤ)=(j:ℤ):=by
      rw [idx_cast hn0]
      exact Int.emod_eq_of_lt (by exact_mod_cast (Nat.zero_le j)) (by exact_mod_cast hj)
    exact_mod_cast he
  have hT:∀j<n,∃ T:CuspTuple,GoodCusp d n c G j (P (j:ℤ)) T:=by
    intro j hj
    apply actual_one_center_cusp hd hn hc G hj (hP _)
    simpa [hidx j hj] using hP0 (j:ℤ)
  choose a ha using hT
  let T:ℤ→CuspTuple:=fun i=>a (idx n i) (idx_lt hn0 i)
  refine ⟨T,?_,?_⟩
  · intro i
    rw [←hPidx i]
    exact ha _ (idx_lt hn0 i)
  · intro i
    unfold T
    simp only [idx_period hn0]

end GeneralMultibrot.UnboundedActualCenterCuspFamily

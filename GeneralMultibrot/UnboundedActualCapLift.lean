/- Actual cap distance and deep side localization for the true
Multibrot dynamics. The geometric finite seed is explicit; all
degree-d covering transfers and boundary landing branches are actual. -/
module
public import GeneralMultibrot.ActualBasedOneRay
public import GeneralMultibrot.UnboundedActualBaseLogVariation
public import GeneralMultibrot.RigidityExteriorNormalization

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedPLYNetLoop (Sh S₀)
open GeneralMultibrot.UnboundedActualBaseLogVariation (exp_S₀)
open GeneralMultibrot.UnboundedPunctureCharts (lift_eq)
open GeneralMultibrot.ActualMovingDepthFamily GeneralMultibrot.ActualLogRayDepth
open GeneralMultibrot.ActualBasedRayTransfer GeneralMultibrot.ActualBasedOneRay
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.UnboundedActualCapLift
set_option maxHeartbeats 2500000

lemma exterior_avoids_preMarks {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (m:ℕ) {z:ℂ} (hz:0<greenPotential d c z):
    z∈(((criticalIter d c)^[m])⁻¹' centerMarks d c)ᶜ:=by
  intro hm
  obtain ⟨i,hi⟩:=hm
  change orbitPoint d c 0 i=(criticalIter d c)^[m] z at hi
  have h:greenPotential d c (orbitPoint d c 0 i)=0:=by
    change greenPotential d c ((criticalIter d c)^[i] 0)=0
    rw [greenPotential_iterate d hd,greenPotential_zero_of_mem hd hc.mem_multibrotSet,mul_zero]
  rw [hi,greenPotential_iterate d hd] at h
  exact (mul_pos (by positivity) hz).ne' h

/-- A true tiny equipotential cap of angular length at most its height
has actual lifted hyperbolic diameter at most four, in any premark
complement of any center, whatever d and the preimage depth. -/
theorem actual_cap_near {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p) (m:ℕ)
    {P:ℂ→ℂ} (hP:Univ (((criticalIter d c)^[m])⁻¹' centerMarks d c)ᶜ P)
    {s θ θ':ℝ} (hs:0<s) (h:|θ'-θ|≤s):
    Near P 4 (logRay d hd c (s+2*π*θ'*I)) (logRay d hd c (s+2*π*θ*I)):=by
  have hre:∀ t:ℝ,(s+2*π*t*I:ℂ).re=s:=by
    intro t
    rw [show (s+2*π*t*I:ℂ)=s+((2*π*t:ℝ):ℂ)*I by push_cast;ring,add_re,ofReal_re,mul_I_re,ofReal_im];ring
  set y:ℂ:=s+2*π*θ*I with hy
  set y':ℂ:=s+2*π*θ'*I with hy'
  have hyr:0<y.re:=by rw [hre];exact hs
  have hyr':0<y'.re:=by rw [hre];exact hs
  have hlt:∀ v∈ball (0:ℂ) 1,0<(hp y v).re:=fun v hv=>hp_re hyr (mem_ball1.mp hv)
  have h1e:∀ v∈ball (0:ℂ) 1,exp (hp y v)∈{z:ℂ|1<‖z‖}:=fun v hv=>by
    rw [Set.mem_ofPred_eq,norm_exp];exact Real.one_lt_exp_iff.2 (hlt v hv)
  have hd':DifferentiableOn ℂ (fun v=>logRay d hd c (hp y v)) (ball 0 1):=
    (RigidityExteriorNormalization.globalChi_holomorphic d hd hc.mem_multibrotSet).comp
      (fun v hv=>(hasDerivAt_hp y (mem_ball1.mp hv)).differentiableAt.cexp.differentiableWithinAt) h1e
  have hAvoid:∀ x:ℂ,0<x.re→logRay d hd c x∈(((criticalIter d c)^[m])⁻¹' centerMarks d c)ᶜ:=by
    intro x hx;apply exterior_avoids_preMarks hd hc m
    have hx':greenPotential d c 0<x.re:=by rw [greenPotential_zero_of_mem hd hc.mem_multibrotSet];exact hx
    rwa [logRay_potential hd hx']
  obtain ⟨u,hu,hPu⟩:=hP.surj (preMarks_finite hd hc _).isClosed.isOpen_compl
    (isPathConnected_compl (preMarks_finite hd hc _)).isConnected.isPreconnected _ (hAvoid y hyr)
  obtain ⟨T,k1,k2,k3,k4⟩:=hP.lift _ hd' (fun v hv=>hAvoid _ (hlt v hv)) 0 (mem_ball_self one_pos) u hu
    (by rw [hPu,hp_zero])
  have hv:=hpi_lt hyr hyr'
  refine ⟨T (hpi y y'),u,mem_ball1.mp (k2 (mem_ball1.mpr hv)),mem_ball1.mp hu,
    by rw [k3 _ (mem_ball1.mpr hv),hp_hpi hyr hyr'],hPu,?_⟩
  rw [←k4,dd_comm]
  refine (dd_map k1 k2 (by simp) hv).trans ?_
  have hsq:‖hpi y y'‖^2≤(24/25)^2:=by
    have e1:y'-y=((2*π*(θ'-θ):ℝ):ℂ)*I:=by rw [hy,hy'];push_cast;ring
    have e2:y'+conj y=((2*s:ℝ):ℂ)+((2*π*(θ'-θ):ℝ):ℂ)*I:=by
      apply Complex.ext <;> simp [hy,hy'] <;> ring
    rw [hpi,norm_div,div_pow,e1,e2,Complex.sq_norm,Complex.sq_norm,Complex.normSq_add_mul_I,Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_I,mul_one]
    have h3:(θ'-θ)^2≤s^2:=by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have h4:π^2≤10:=by nlinarith [Real.pi_lt_d2,Real.pi_pos]
    rw [div_le_iff₀ (by positivity)]
    have h5:π^2*(θ'-θ)^2≤10*s^2:=mul_le_mul h4 h3 (sq_nonneg _) (by norm_num)
    nlinarith
  have hr:‖hpi y y'‖≤24/25:=le_of_sq_le_sq hsq (by norm_num)
  rw [dd,pd_zero,Real.log_le_iff_le_exp (div_pos (by linarith [norm_nonneg (hpi y y')]) (by linarith))]
  rw [div_le_iff₀ (by linarith)]
  have h6:(49:ℝ)≤Real.exp 4:=by
    have h7:(2.7:ℝ)≤Real.exp 1:=by linarith [Real.exp_one_gt_d9]
    calc (49:ℝ)≤2.7^4:=by norm_num
      _≤Real.exp 1^4:=by gcongr
      _=Real.exp 4:=by rw [←Real.exp_nat_mul];norm_num
  nlinarith [norm_nonneg (hpi y y')]

/-- True preimage ray side is within the same distance of a deep
spoke as its projected based lift is of the base arm. Both physical
ray and physical spoke are checked by unique covering lift. -/
theorem actual_deep_side_near {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c) {j:ℕ} (hj:j<p) (h:ℕ)
    {Q A:ℂ→ℂ} (hQ:Univ (centerMarks d c)ᶜ Q)
    (hAc:ContinuousOn A H) (hAm:∀ y∈H,‖A y‖<1)
    (hAe:∀ y∈H,Q (A y)=G.H j (exp (-y)))
    {P:ℂ→ℂ} (hP:Univ (((criticalIter d c)^[h*p])⁻¹' centerMarks d c)ᶜ P)
    {ζ:ℂ} (hζ:ζ^(d^h)=1) {y₀:ℂ} (hy₀:y₀∈H) (θ:ℝ)
    (hland:Tendsto (dynamicalDepthPoint d hd c θ) atTop (𝓝 (G.H j (ζ*exp (-y₀/((d^h:ℕ):ℂ))))))
    {L:ℝ→ℂ} (hLc:Continuous L) (hL0:Tendsto L atTop (𝓝 (A y₀)))
    (hL:∀ t:ℝ,L t∈ball (0:ℂ) 1∧Q (L t)=dynamicalDepthPoint d hd c ((d:ℝ)^(h*p)*θ) t)
    {s ρ:ℝ} (hSeed:∃ t∈Icc (0:ℝ) (Real.log 2),dd (L s) (A t)≤ρ):
    ∃ b∈Sh (d^h),Near P ρ (dynamicalDepthPoint d hd c θ (s+(h*p:ℕ))) (G.H j b):=by
  let m:=h*p
  let P₁:ℂ→ℂ:=fun z=>(iteratedPolynomial d c m).eval (P z)
  have hP₁:Univ (centerMarks d c)ᶜ P₁:=actual_iterate_univ hd hc _ hP
  obtain ⟨B,hBc,hBm,hBe,hBiso⟩:=actual_root_spoke_lift hd hc G hj h hQ hAc hAm hAe hP hζ
  have hPow:∀ y∈H,P₁ (B y)=Q (A y):=by
    intro y hy
    have hM:0<d^h:=by positivity
    have hζn:‖ζ‖=1:=Complex.norm_eq_one_of_pow_eq_one hζ hM.ne'
    have hb:‖ζ*exp (-y/((d^h:ℕ):ℂ))‖≤1:=by
      rw [norm_mul,hζn,one_mul,norm_exp,Real.exp_le_one_iff,div_natCast_re,neg_re]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy) (by positivity)
    dsimp [P₁,m]
    rw [iteratedPolynomial_eval,hBe y hy,actual_phase_power_return hd hc G hj h hb,root_spoke_power hM hζ,hAe y hy]
  obtain ⟨T,hTd,hTm,hTe,hT0,hTiso⟩:=transfer hQ hP₁ (hAm y₀ hy₀) (hBm y₀ hy₀) (hPow y₀ hy₀)
  have hTA:∀ y∈H,T (A y)=B y:=lift_eq Hconvex.isPreconnected
    (hTd.continuousOn.comp hAc (fun y hy=>mem_ball1.mpr (hAm y hy))) hBc
    (fun y hy=>hP₁.inj_near (mem_ball1.mp (hTm (mem_ball1.mpr (hAm y hy)))))
    (fun y hy=>by rw [hTe _ (hAm y hy),hPow y hy]) hy₀ hT0
  let F:ℝ→ℂ:=fun t=>P (T (L t))
  let E:ℝ→ℂ:=fun t=>dynamicalDepthPoint d hd c θ (t+(m:ℝ))
  have hFc:Continuous F:=continuousOn_univ.mp
    (hP.diff.continuousOn.comp (hTd.continuousOn.comp hLc.continuousOn (fun t _=>(hL t).1)) (fun t _=>hTm (hL t).1))
  have hEc:Continuous E:=(depthPoint_continuous hd hc.mem_multibrotSet θ).comp (continuous_id.add continuous_const)
  have hFe:∀ t:ℝ,(criticalIter d c)^[m] (F t)=Q (L t):=by
    intro t
    have :=hTe _ (mem_ball1.mp (hL t).1)
    dsimp [P₁] at this
    rw [iteratedPolynomial_eval] at this
    exact this
  have hEe:∀ t:ℝ,(criticalIter d c)^[m] (E t)=Q (L t):=by
    intro t
    have hpos:greenPotential d c 0<(d:ℝ)^(-(t+(m:ℝ))):=by
      rw [greenPotential_zero_of_mem hd hc.mem_multibrotSet];positivity
    change (criticalIter d c)^[m] (dynamicalDepthPoint d hd c θ (t+(m:ℝ)))=Q (L t)
    rw [depthPoint_iterate hd hpos m,add_sub_cancel_right,(hL t).2]
  have hFlim:Tendsto F atTop (𝓝 (G.H j (ζ*exp (-y₀/((d^h:ℕ):ℂ))))):=by
    have hTlim:=(hTd.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball1.mpr (hAm y₀ hy₀)))).tendsto.comp hL0
    have hPlim:=(hP.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (hTm (mem_ball1.mpr (hAm y₀ hy₀))))).tendsto.comp hTlim
    rw [hTA y₀ hy₀,hBe y₀ hy₀] at hPlim
    exact hPlim
  have hElim:Tendsto E atTop (𝓝 (G.H j (ζ*exp (-y₀/((d^h:ℕ):ℂ))))):=
    hland.comp (tendsto_atTop_add_const_right _ (m:ℝ) tendsto_id)
  have hlocal:∀ t∈(univ:Set ℝ),∃ V,IsOpen V∧F t∈V∧InjOn ((criticalIter d c)^[m]) V:=by
    intro t _
    apply local_iterate_inj_of_avoids_marks hd c m
    rw [hFe];exact hQ.maps (hL t).1
  have hbaseAvoid:(criticalIter d c)^[m] (G.H j (ζ*exp (-y₀/((d^h:ℕ):ℂ))))∉centerMarks d c:=by
    rw [←hBe y₀ hy₀,←iteratedPolynomial_eval]
    change P₁ (B y₀)∉_
    exact hP₁.maps (mem_ball1.mpr (hBm y₀ hy₀))
  obtain ⟨V,hVo,hV,hVi⟩:=local_iterate_inj_of_avoids_marks hd c m hbaseAvoid
  obtain ⟨t,ht,ht'⟩:=((hFlim.eventually (hVo.mem_nhds hV)).and (hElim.eventually (hVo.mem_nhds hV))).exists
  have heq:F t=E t:=hVi ht ht' (by rw [hFe,hEe])
  have hFE:=lift_eq (q:=((criticalIter d c)^[m])) isPreconnected_univ hFc.continuousOn hEc.continuousOn hlocal
    (fun t _=>by rw [hFe,hEe]) (mem_univ _) heq
  obtain ⟨t,ht,hNear⟩:=hSeed
  have htH:(t:ℂ)∈H:=by simpa [H] using ht.1
  let b:=ζ*exp (-(t:ℂ)/((d^h:ℕ):ℂ))
  have hb:b∈Sh (d^h):=by
    change b^(d^h)∈S₀
    rw [show b=ζ*exp (-(t:ℂ)/((d^h:ℕ):ℂ)) from rfl,root_spoke_power (show 0<d^h by positivity) hζ]
    exact exp_S₀ ht.1 ht.2
  refine ⟨b,hb,T (L s),T (A t),mem_ball1.mp (hTm (hL s).1),mem_ball1.mp (hTm (mem_ball1.mpr (hAm _ htH))),?_,?_,?_⟩
  · exact hFE s (mem_univ _)
  · rw [hTA _ htH,hBe _ htH]
  · rw [hTiso _ _ (mem_ball1.mp (hL s).1) (hAm _ htH)]
    exact hNear

end GeneralMultibrot.UnboundedActualCapLift

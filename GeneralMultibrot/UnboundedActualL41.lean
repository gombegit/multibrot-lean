/- Actual parameter potential/first-visit estimate in the normalized
degree-d multiplier chart. This is the physical statement L4.1(a,b)
needed by the logarithmic equipotential-radius delay. -/
module
public import GeneralMultibrot.UnboundedActualFiniteVisitGap
public import GeneralMultibrot.UnboundedGlobalMarkedCollar
public import GeneralMultibrot.UnboundedAnnularNoncriticality
public import GeneralMultibrot.UnboundedPuncturedHalfplaneArea
@[expose] public section
noncomputable section
open Set Filter Topology Function Metric Complex
open GeneralMultibrot.UnboundedFiniteOrbitArea
open GeneralMultibrot.UnboundedActualFiniteVisitGap
open GeneralMultibrot.UnboundedGlobalMarkedCollar
open GeneralMultibrot.UnboundedChartCollarGlue
namespace GeneralMultibrot.UnboundedActualL41
set_option maxHeartbeats 3000000

lemma chart_eq_closed_disk {d n:ℕ} {c:ℂ} (A:HyperbolicMultiplierChart d n c)
    {Ψ F:ℂ→ℂ} {ε:ℝ} (hε:0<ε)
    (hΨ:AnalyticOnNhd ℂ Ψ (ball (0:ℂ) (1+ε))) (hEq:EqOn Ψ A.ψ (ball 0 1))
    (hF:ContinuousOn F (closedBall (0:ℂ) 1)) (hFE:EqOn F A.ψ (ball 0 1)):
    EqOn Ψ F (closedBall (0:ℂ) 1):=by
  intro w hw
  have hwΨ:w∈ball (0:ℂ) (1+ε):=mem_ball_zero_iff.2 (by have:=mem_closedBall_zero_iff.1 hw;linarith)
  have hwcl:w∈closure (ball (0:ℂ) 1):=by rwa [closure_ball _ (by norm_num:1≠(0:ℝ))]
  have : (𝓝[ball (0:ℂ) 1] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hwcl
  have h1:Tendsto Ψ (𝓝[ball (0:ℂ) 1] w) (𝓝 (Ψ w)):=
    (hΨ w hwΨ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2:Tendsto F (𝓝[ball (0:ℂ) 1] w) (𝓝 (F w)):=
    (hF w hw).tendsto.mono_left (nhdsWithin_mono _ ball_subset_closedBall)
  have he:Ψ=ᶠ[𝓝[ball (0:ℂ) 1] w] F:=
    (show ∀ᶠ x:ℂ in 𝓝[ball (0:ℂ) 1] w,x∈ball (0:ℂ) 1 from self_mem_nhdsWithin).mono
      (fun x hx=>(hEq hx).trans (hFE hx).symm)
  exact tendsto_nhds_unique (h1.congr' he) h2

lemma global_chart_parameter_bound {d n:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈attractingPeriodLocus d n)
    (A:HyperbolicMultiplierChart d n c) {Ψ:ℂ→ℂ} {ε C:ℝ}
    (hε:0<ε) (hC:0<C)
    (hΨ:AnalyticOnNhd ℂ Ψ (ball (0:ℂ) (1+ε))) (hEq:EqOn Ψ A.ψ (ball 0 1))
    (hDer:∀ w:ℂ,‖w‖≤1+ε/2→‖deriv Ψ w‖≤(4*C/ε)*‖deriv A.ψ 0‖):
    ∀ w:ℂ,‖w‖<1+min (ε/2) (ε/(16*C))→‖Ψ w‖≤3:=by
  obtain ⟨F,hF,hFE,hImage,_,_⟩:=A.continuous_closedDisk_extension hd hc
  have hEF:=chart_eq_closed_disk A hε hΨ hEq hF hFE
  have hBound:∀ w∈closedBall (0:ℂ) 1,‖Ψ w‖≤2:=by
    intro w hw
    rw [hEF hw]
    apply mem_closedBall_zero_iff.1
    apply multibrotSet_subset_closedBall hd
    apply hyperbolicComponent_closure_subset_multibrot hd c
    rw [←hImage]
    exact ⟨w,hw,rfl⟩
  have hA:∀ w∈ball (0:ℂ) 1,‖A.ψ w‖≤2:=fun w hw=>by rw [←hEq hw];exact hBound w (ball_subset_closedBall hw)
  have hMap:MapsTo A.ψ (ball (0:ℂ) 1) (closedBall (A.ψ 0) 4):=by
    intro w hw
    exact mem_closedBall_iff_norm.2 ((norm_sub_le _ _).trans (by linarith [hA w hw,hA 0 (mem_ball_self (by norm_num))]))
  have hAder:‖deriv A.ψ 0‖≤4:=by
    simpa using Complex.norm_deriv_le_div_of_mapsTo_ball A.ψ_analytic.differentiableOn hMap (by norm_num:0<(1:ℝ))
  intro w hw
  by_cases h:‖w‖≤1
  · exact (hBound w (mem_closedBall_zero_iff.2 h)).trans (by norm_num)
  · have hw1:1<‖w‖:=lt_of_not_ge h
    have hwne:w≠0:=norm_ne_zero_iff.1 (by linarith)
    obtain ⟨v,hv,hDist⟩:=radial_unit_distance hwne
    have hwR:‖w‖≤1+ε/2:=by linarith [(min_le_left (ε/2) (ε/(16*C)))]
    have hvR:‖v‖≤1+ε/2:=by linarith
    have hDer' : ∀ z∈closedBall (0:ℂ) (1+ε/2),‖deriv Ψ z‖≤16*C/ε:=by
      intro z hz
      calc
        _≤(4*C/ε)*‖deriv A.ψ 0‖:=hDer z (mem_closedBall_zero_iff.1 hz)
        _≤(4*C/ε)*4:=mul_le_mul_of_nonneg_left hAder (by positivity)
        _=16*C/ε:=by ring
    have hDiff:∀ z∈closedBall (0:ℂ) (1+ε/2),DifferentiableAt ℂ Ψ z:=by
      intro z hz
      exact (hΨ z (mem_ball_zero_iff.2 (by have:=mem_closedBall_zero_iff.1 hz;linarith))).differentiableAt
    have hNear:= (convex_closedBall (0:ℂ) (1+ε/2)).norm_image_sub_le_of_norm_deriv_le hDiff hDer' 
      (mem_closedBall_zero_iff.2 hvR) (mem_closedBall_zero_iff.2 hwR)
    rw [hDist,abs_of_pos (by linarith)] at hNear
    have hGap:‖w‖-1≤ε/(16*C):=by linarith [min_le_right (ε/2) (ε/(16*C))]
    have hNear1:‖Ψ w-Ψ v‖≤1:=hNear.trans (by
      calc
        _≤(16*C/ε)*(ε/(16*C)):=mul_le_mul_of_nonneg_left hGap (by positivity)
        _=1:=by field_simp [hε.ne',hC.ne'])
    have hTri := norm_add_le (Ψ w-Ψ v) (Ψ v)
    rw [sub_add_cancel] at hTri
    exact hTri.trans (by linarith [hBound v (mem_closedBall_zero_iff.2 hv.le)])

lemma actual_unit_chart_no_repetition {d:ℕ} (hd:2≤d)
    (hU:CuspUniformization) (hGB:GaussBonnet) {c z:ℂ} {n:ℕ}
    (hc:‖c‖≤3) (hz:PeriodicPointOfPeriod d c z n) (hμ:‖cycleMultiplier d c z n‖=1):
    ∀ N:ℕ,InjOn (fun i:ℕ=>orbitPoint d c 0 i) (Iic N):=by
  letI D:DynamicsDegree:=⟨d,hd⟩
  obtain ⟨a,ha,hGap⟩:=actual_finite_visit_log_gap (D:=D) hU hGB
  let l:=Function.minimalPeriod (criticalIter d c) z
  have hzL:ExactPeriodicPoint d c z l:=periodicPoint_minimalPeriod hz
  have hl:0<l:=hzL.1
  obtain ⟨k,hk⟩:l∣n:=(show IsPeriodicPt (criticalIter d c) n z from hz.2).minimalPeriod_dvd
  have hk0:0<k:=by
    by_contra! h
    have he:k=0:=by omega
    rw [he,mul_zero] at hk
    exact hz.1.ne' hk
  have hpow:=cycleMultiplier_period_mul hzL.periodic k
  rw [←hk] at hpow
  rw [hpow,norm_pow] at hμ
  have hUnit:‖cycleMultiplier d c z l‖=1:=
    (pow_left_inj₀ (norm_nonneg _) zero_le_one hk0.ne').1 (by simpa using hμ)
  let m:=cycleMultiplier d c z l
  have hm:m≠0:=norm_ne_zero_iff.1 (by simpa [m,hUnit])
  have hCycle:IsCycle c l z m:=⟨hl,hzL.2,deriv_iterate_eq_cycleMultiplier d c z l⟩
  intro N
  by_contra h
  let j:=N+2
  have hj:2≤j:=by dsimp [j];omega
  have hN:N≤j*l:=by calc N≤j:=by dsimp [j];omega
                                    _=j*1:=by simp
                                    _≤j*l:=Nat.mul_le_mul_left _ (by omega)
  have hBad:¬InjOn (fun i:ℕ=>(f c)^[i] 0) (Iic (j*l)):=fun hh=>h (hh.mono (Iic_subset_Iic.2 hN))
  have hG:=hGap c l j z m hc hj hm hCycle (Or.inl hBad)
  rw [show ‖m‖=1 from hUnit,Real.log_one] at hG
  have hj0:0<(j:ℝ):=by exact_mod_cast (show 0<j by omega)
  exact (not_le_of_gt (div_pos ha (pow_pos hj0 2))) hG

/-- All chart parameters in the same degree-uniform thin collar have
small actual escape potential and no early repeated critical orbit point.
The nonescape claim includes the neutral exceptional chart marks;
the repetition claim excludes only the center. -/
theorem actual_uniform_l41 {d:ℕ} (hd:2≤d):
    ∃ ε C σ:ℝ,0<ε∧0<C∧0<σ∧σ≤ε∧
      ∀ n:ℕ,∀ c:ℂ,c∈attractingPeriodLocus d n→∀ A:HyperbolicMultiplierChart d n c,
      ∃ Ψ:ℂ→ℂ,AnalyticOnNhd ℂ Ψ (ball (0:ℂ) (1+ε)) ∧ EqOn Ψ A.ψ (ball 0 1) ∧
        (∀ w∈ball (0:ℂ) (1+ε),‖Ψ w-A.ψ 0‖≤C*‖deriv A.ψ 0‖) ∧
        (∀ w:ℂ,‖w‖≤1+ε/2→‖deriv Ψ w‖≤(4*C/ε)*‖deriv A.ψ 0‖) ∧
        ∀ j:ℕ,2≤j→∀ w:ℂ,‖w‖<1+σ/(j:ℝ)^2→
          greenPotential d (Ψ w) 0 < (d:ℝ)^(-((j*n:ℕ):ℝ)) ∧
          (w≠0→InjOn (fun i:ℕ=>orbitPoint d (Ψ w) 0 i) (Iic (j*n))):=by
  classical
  letI D:DynamicsDegree:=⟨d,hd⟩
  let hU:=GeneralMultibrot.UnboundedPunctureCharts.actual_cuspUniformization
  let hGB:=GeneralMultibrot.UnboundedPuncturedHalfplaneArea.actual_GaussBonnet
  obtain ⟨a,ha,hGap⟩:=actual_finite_visit_log_gap (D:=D) hU hGB
  obtain ⟨ε,C,hε,hC,hCollar⟩:=actual_uniform_global_component_marked_collar hU hGB hd
    (GeneralMultibrot.UnboundedA2.actual_uniform_annular_noncriticality hd)
  let σ:=min (min (ε/2) (ε/(16*C))) (a/(d:ℝ))
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hσ:0<σ:=lt_min (lt_min (half_pos hε) (div_pos hε (by positivity))) (div_pos ha hdR)
  have hσR:σ≤min (ε/2) (ε/(16*C)):=min_le_left _ _
  have hσε:σ≤ε:=by linarith [hσR.trans (min_le_left (ε/2) (ε/(16*C)))]
  have hσa:σ≤a/(d:ℝ):=min_le_right _ _
  refine ⟨ε,C,σ,hε,hC,hσ,hσε,?_⟩
  intro n c hc A
  obtain ⟨Ψ,hΨ,hEq,hB,hDer,hMark⟩:=hCollar n c hc A
  obtain ⟨F,hF,hFE,hImg,_,hFMark⟩:=A.continuous_closedDisk_extension hd hc
  have hEF:=chart_eq_closed_disk A hε hΨ hEq hF hFE
  have hM:∀ w∈closedBall (0:ℂ) 1,Ψ w∈multibrotSet d:=by
    intro w hw;rw [hEF hw]
    apply hyperbolicComponent_closure_subset_multibrot hd c
    rw [←hImg];exact ⟨w,hw,rfl⟩
  refine ⟨Ψ,hΨ,hEq,hB,hDer,?_⟩
  intro j hj w hw
  have hjR:(2:ℝ)≤j:=by exact_mod_cast hj
  have hj0:0<(j:ℝ):=by linarith
  have hσj:σ/(j:ℝ)^2≤σ:=by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ)≤(j:ℝ)^2 by nlinarith) hσ.le]
  have hwB:w∈ball (0:ℂ) (1+ε):=mem_ball_zero_iff.2 (by linarith)
  have hc3:‖Ψ w‖≤3:=global_chart_parameter_bound hd hc A hε hC hΨ hEq hDer w (by linarith [hσj.trans hσR])
  have hGreen:0<(d:ℝ)^(-((j*n:ℕ):ℝ)):=Real.rpow_pos_of_pos hdR _
  by_cases hzero:w=0
  · subst w
    rw [greenPotential_zero_of_mem hd (hM _ (mem_closedBall_self (by norm_num)))]
    exact ⟨hGreen,by simp⟩
  by_cases hOne:w^(d-1)=1
  · have hwnpow:‖w‖^(d-1)=1:=by rw [←norm_pow,hOne,norm_one]
    have hwn:‖w‖=1:=by
      rcases lt_trichotomy ‖w‖ 1 with hlt|he|hgt
      · exact False.elim ((pow_lt_one₀ (norm_nonneg _) hlt (by omega:d-1≠0)).ne hwnpow)
      · exact he
      · exact False.elim ((one_lt_pow₀ hgt (by omega:d-1≠0)).ne' hwnpow)
    have hwD:w∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.2 hwn.le
    obtain ⟨z,hz,hμ⟩:=hFMark w hwD
    rw [←hEF hwD] at hz hμ
    rw [hOne] at hμ
    exact ⟨by rw [greenPotential_zero_of_mem hd (hM w hwD)];exact hGreen,
      fun _=>actual_unit_chart_no_repetition hd hU hGB hc3 hz (by rw [hμ,norm_one]) _⟩
  · obtain ⟨z,hz,hμ⟩:=hMark w hwB hOne
    let m:=cycleMultiplier d (Ψ w) z n
    have hm:m≠0:=by change cycleMultiplier d (Ψ w) z n≠0;rw [hμ];exact pow_ne_zero _ hzero
    have hCycle:IsCycle (Ψ w) n z m:=⟨hz.1,hz.2,deriv_iterate_eq_cycleMultiplier d (Ψ w) z n⟩
    have hUpper:Real.log ‖m‖<a/(j:ℝ)^2:=by
      have hwn:0<‖w‖:=norm_pos_iff.2 hzero
      have hL:=Real.log_le_sub_one_of_pos hwn
      have hD:((d-1:ℕ):ℝ)≤(d:ℝ):=by exact_mod_cast Nat.sub_le d 1
      have hD0:0<((d-1:ℕ):ℝ):=by exact_mod_cast (show 0<d-1 by omega)
      have hS:((d-1:ℕ):ℝ)*σ≤a:=by
        exact (mul_le_mul_of_nonneg_right hD hσ.le).trans (by
          have hh:σ*(d:ℝ)≤a:=(le_div_iff₀ hdR).1 hσa
          simpa [mul_comm] using hh)
      change Real.log ‖cycleMultiplier d (Ψ w) z n‖<_
      rw [hμ,norm_pow,Real.log_pow]
      calc
        _≤((d-1:ℕ):ℝ)*(‖w‖-1):=mul_le_mul_of_nonneg_left hL hD0.le
        _<((d-1:ℕ):ℝ)*(σ/(j:ℝ)^2):=mul_lt_mul_of_pos_left (by linarith) hD0
        _=(((d-1:ℕ):ℝ)*σ)/(j:ℝ)^2:=by ring
        _≤a/(j:ℝ)^2:=div_le_div_of_nonneg_right hS (by positivity)
    have hNot:¬(¬InjOn (fun i:ℕ=>(f (Ψ w))^[i] 0) (Iic (j*n)) ∨
      (D.val:ℝ)^(-((j*n:ℕ):ℝ))≤greenPotential D.val (Ψ w) 0):=
      fun hb=>(not_lt_of_ge (hGap (Ψ w) n j z m hc3 hj hm hCycle hb)) hUpper
    push_neg at hNot
    exact ⟨hNot.2,fun _=>hNot.1⟩

end GeneralMultibrot.UnboundedActualL41

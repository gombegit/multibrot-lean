/- Exact census model corridor with every nonboundary point having
a genuine attracting fixed point (not an unspecified attracting cycle).
Retains the independent whole frontier connectedness proof. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryCenterCorridor
public import GeneralMultibrot.ActualPrimitiveModelFrontierConnected

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveBoundaryCenterCorridor
open GeneralMultibrot.ActualPrimitiveModelFrontierConnected
namespace GeneralMultibrot.ActualPrimitiveBoundaryFixedModelCorridor
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem actual_positive_real_below_attracting_fixed {d:ℕ}(hd:2≤d){t R:ℝ}
    (ht:0≤t)(htR:t<R)(hM:(R:ℂ)∈multibrotSet d):
    ∃b:ℂ,PeriodicPointOfPeriod d (t:ℂ) b 1∧‖cycleMultiplier d (t:ℂ) b 1‖<1:=by
  obtain ⟨q,hq,hqF⟩:=actual_positive_real_fixed_of_mem hd (ht.trans htR.le) hM
  let F(x:ℝ):ℝ:=x-x^d
  have hFc:Continuous F:=by fun_prop
  have hF0:F 0=0:=by simp[F,zero_pow (by omega:d≠0)]
  have hFq:F q=R:=by dsimp[F];linarith
  obtain ⟨x,hx,hxF⟩:=intermediate_value_Icc hq hFc.continuousOn
    (show t∈Icc (F 0) (F q) by rw[hF0,hFq];exact ⟨ht,htR.le⟩)
  have hxq:x<q:=lt_of_le_of_ne hx.2 (fun he=>htR.ne (by rw[he,hFq] at hxF; exact hxF.symm))
  have hAttr:(d:ℝ)*x^(d-1)<1:=by
    by_contra! h
    let G(z:ℝ):ℝ:=z^d-z
    have hGd:Differentiable ℝ G:=by fun_prop
    have hMono:MonotoneOn G (Icc x q):=monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      hGd.continuous.continuousOn hGd.differentiableOn (by
        intro z hz
        have hzx:x≤z:=(interior_subset hz).1
        have hh:(d:ℝ)*x^(d-1)≤(d:ℝ)*z^(d-1):=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hzx _) (by positivity)
        have hGDer:HasDerivAt G ((d:ℝ)*z^(d-1)-1) z:=by
          exact (hasDerivAt_pow d z).sub (hasDerivAt_id' z)
        rw[hGDer.deriv]
        linarith)
    have hm:=hMono (left_mem_Icc.mpr hxq.le) (right_mem_Icc.mpr hxq.le) hxq.le
    dsimp[G] at hm
    dsimp[F] at hxF hFq
    linarith
  refine ⟨(x:ℂ),⟨by norm_num,?_⟩,?_⟩
  · change criticalIter d (t:ℂ) (x:ℂ)=(x:ℂ)
    rw[criticalIter,←ofReal_pow,←ofReal_add]
    exact_mod_cast (show x^d+t=x by dsimp[F] at hxF;linarith)
  · rw[cycleMultiplier_one,norm_mul,Complex.norm_natCast,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact hAttr

theorem actual_boundary_fixed_model_corridor {d:ℕ}(hd:2≤d):
    ∃Y:Set ℂ,IsCompact Y∧IsPreconnected Y∧(0:ℂ)∈Y∧frontier (multibrotSet d)⊆Y∧
      Y⊆multibrotSet d∧∀z∈Y,z∈frontier (multibrotSet d)∨(∃b:ℂ,PeriodicPointOfPeriod d z b 1∧‖cycleMultiplier d z b 1‖<1):=by
  let S:Set ℝ:={t|0≤t∧(t:ℂ)∈multibrotSet d}
  have hScl:IsClosed S:=(isClosed_le continuous_const continuous_id).inter
    ((isClosed_multibrotSet d).preimage Complex.continuous_ofReal)
  have hSb:IsBounded S:=isBounded_iff_forall_norm_le.2 ⟨2,fun t ht=>by
    have h:=multibrotSet_subset_closedBall hd ht.2
    simpa[mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs] using h⟩
  have hS:IsCompact S:=isCompact_of_isClosed_isBounded hScl hSb
  have hQuarter:(1/4:ℝ)∈S:=by
    refine ⟨by norm_num,closedBall_quarter_subset_multibrotSet hd ?_⟩
    rw[mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
  obtain ⟨R,hRS,hMax⟩:=hS.exists_isMaxOn ⟨1/4,hQuarter⟩ continuous_id.continuousOn
  have hR:0<R:=(by norm_num:0<(1/4:ℝ)).trans_le (hMax hQuarter)
  have hRM:(R:ℂ)∈multibrotSet d:=hRS.2
  have hRfr:(R:ℂ)∈frontier (multibrotSet d):=by
    change (R:ℂ)∈closure (multibrotSet d)\interior (multibrotSet d)
    rw[(isClosed_multibrotSet d).closure_eq]
    refine ⟨hRM,?_⟩
    intro hI
    obtain ⟨ε,hε,hBall⟩:=Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hI)
    have hPoint:((R+ε/2:ℝ):ℂ)∈ball (R:ℂ) ε:=by
      rw[mem_ball,dist_eq_norm,←ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      rw[show R+ε/2-R=ε/2 by ring,abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    have hRS':R+ε/2∈S:=⟨by linarith,hBall hPoint⟩
    have h : R+ε/2 ≤ R := hMax hRS'
    linarith
  let P:=(Complex.ofReal ''Icc (0:ℝ) R)
  let Y:=frontier (multibrotSet d)∪P
  have hPcomp:IsCompact P:=isCompact_Icc.image Complex.continuous_ofReal
  have hPc:IsPreconnected P:=(convex_Icc (0:ℝ) R).isPreconnected.image _ Complex.continuous_ofReal.continuousOn
  have hP0:(0:ℂ)∈P:=⟨0,⟨le_rfl,hR.le⟩,ofReal_zero⟩
  have hPR:(R:ℂ)∈P:=⟨R,⟨hR.le,le_rfl⟩,rfl⟩
  have hClass:∀z∈Y,z∈frontier (multibrotSet d)∨(∃b:ℂ,PeriodicPointOfPeriod d z b 1∧‖cycleMultiplier d z b 1‖<1):=by
    intro z hz
    rcases hz with hz|⟨t,ht,rfl⟩
    · exact Or.inl hz
    · by_cases he:t=R
      · rw[he];exact Or.inl hRfr
      · exact Or.inr (actual_positive_real_below_attracting_fixed hd ht.1 (lt_of_le_of_ne ht.2 he) hRM)
  refine ⟨Y,((isCompact_multibrotSet_of_two_le hd).of_isClosed_subset isClosed_frontier
      (isClosed_multibrotSet d).frontier_subset).union hPcomp,
    IsPreconnected.union' ⟨(R:ℂ),hRfr,hPR⟩ (actual_multibrot_frontier_preconnected hd) hPc,
    Or.inr hP0,subset_union_left,?_,hClass⟩
  intro z hz
  exact (hClass z hz).elim (fun h => (isClosed_multibrotSet d).frontier_subset h) (fun ⟨b,hp,hm⟩=>attracting_mem_multibrotSet hd ⟨1,b,hp,hm⟩)

end GeneralMultibrot.ActualPrimitiveBoundaryFixedModelCorridor

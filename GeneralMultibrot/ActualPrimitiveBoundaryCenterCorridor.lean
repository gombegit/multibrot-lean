/- Compact connected model corridor from every Multibrot boundary
label to the zero center, through genuinely attracting fixed points
only. Use the actual positive-real endpoint, not arbitrary interior
components or a hyperbolicity-density assumption. -/
module
public import GeneralMultibrot.ActualParameterBoettcher
public import GeneralMultibrot.JuliaConnectivity
public import GeneralMultibrot.ParameterPotentialTopology
public import GeneralMultibrot.ParameterFatou
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ParameterRaysCore
namespace GeneralMultibrot.ActualPrimitiveBoundaryCenterCorridor
set_option maxHeartbeats 3500000

theorem actual_parameter_boundary_preconnected {d:ℕ}(hd:2≤d):
    IsPreconnected (frontier (multibrotSet d)):=by
  obtain ⟨E,_,_⟩:=actual_exteriorData d hd
  have hdpos:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hLevels:∀t>0,IsPreconnected {c:ℂ|greenPotential d c 0=t}:=by
    intro t ht
    let S:=sphere (0:ℂ) (Real.exp ((d:ℝ)*t))
    have hS:S⊆E.chart.target:=by
      intro w hw
      rw[E.target_eq]
      have he:‖w‖=Real.exp ((d:ℝ)*t):=by simpa[S,mem_sphere,dist_zero_right] using hw
      change 1 < ‖w‖
      rw[he,Real.one_lt_exp_iff]
      exact mul_pos hdpos ht
    have hSc:IsPreconnected S:=isPreconnected_sphere (by rw[Complex.rank_real_complex];norm_num) _ _
    have hIm:=hSc.image E.chart.symm
      (E.chart.symm.continuousOn.mono (by rw[E.chart.symm_source];exact hS))
    have he:{c:ℂ|greenPotential d c 0=t}=E.chart.symm ''S:=by
      ext c
      constructor
      · intro hc
        have hOut:c∉multibrotSet d:=by
          intro h
          have hG:=greenPotential_zero_of_mem hd h
          change greenPotential d c 0=t at hc
          exact ht.ne' (hc.symm.trans hG)
        have hSrc:c∈E.chart.source:=by rw[E.source_eq];exact hOut
        have hR:E.chart c∈S:=by
          rw[show S=sphere (0:ℂ) (Real.exp ((d:ℝ)*t)) from rfl,mem_sphere,dist_zero_right,E.modulus_eq _ hOut]
          change greenPotential d c 0=t at hc
          rw[hc]
        exact ⟨E.chart c,hR,E.chart.left_inv hSrc⟩
      · rintro ⟨w,hw,rfl⟩
        have hSrc:E.chart.symm w∈E.chart.source:=E.chart.map_target (hS hw)
        have hOut:E.chart.symm w∉multibrotSet d:=by rwa[E.source_eq] at hSrc
        have hG:=E.modulus_eq _ hOut
        rw[E.chart.right_inv (hS hw)] at hG
        have hNorm:‖w‖=Real.exp ((d:ℝ)*t):=by simpa[S,mem_sphere,dist_zero_right] using hw
        rw[hG,Real.exp_eq_exp] at hNorm
        exact mul_left_cancel₀ hdpos.ne' hNorm
    rw[he]
    exact hIm
  have he:multibrotSet d={c:ℂ|greenPotential d c 0=0}:=by ext c;exact (greenPotential_zero_iff_mem hd).symm
  rw[he]
  exact JuliaConnectivity.frontier_preconnected_of_levels (continuous_parameterPotential d hd)
    (fun c=>greenPotential_nonneg d hd c 0) (isBounded_parameterPotential_sublevel hd) hLevels

/-- Positive real bounded critical orbit has a nonnegative real fixed
point, by monotone convergence of its actual critical orbit. -/
theorem actual_positive_real_fixed_of_mem {d:ℕ}(hd:2≤d){R:ℝ}(hR:0≤R)
    (hM:(R:ℂ)∈multibrotSet d):
    ∃x:ℝ,0≤x∧x^d+R=x:=by
  let u:ℕ→ℝ:=Nat.rec 0 (fun _ x=>x^d+R)
  have hU0(n:ℕ):0≤u n:=by induction n with |zero=>exact le_rfl|succ n ih=>exact add_nonneg (pow_nonneg ih _) hR
  have hUm:Monotone u:=monotone_nat_of_le_succ (fun n=>by
    induction n with
    |zero=>exact hU0 1
    |succ n ih=>
      change u n^d+R≤u (n+1)^d+R
      exact add_le_add_left (pow_le_pow_left₀ (hU0 n) ih d) R)
  have hEq(n:ℕ):Complex.ofReal (u n)=criticalOrbit d (R:ℂ) n:=by
    induction n with
    |zero=>simp[u,criticalOrbit]
    |succ n ih=>
      change ((u n^d+R:ℝ):ℂ)=criticalOrbit d (R:ℂ) (n+1)
      rw[criticalOrbit_succ]
      push_cast
      rw[ih]
  have hUb(n:ℕ):u n≤2:=by
    have h:‖criticalOrbit d (R:ℂ) n‖≤2:=(mem_multibrotSet_iff hd).1 hM n
    rw[←hEq n,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hU0 n)] at h
    exact h
  let x:=iSup u
  have hx:Tendsto u atTop (𝓝 x):=tendsto_atTop_ciSup hUm ⟨2,by rintro _ ⟨n,rfl⟩;exact hUb n⟩
  have hx0:0≤x:=ge_of_tendsto hx (Eventually.of_forall hU0)
  have hs:Tendsto (fun n:ℕ=>u (n+1)) atTop (𝓝 x):=hx.comp (tendsto_add_atTop_nat 1)
  have ht:Tendsto (fun n:ℕ=>u n^d+R) atTop (𝓝 (x^d+R)):=(hx.pow d).add_const R
  exact ⟨x,hx0,tendsto_nhds_unique ht hs⟩

/-- Every strictly smaller nonnegative real parameter than a positive
real member of M has an attracting fixed point. -/
theorem actual_positive_real_below_has_attracting {d:ℕ}(hd:2≤d){t R:ℝ}
    (ht:0≤t)(htR:t<R)(hM:(R:ℂ)∈multibrotSet d):HasAttractingCycle d (t:ℂ):=by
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
  refine ⟨1,(x:ℂ),⟨by norm_num,?_⟩,?_⟩
  · change criticalIter d (t:ℂ) (x:ℂ)=(x:ℂ)
    rw[criticalIter,←ofReal_pow,←ofReal_add]
    exact_mod_cast (show x^d+t=x by dsimp[F] at hxF;linarith)
  · rw[cycleMultiplier_one,norm_mul,Complex.norm_natCast,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact hAttr

theorem actual_boundary_center_compact_corridor {d:ℕ}(hd:2≤d):
    ∃Y:Set ℂ,IsCompact Y∧IsPreconnected Y∧(0:ℂ)∈Y∧frontier (multibrotSet d)⊆Y∧
      Y⊆multibrotSet d∧∀z∈Y,z∈frontier (multibrotSet d)∨HasAttractingCycle d z:=by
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
    have h:=hMax hRS'
    change R+ε/2≤R at h
    linarith
  let P:=(Complex.ofReal ''Icc (0:ℝ) R)
  let Y:=frontier (multibrotSet d)∪P
  have hPcomp:IsCompact P:=isCompact_Icc.image Complex.continuous_ofReal
  have hPc:IsPreconnected P:=(convex_Icc (0:ℝ) R).isPreconnected.image _ Complex.continuous_ofReal.continuousOn
  have hP0:(0:ℂ)∈P:=⟨0,⟨le_rfl,hR.le⟩,ofReal_zero⟩
  have hPR:(R:ℂ)∈P:=⟨R,⟨hR.le,le_rfl⟩,rfl⟩
  have hClass:∀z∈Y,z∈frontier (multibrotSet d)∨HasAttractingCycle d z:=by
    intro z hz
    rcases hz with hz|⟨t,ht,rfl⟩
    · exact Or.inl hz
    · by_cases he:t=R
      · rw[he];exact Or.inl hRfr
      · exact Or.inr (actual_positive_real_below_has_attracting hd ht.1 (lt_of_le_of_ne ht.2 he) hRM)
  refine ⟨Y,((isCompact_multibrotSet_of_two_le hd).of_isClosed_subset isClosed_frontier
      (isClosed_multibrotSet d).frontier_subset).union hPcomp,
    IsPreconnected.union' ⟨(R:ℂ),hRfr,hPR⟩ (actual_parameter_boundary_preconnected hd) hPc,
    Or.inr hP0,subset_union_left,?_,hClass⟩
  intro z hz
  exact (hClass z hz).elim (fun h => (isClosed_multibrotSet d).frontier_subset h)
    (fun h => attracting_mem_multibrotSet hd h)
end GeneralMultibrot.ActualPrimitiveBoundaryCenterCorridor

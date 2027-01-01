/-
Actual local uniqueness of a neutral periodic multiplier's parameter.
This prepares injectivity on the boundary of the hyperbolic multiplier chart.
-/
module

public import GeneralMultibrot.SatelliteChildPeriod
public import GeneralMultibrot.UnboundedSatelliteChildChart

@[expose] public section

open Set Filter Topology Metric Function Complex
open scoped BigOperators

namespace GeneralMultibrot.LocalPeriodicMultiplier
open GeneralMultibrot.SatelliteMultiplicity GeneralMultibrot.ParabolicMultiplicity

/-- Polynomial factor between the fixed-point equations of an m-return and its l-th iterate. -/
noncomputable def iterateFixedFactor (d m : ℕ) (c w : ℂ) : ℕ→ℂ
  | 0 => 0
  | l+1 => 1+iterateFixedFactor d m c w l*
      orbitInitialDifference d c (orbitPoint d c w (m*l)) w m

theorem iterate_fixed_factor (d m l : ℕ) (c w : ℂ) :
    orbitPoint d c w (m*l)-w=(orbitPoint d c w m-w)*iterateFixedFactor d m c w l := by
  induction l with
  | zero => simp [iterateFixedFactor]
  | succ l ih =>
    rw [Nat.mul_succ,Nat.add_comm (m*l) m,orbitPoint_add,iterateFixedFactor]
    have h := orbitPoint_initial_difference d m c (orbitPoint d c w (m*l)) w
    rw [ih] at h
    linear_combination h

/-- The iterate factor at a genuine fixed point of the base return with unit multiplier is l. -/
theorem iterateFixedFactor_at_unit {d m : ℕ} {c z : ℂ}
    (hp : PeriodicPointOfPeriod d c z m) (hm : cycleMultiplier d c z m=1) (l : ℕ) :
    iterateFixedFactor d m c z l=(l:ℂ) := by
  induction l with
  | zero => simp [iterateFixedFactor]
  | succ l ih =>
    have hf : orbitPoint d c z (m*l)=z := by
      simpa only [orbitPoint,Function.iterate_mul] using
        (Function.iterate_fixed (show (criticalIter d c)^[m] z=z from hp.2) l)
    rw [iterateFixedFactor,hf,orbitInitialDifference_diag,hm,ih,mul_one,Nat.cast_succ,add_comm]

theorem continuous_iterateFixedFactor_joint (d m l : ℕ) :
    Continuous (fun v : ℂ × ℂ=>iterateFixedFactor d m v.1 v.2 l) := by
  induction l with
  | zero => exact continuous_const
  | succ l ih =>
    have h := (continuous_orbitInitialDifference_joint d m).comp
      (continuous_fst.prodMk ((continuous_orbitPoint_joint d (m*l)).prodMk continuous_snd))
    exact continuous_const.add (ih.mul h)

/-- Near a tangent fixed point no new periodic points of a specified iterate can appear
outside the already fixed base return. This is an exact nonzero divided difference argument. -/
theorem eventual_iterate_unit_reduction {d m l : ℕ} (hl : 0<l) {c z : ℂ}
    (hp : PeriodicPointOfPeriod d c z m) (hm : cycleMultiplier d c z m=1) :
    ∀ᶠ v in 𝓝 (c,z),orbitPoint d v.1 v.2 (m*l)=v.2 → orbitPoint d v.1 v.2 m=v.2 := by
  have h0 : iterateFixedFactor d m c z l≠0 := by
    rw [iterateFixedFactor_at_unit hp hm]
    exact Nat.cast_ne_zero.mpr hl.ne'
  have hn : ∀ᶠ v in 𝓝 (c,z),iterateFixedFactor d m v.1 v.2 l≠0 :=
    (continuous_iterateFixedFactor_joint d m l).continuousAt.preimage_mem_nhds
      (isOpen_ne.mem_nhds h0)
  filter_upwards [hn] with v hn hv
  have he := iterate_fixed_factor d m l v.1 v.2
  rw [hv,sub_self] at he
  exact sub_eq_zero.mp ((mul_eq_zero.1 he.symm).resolve_right hn)

/-- Near a transverse dynamical root every periodic point lies on the actual moving branch. -/
theorem eventual_periodic_point_eq_branch {d n : ℕ} {c z : ℂ} {ψ : ℂ→ℂ}
    (hψ0 : ψ c=z) (hψ : ContinuousAt ψ c)
    (hfix : ∀ᶠ t in 𝓝 c,orbitPoint d t (ψ t) n=ψ t)
    (hm : cycleMultiplier d c z n≠1) :
    ∀ᶠ v in 𝓝 (c,z),orbitPoint d v.1 v.2 n=v.2→v.2=ψ v.1 := by
  have h0 : orbitInitialDifference d c z z n≠1 := by rw [orbitInitialDifference_diag];exact hm
  have hpair : Tendsto (fun v : ℂ × ℂ=>(v.1,(v.2,ψ v.1))) (𝓝 (c,z)) (𝓝 (c,(z,z))) := by
    refine continuous_fst.continuousAt.tendsto.prodMk_nhds
      (continuous_snd.continuousAt.tendsto.prodMk_nhds ?_)
    rw [← hψ0]
    exact hψ.tendsto.comp continuous_fst.continuousAt.tendsto
  have hn : ∀ᶠ v : ℂ × ℂ in 𝓝 (c,z),orbitInitialDifference d v.1 v.2 (ψ v.1) n≠1 :=
    ((continuous_orbitInitialDifference_joint d n).continuousAt.tendsto.comp hpair).eventually_ne h0
  have hfix' : ∀ᶠ v : ℂ × ℂ in 𝓝 (c,z),orbitPoint d v.1 (ψ v.1) n=ψ v.1 :=
    (show Tendsto (Prod.fst : ℂ × ℂ→ℂ) (𝓝 (c,z)) (𝓝 c) from continuous_fst.continuousAt.tendsto).eventually hfix
  filter_upwards [hn,hfix'] with v hn hf hv
  have he := orbitPoint_initial_difference d n v.1 v.2 (ψ v.1)
  rw [hv,hf] at he
  have h : (v.2-ψ v.1)*(orbitInitialDifference d v.1 v.2 (ψ v.1) n-1)=0 := by
    linear_combination -he
  exact sub_eq_zero.mp ((mul_eq_zero.1 h).resolve_right (sub_ne_zero.mpr hn))

/-- Joint continuity of the exact parameter divided difference. -/
theorem continuous_orbitParameterDifference_joint (d n : ℕ) :
    Continuous (fun v : ℂ × (ℂ × ℂ)=>orbitParameterDifference d v.1 v.2.1 v.2.2 n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have ha : Continuous (fun v : ℂ × (ℂ × ℂ)=>orbitPoint d v.1 v.2.2 n) :=
      (continuous_orbitPoint_joint d n).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    have hb : Continuous (fun v : ℂ × (ℂ × ℂ)=>orbitPoint d v.2.1 v.2.2 n) :=
      (continuous_orbitPoint_joint d n).comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_snd))
    exact (ih.mul (continuous_finsetSum _ fun j _=>(ha.pow j).mul (hb.pow _))).add continuous_const

/-- Near a transverse parameter root every periodic solution satisfies the actual
analytic parameter graph, by its nonzero parameter divided difference. -/
theorem eventual_parameter_eq_branch {d n : ℕ} {c z : ℂ} {χ : ℂ→ℂ}
    (hχ0 : χ z=c) (hχ : ContinuousAt χ z)
    (hfix : ∀ᶠ w in 𝓝 z,orbitPoint d (χ w) w n=w)
    (hm : parameterSlope d c z n≠0) :
    ∀ᶠ v in 𝓝 (c,z),orbitPoint d v.1 v.2 n=v.2→v.1=χ v.2 := by
  have h0 : orbitParameterDifference d c c z n≠0 := by rw [orbitParameterDifference_diag];exact hm
  have hlim' : Tendsto (fun v : ℂ × ℂ=>χ v.2) (𝓝 (c,z)) (𝓝 c) := by
    rw [← hχ0];exact hχ.tendsto.comp continuous_snd.continuousAt.tendsto
  have hpair : Tendsto (fun v : ℂ × ℂ=>(v.1,(χ v.2,v.2))) (𝓝 (c,z)) (𝓝 (c,(c,z))) :=
    continuous_fst.continuousAt.tendsto.prodMk_nhds (hlim'.prodMk_nhds continuous_snd.continuousAt.tendsto)
  have hn : ∀ᶠ v : ℂ × ℂ in 𝓝 (c,z),orbitParameterDifference d v.1 (χ v.2) v.2 n≠0 :=
    ((continuous_orbitParameterDifference_joint d n).continuousAt.tendsto.comp hpair).eventually_ne h0
  have hfix' : ∀ᶠ v : ℂ × ℂ in 𝓝 (c,z),orbitPoint d (χ v.2) v.2 n=v.2 :=
    (show Tendsto (Prod.snd : ℂ × ℂ→ℂ) (𝓝 (c,z)) (𝓝 z) from continuous_snd.continuousAt.tendsto).eventually hfix
  filter_upwards [hn,hfix'] with v hn hf hv
  have he := orbitPoint_parameter_difference d n v.1 (χ v.2) v.2
  rw [hv,hf,sub_self] at he
  exact sub_eq_zero.mp ((mul_eq_zero.1 he.symm).resolve_right hn)


/-- A holomorphic germ with nonzero derivative is genuinely injective on a neighborhood. -/
theorem exists_nhds_injOn {f : ℂ→ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f x) (hd : deriv f x≠0) :
    ∃ U∈𝓝 x,InjOn f U := by
  let I := hf.hasStrictDerivAt.localInverse f (deriv f x) x hd
  have h := hf.hasStrictDerivAt.eventually_left_inverse hd
  refine ⟨{w | I (f w)=w},h,?_⟩
  intro a ha b hb he
  change I (f a)=a at ha
  change I (f b)=b at hb
  rw [← ha,← hb,he]

/-- The derivative of the multiplier along the parameter graph of a genuine
parabolic cycle is the actual dynamical second derivative, since χ′=0. -/
theorem parabolic_branch_multiplier_deriv_ne_zero {d p : ℕ} (hd : 2≤d)
    {c z : ℂ} (hz : ExactPeriodicPoint d c z p) (hm : cycleMultiplier d c z p=1)
    {χ : ℂ→ℂ} (hχ0 : χ z=c) (hχ : AnalyticAt ℂ χ z)
    (hfix : ∀ᶠ w in 𝓝 z,orbitPoint d (χ w) w p=w) :
    deriv (fun w=>cycleMultiplier d (χ w) w p) z≠0 := by
  have hSlope := LevinMixed.parabolic_parameterSlope_ne_zero hd hz hm
  have hD := hasDerivAt_double_moving_orbit d p hχ.differentiableAt.hasDerivAt (hasDerivAt_id' z)
  have he := hD.unique ((hasDerivAt_id' z).congr_of_eventuallyEq hfix)
  rw [hχ0,hm] at he
  have hdχ : deriv χ z=0 := (mul_eq_zero.1 (by linear_combination he :
    parameterSlope d c z p*deriv χ z=0)).resolve_left hSlope
  have hχD : HasDerivAt χ 0 z := hdχ ▸ hχ.differentiableAt.hasDerivAt
  have hχFd : HasFDerivAt χ (0 : ℂ →L[ℂ] ℂ) z := by simpa using hχD.hasFDerivAt
  have hpairA : HasFDerivAt (fun w : ℂ=>(χ w,w)) (ContinuousLinearMap.inr ℂ ℂ ℂ) z :=
    hχFd.prodMk (hasFDerivAt_id z)
  have hpairB := hasFDerivAt_prodMk_right (𝕜:=ℂ) c z
  let G : ℂ × ℂ→ℂ := fun v=>cycleMultiplier d v.1 v.2 p
  have hG : AnalyticAt ℂ G (c,z) := analyticAt_cycleMultiplier_joint d p (c,z)
  have hA : HasFDerivAt G (fderiv ℂ G (c,z)) (χ z,z) := by rw [hχ0];exact hG.differentiableAt.hasFDerivAt
  have hDA := hA.comp (f:=fun w : ℂ=>(χ w,w)) z hpairA
  have hDB := hG.differentiableAt.hasFDerivAt.comp (f:=fun w : ℂ=>(c,w)) z hpairB
  have heq : deriv (fun w=>cycleMultiplier d (χ w) w p) z=
      deriv (fun w=>cycleMultiplier d c w p) z := by
    rw [← fderiv_apply_one_eq_deriv,← fderiv_apply_one_eq_deriv]
    change fderiv ℂ (G ∘ (fun w : ℂ=>(χ w,w))) z 1=
      fderiv ℂ (G ∘ (fun w : ℂ=>(c,w))) z 1
    rw [hDA.fderiv,hDB.fderiv]
  rw [heq]
  exact actual_parabolic_return_second_derivative_ne_zero hd hz hm

/-- A genuine exact multiplier-one cycle has a local parameter uniqueness neighborhood:
two sufficiently nearby actual periodic points with equal multipliers share the parameter. -/
theorem local_genuine_parabolic_multiplier_parameter_unique {d p : ℕ} (hd : 2≤d)
    {c z : ℂ} (hz : ExactPeriodicPoint d c z p) (hm : cycleMultiplier d c z p=1) :
    ∃ U∈𝓝 (c,z),∀ v∈U,∀ w∈U,
      orbitPoint d v.1 v.2 p=v.2 → orbitPoint d w.1 w.2 p=w.2 →
      cycleMultiplier d v.1 v.2 p=cycleMultiplier d w.1 w.2 p → v.1=w.1 := by
  have hSlope := LevinMixed.parabolic_parameterSlope_ne_zero hd hz hm
  obtain ⟨χ,hχ0,hχ,hfix⟩ := NonrepellingClosure.exists_analytic_parameter_branch_of_transverse hz.periodic.2 hSlope
  let g : ℂ→ℂ := fun w=>cycleMultiplier d (χ w) w p
  have hg : AnalyticAt ℂ g z := AnalyticAt.comp (f:=fun w=>(χ w,w))
    (analyticAt_cycleMultiplier_joint d p (χ z,z)) (hχ.prod analyticAt_id)
  have hgd := parabolic_branch_multiplier_deriv_ne_zero hd hz hm hχ0 hχ hfix
  obtain ⟨V,hV,hinj⟩ := exists_nhds_injOn hg hgd
  have hbranch := eventual_parameter_eq_branch hχ0 hχ.continuousAt hfix hSlope
  have hv : ∀ᶠ v : ℂ × ℂ in 𝓝 (c,z),v.2∈V :=
    (show Tendsto (Prod.snd : ℂ × ℂ→ℂ) (𝓝 (c,z)) (𝓝 z) from continuous_snd.continuousAt.tendsto).eventually hV
  let U := {v : ℂ × ℂ | v.2∈V ∧ (orbitPoint d v.1 v.2 p=v.2→v.1=χ v.2)}
  refine ⟨U,inter_mem hv hbranch,?_⟩
  intro v hv w hw hfv hfw hμ
  have hvEq := hv.2 hfv
  have hwEq := hw.2 hfw
  have hμ' : g v.2=g w.2 := by dsimp [g];rw [← hvEq,← hwEq,hμ]
  rw [hvEq,hwEq,hinj hv.1 hw.1 hμ']


/-- An actual parameter multiplier germ of nonzero derivative gives local parameter
uniqueness for all nearby exact periodic solutions covered by that germ. -/
theorem local_parameter_unique_of_analytic_multiplier {d n : ℕ} {c z : ℂ}
    {A : ℂ→ℂ} (hA : AnalyticAt ℂ A c) (hAd : deriv A c≠0)
    (hcover : ∀ᶠ v in 𝓝 (c,z),ExactPeriodicPoint d v.1 v.2 n →
      cycleMultiplier d v.1 v.2 n=A v.1) :
    ∃ U∈𝓝 (c,z),∀ v∈U,∀ w∈U,
      ExactPeriodicPoint d v.1 v.2 n → ExactPeriodicPoint d w.1 w.2 n →
      cycleMultiplier d v.1 v.2 n=cycleMultiplier d w.1 w.2 n → v.1=w.1 := by
  obtain ⟨V,hV,hinj⟩ := exists_nhds_injOn hA hAd
  have hv : ∀ᶠ v : ℂ × ℂ in 𝓝 (c,z),v.1∈V :=
    (show Tendsto (Prod.fst : ℂ × ℂ→ℂ) (𝓝 (c,z)) (𝓝 c) from continuous_fst.continuousAt.tendsto).eventually hV
  let U := {v : ℂ × ℂ | v.1∈V ∧ (ExactPeriodicPoint d v.1 v.2 n →
    cycleMultiplier d v.1 v.2 n=A v.1)}
  refine ⟨U,inter_mem hv hcover,?_⟩
  intro v hv w hw hfv hfw hμ
  apply hinj hv.1 hw.1
  rw [← hv.2 hfv,← hw.2 hfw,hμ]

/-- At any actual neutral positive-period root of any iterate n, sufficiently nearby
exact n-cycle points with equal multipliers have the same parameter. The proof handles
genuine parabolic, satellite collapse, and nonparabolic cases, including arbitrary iterate n. -/
theorem local_neutral_multiplier_parameter_unique {d n : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : PeriodicPointOfPeriod d c z n) (hm : ‖cycleMultiplier d c z n‖=1) :
    ∃ U∈𝓝 (c,z),∀ v∈U,∀ w∈U,
      ExactPeriodicPoint d v.1 v.2 n → ExactPeriodicPoint d w.1 w.2 n →
      cycleMultiplier d v.1 v.2 n=cycleMultiplier d w.1 w.2 n → v.1=w.1 := by
  classical
  let p := minimalPeriod (criticalIter d c) z
  have hp : ExactPeriodicPoint d c z p := periodicPoint_minimalPeriod hz
  have hdvd : p∣n := (show IsPeriodicPt (criticalIter d c) n z from hz.2).minimalPeriod_dvd
  obtain ⟨k,hk⟩ := hdvd
  have hk0 : 0<k := by
    by_contra! h
    have he : k=0 := by omega
    rw [he,mul_zero] at hk
    exact hz.1.ne' hk
  let muParent := cycleMultiplier d c z p
  have hmN : cycleMultiplier d c z n=muParent^k := by rw [hk,cycleMultiplier_multiple hp.periodic]
  have hmuParentunit : ‖muParent‖=1 := by
    rw [hmN,norm_pow] at hm
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk0.ne').1 hm
  have hmuParent0 : muParent≠0 := norm_ne_zero_iff.1 (by rw [hmuParentunit];norm_num)
  by_cases hm1 : cycleMultiplier d c z n=1
  · have hmuParentpow : muParent^k=1 := hmN.symm.trans hm1
    let q := orderOf muParent
    have hq0 : 0<q := (isOfFinOrder_iff_pow_eq_one.2 ⟨k,hk0,hmuParentpow⟩).orderOf_pos
    have hprim : IsPrimitiveRoot muParent q := IsPrimitiveRoot.orderOf muParent
    obtain ⟨l,hl⟩ := (hprim.pow_eq_one_iff_dvd k).1 hmuParentpow
    have hl0 : 0<l := by
      by_contra! h
      have he : l=0 := by omega
      rw [he,mul_zero] at hl
      exact hk0.ne' hl
    have hn : n=(p*q)*l := by rw [hk,hl,Nat.mul_assoc]
    have hpq : PeriodicPointOfPeriod d c z (p*q) :=
      ⟨Nat.mul_pos hp.1 hq0,by
        simpa only [orbitPoint,Function.iterate_mul] using
          (Function.iterate_fixed (show (criticalIter d c)^[p] z=z from hp.periodic.2) q)⟩
    have hmPQ : cycleMultiplier d c z (p*q)=1 := by rw [cycleMultiplier_multiple hp.periodic];exact hprim.pow_eq_one
    have hreduce := eventual_iterate_unit_reduction hl0 hpq hmPQ
    rw [← hn] at hreduce
    by_cases hnPQ : n=p*q
    · by_cases hq1 : q=1
      · have hp_n : n=p := by rw [hnPQ,hq1,mul_one]
        have hmuParent1 : muParent=1 := by have h := hprim.pow_eq_one; rwa [hq1,pow_one] at h
        obtain ⟨U,hU,hprop⟩ := local_genuine_parabolic_multiplier_parameter_unique hd hp hmuParent1
        refine ⟨U,hU,?_⟩
        intro v hv w hw hvx hwx hμ
        rw [hp_n] at hvx hwx hμ
        exact hprop v hv w hw hvx.periodic.2 hwx.periodic.2 hμ
      · have hq2 : 2≤q := by omega
        have hmuParent1 : muParent≠1 := by
          intro he
          have h := (hprim.pow_eq_one_iff_dvd 1).1 (by rw [he,one_pow])
          exact (not_le_of_gt (by omega : 1<q)) (Nat.le_of_dvd (by norm_num) h)
        obtain ⟨γ,hγ0,hγ,hfix⟩ := exists_analytic_periodic_branch hp.periodic.2 hmuParent1
        obtain ⟨M,hM,hM0,hMd,hMne,hEval⟩ :=
          UnboundedSatelliteChildChart.actual_satellite_child_multiplier hd hq2 hp hprim hγ0 hγ hfix
        refine local_parameter_unique_of_analytic_multiplier hM hMne ?_
        have hfix' : ∀ᶠ v : ℂ × ℂ in 𝓝 (c,z),orbitPoint d v.1 (γ v.1) p=γ v.1 :=
          (show Tendsto (Prod.fst : ℂ × ℂ→ℂ) (𝓝 (c,z)) (𝓝 c) from continuous_fst.continuousAt.tendsto).eventually hfix
        filter_upwards [hEval,hfix'] with v hv hfv hvx
        rw [hnPQ] at hvx ⊢
        have hne : v.2≠γ v.1 := by
          intro he
          have hper : IsPeriodicPt (criticalIter d v.1) p v.2 := by rw [he];exact hfv
          have hle := hper.minimalPeriod_le hp.1
          rw [hvx.2] at hle
          have hlt : p<p*q := by
            simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (by omega : 1<q) hp.1
          exact (not_lt_of_ge hle) hlt
        exact hv hne hvx.periodic.2
    · let U := {v : ℂ × ℂ | orbitPoint d v.1 v.2 n=v.2 → orbitPoint d v.1 v.2 (p*q)=v.2}
      refine ⟨U,hreduce,?_⟩
      intro v hv w hw hvx hwx hμ
      have hper : IsPeriodicPt (criticalIter d v.1) (p*q) v.2 := hv hvx.periodic.2
      have hle := hper.minimalPeriod_le (Nat.mul_pos hp.1 hq0)
      rw [hvx.2] at hle
      have hnle : p*q≤n := by rw [hn];exact Nat.le_mul_of_pos_right _ hl0
      exact False.elim (hnPQ (le_antisymm hle hnle))
  · have hmuParent1 : muParent≠1 := by intro he;apply hm1;rw [hmN,he,one_pow]
    obtain ⟨ψ,hψ0,hψ,hfix⟩ := exists_analytic_periodic_branch hp.periodic.2 hmuParent1
    have hDeriv := Levin.nonrepelling_periodic_multiplier_branch_deriv_ne_zero hd hp hψ0 hψ hfix hmuParent0 hmuParent1 hmuParentunit.le
    let g : ℂ→ℂ := fun t=>cycleMultiplier d t (ψ t) p
    let A : ℂ→ℂ := fun t=>(g t)^k
    have hg0 : g c=muParent := by simp [g,hψ0,muParent]
    have hg : AnalyticAt ℂ g c := analyticAt_branch_multiplier hψ
    have hA : AnalyticAt ℂ A c := hg.pow k
    have hAd : deriv A c≠0 := by
      change deriv (g^k) c≠0
      rw [(hg.differentiableAt.hasDerivAt.pow k).deriv,hg0]
      exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hk0.ne') (pow_ne_zero _ hmuParent0)) hDeriv
    have hfixN : ∀ᶠ t in 𝓝 c,orbitPoint d t (ψ t) n=ψ t := by
      filter_upwards [hfix] with t ht
      rw [hk]
      simpa only [orbitPoint,Function.iterate_mul] using
        (Function.iterate_fixed (show (criticalIter d t)^[p] (ψ t)=ψ t from ht) k)
    have hnear := eventual_periodic_point_eq_branch hψ0 hψ.continuousAt hfixN hm1
    have hfix' : ∀ᶠ v : ℂ × ℂ in 𝓝 (c,z),orbitPoint d v.1 (ψ v.1) p=ψ v.1 :=
      (show Tendsto (Prod.fst : ℂ × ℂ→ℂ) (𝓝 (c,z)) (𝓝 c) from continuous_fst.continuousAt.tendsto).eventually hfix
    refine local_parameter_unique_of_analytic_multiplier hA hAd ?_
    filter_upwards [hnear,hfix'] with v hv hfv hvx
    have he := hv hvx.periodic.2
    rw [he,hk,cycleMultiplier_multiple ⟨hp.1,hfv⟩]

end GeneralMultibrot.LocalPeriodicMultiplier

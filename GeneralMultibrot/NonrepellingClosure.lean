module

public import GeneralMultibrot.LevinParabolic
public import GeneralMultibrot.LevinStrict
public import GeneralMultibrot.PeriodicParameterLanding
public import GeneralMultibrot.LevinUniqueCycle
public import GeneralMultibrot.HyperbolicBoundaryChart

@[expose] public section

/-! Actual nonrepelling cycles occur at parameters in a hyperbolic
component's closure. At a parabolic multiplier-one return, the genuine
degree-d transversal derivative is supplied by the strict simple-pole
Levin argument, not by an assumed parabolic unfolding. -/

open Set Filter Topology Metric Complex Function
open scoped ContDiff

namespace GeneralMultibrot.NonrepellingClosure
open GeneralMultibrot.ProperExterior
open GeneralMultibrot.LevinMixed

set_option maxHeartbeats 1200000

/-- A nonconstant holomorphic germ taking a value on the unit circle has
a continuous inward path through any prescribed neighborhood. The local
normal form handles branching of arbitrary finite order. -/
theorem analytic_germ_inward_path {f : ℂ→ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x)
    (hnc : ¬ ∀ᶠ z in 𝓝 x,f z=f x) (hu : ‖f x‖=1)
    {V : Set ℂ} (hV : V∈𝓝 x) :
    ∃ ε>0,∃ P : ℝ→ℂ,P 0=x ∧ ContinuousOn P (Icc 0 ε) ∧
      ∀ t∈Ioc 0 ε,P t∈V ∧ ‖f (P t)‖<1 := by
  have hne : ∀ᶠ z in 𝓝[≠] x,f z≠f x :=
    (hf.eventually_eq_or_eventually_ne analyticAt_const).resolve_left hnc
  obtain ⟨n,hn,a,ha,H,hH0,hH,he⟩ := local_normal_form hf hne
  let e := (hH.hasStrictFDerivAt_equiv (by norm_num : (1:ℂ)≠0)).toOpenPartialHomeomorph H
  have hxS : x∈e.source := (hH.hasStrictFDerivAt_equiv (by norm_num : (1:ℂ)≠0)).mem_toOpenPartialHomeomorph_source
  have heH : ∀ z,e z=H z := fun _=>rfl
  have h0T : (0:ℂ)∈e.target := by rw [← hH0,← heH]; exact e.map_source hxS
  have h0x : e.symm 0=x := by rw [← hH0,← heH]; exact e.left_inv hxS
  have hcont : ContinuousAt e.symm (0:ℂ) := e.symm.continuousOn.continuousAt (e.open_target.mem_nhds h0T)
  let b := (-f x/a)^((n:ℂ)⁻¹)
  have hb : b^n=-f x/a := Complex.cpow_nat_inv_pow _ hn.ne'
  let P : ℝ→ℂ := fun t=>e.symm (b*(t:ℂ))
  have hP0 : P 0=x := by simpa [P] using h0x
  have hPcont : ContinuousAt P (0:ℝ) := by
    have hin : Continuous (fun t:ℝ=>b*(t:ℂ)) := by fun_prop
    have hh := hcont.comp_of_eq hin.continuousAt (by simp : b*((0:ℝ):ℂ)=0)
    exact hh
  have hPto : Tendsto P (𝓝 0) (𝓝 x) := hP0 ▸ hPcont.tendsto
  have hin : Continuous (fun t:ℝ=>b*(t:ℂ)) := by fun_prop
  have hin0 : Tendsto (fun t:ℝ=>b*(t:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using hin.tendsto (0:ℝ)
  have hevt : ∀ᶠ t : ℝ in 𝓝 0,b*(t:ℂ)∈e.target ∧ P t∈V ∧
      f (P t)-f x=a*H (P t)^n :=
    (hin0.eventually (e.open_target.mem_nhds h0T)).and
      ((hPto.eventually hV).and (hPto.eventually he))
  obtain ⟨r,hr,hsmall⟩ := Metric.mem_nhds_iff.1 hevt
  let ε := min 1 r/2
  have hε : 0<ε := by dsimp [ε]; positivity
  have hεr : ε<r := by dsimp [ε]; linarith [min_le_right 1 r]
  have hε1 : ε<1 := by dsimp [ε]; linarith [min_le_left 1 r]
  have hall : ∀ t∈Icc 0 ε,b*(t:ℂ)∈e.target ∧ P t∈V ∧
      f (P t)-f x=a*H (P t)^n := by
    intro t ht
    apply hsmall
    rw [mem_ball_zero_iff,Real.norm_of_nonneg ht.1]
    exact ht.2.trans_lt hεr
  refine ⟨ε,hε,P,hP0,?_ ,fun t ht=>?_⟩
  · exact e.symm.continuousOn.comp hin.continuousOn (fun t ht=>(hall t ht).1)
  · obtain ⟨hT,hPV,hf'⟩ := hall t ⟨ht.1.le,ht.2⟩
    have hHP : H (P t)=b*(t:ℂ) := e.right_inv hT
    rw [hHP,mul_pow,hb] at hf'
    have heq : f (P t)=f x*(1-(t:ℂ)^n) := by field_simp [ha] at hf'; linear_combination hf'
    refine ⟨hPV,?_⟩
    have ht1 : t<1 := ht.2.trans_lt hε1
    have ht0 : 0<t:=ht.1
    have hpow : 0<t^n ∧ t^n<1 := ⟨pow_pos ht0 _,pow_lt_one₀ ht0.le ht1 hn.ne'⟩
    rw [heq,norm_mul,hu,one_mul,← ofReal_pow,← ofReal_one,← ofReal_sub,norm_real,
      Real.norm_of_nonneg (by linarith [hpow.2])]
    linarith [hpow.1]

private theorem scalar_invertible {a : ℂ} (ha : a≠0) :
    (ContinuousLinearMap.toSpanSingleton ℂ a).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.toSpanSingleton ℂ a⁻¹)
  · apply ContinuousLinearMap.ext
    intro v
    change (v*a⁻¹)*a=v
    rw [mul_assoc,inv_mul_cancel₀ ha,mul_one]
  · apply ContinuousLinearMap.ext
    intro v
    change (v*a)*a⁻¹=v
    rw [mul_assoc,mul_inv_cancel₀ ha,mul_one]

/-- The actual return equation is solvable for the parameter as an analytic
function of the dynamical point at a parabolic multiplier-one return. -/
theorem exists_analytic_parameter_branch_of_transverse {d n : ℕ} {c z : ℂ}
    (hfix : orbitPoint d c z n=z) (hslope : parameterSlope d c z n≠0) :
    ∃ ψ : ℂ→ℂ,ψ z=c ∧ AnalyticAt ℂ ψ z ∧
      (∀ᶠ t in 𝓝 z,orbitPoint d (ψ t) t n=t) := by
  let G : ℂ × ℂ→ℂ := fun p=>orbitPoint d p.2 p.1 n-p.1
  have horb : AnalyticAt ℂ (fun p : ℂ × ℂ=>orbitPoint d p.2 p.1 n) (z,c) := by
    have hswap : AnalyticAt ℂ (fun p : ℂ × ℂ=>(p.2,p.1)) (z,c) := analyticAt_snd.prod analyticAt_fst
    have hh := AnalyticAt.comp_of_eq (g:=fun p : ℂ × ℂ=>orbitPoint d p.1 p.2 n)
      (analyticAt_orbitPoint_joint d n (c,z)) hswap rfl
    exact hh
  have hG : AnalyticAt ℂ G (z,c) := horb.sub analyticAt_fst
  have hcd : ContDiffAt ℂ ω G (z,c) := hG.contDiffAt
  have hcomp : HasFDerivAt (G ∘ fun w : ℂ=>(z,w))
      (fderiv ℂ G (z,c) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) c :=
    hG.differentiableAt.hasFDerivAt.comp c (hasFDerivAt_prodMk_right z c)
  have hscalar : HasFDerivAt (G ∘ fun w : ℂ=>(z,w))
      (ContinuousLinearMap.toSpanSingleton ℂ (parameterSlope d c z n)) c :=
    ((hasDerivAt_parameterOrbit d c z n).sub_const z).hasFDerivAt
  have hE := hcomp.unique hscalar
  have hinv : (fderiv ℂ G (z,c) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible :=
    hE.symm ▸ scalar_invertible hslope
  let ψ := hcd.implicitFunction (by simp : (ω : ℕ∞ω)≠0) hinv
  refine ⟨ψ,hcd.implicitFunction_apply_self _ _,(hcd.contDiffAt_implicitFunction (by simp) hinv).analyticAt,?_⟩
  filter_upwards [hcd.eventually_apply_implicitFunction (by simp) hinv] with t ht
  change orbitPoint d (ψ t) t n-t=orbitPoint d c z n-z at ht
  rw [hfix,sub_self] at ht
  exact sub_eq_zero.mp ht

/-- If a continuous parameter path starts at c and all strictly positive
times have an attracting cycle, then c lies in the closure of one actual
hyperbolic component. The component cannot change along a connected
positive-time interval. -/
theorem closure_hyperbolic_of_attracting_path {d : ℕ} {c : ℂ} {P : ℝ→ℂ} {ε : ℝ}
    (hε : 0<ε) (hP0 : P 0=c) (hP : ContinuousOn P (Icc 0 ε))
    (hattr : ∀ t∈Ioc 0 ε,P t∈hyperbolicLocus d) :
    ∃ a∈hyperbolicLocus d,c∈closure (connectedComponentIn (hyperbolicLocus d) a) := by
  let a := P ε
  have ha : a∈hyperbolicLocus d := hattr ε ⟨hε,le_rfl⟩
  let S := P '' Ioc 0 ε
  have hS : IsPreconnected S := isPreconnected_Ioc.image _
    (hP.mono (Ioc_subset_Icc_self))
  have haS : a∈S := ⟨ε,⟨hε,le_rfl⟩,rfl⟩
  have hSM : S⊆hyperbolicLocus d := by rintro _ ⟨t,ht,rfl⟩; exact hattr t ht
  have hsub := hS.subset_connectedComponentIn haS hSM
  refine ⟨a,ha,closure_mono hsub ?_⟩
  have hlim : Tendsto P (𝓝[Ioc (0:ℝ) ε] 0) (𝓝 c) := by
    rw [← hP0]
    exact (hP 0 ⟨le_rfl,hε.le⟩).mono Ioc_subset_Icc_self
  have hcl : (0:ℝ)∈closure (Ioc 0 ε) := by rw [closure_Ioc hε.ne]; exact left_mem_Icc.2 hε.le
  have : (𝓝[Ioc (0:ℝ) ε] 0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  apply mem_closure_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ⟨t,ht,rfl⟩


/-- The multiplier along a transversal parameter branch at a multiplier-one
fixed point is nonconstant: a locally constant multiplier would put the
continuous parameter branch in a finite resultant fiber, and then put an
open disk of points in a finite fixed-point set. -/
theorem parabolic_branch_multiplier_not_constant {d p : ℕ} (hd : 2≤d) {c z : ℂ}
    (hp : 0<p) {ψ : ℂ→ℂ} (hψ0 : ψ z=c) (hψ : AnalyticAt ℂ ψ z)
    (hfix : ∀ᶠ t in 𝓝 z,orbitPoint d (ψ t) t p=t)
    (hm : cycleMultiplier d c z p=1) :
    ¬ ∀ᶠ t in 𝓝 z,cycleMultiplier d (ψ t) t p=cycleMultiplier d (ψ z) z p := by
  intro hconst
  rw [hψ0,hm] at hconst
  let S := {c : ℂ | ∃ w : ℂ,PeriodicPointOfPeriod d c w p ∧ cycleMultiplier d c w p=1}
  have hS : S.Finite := finite_parameters_of_period_multiplier hd hp 1
  obtain ⟨r,hr,hnear⟩ := Metric.mem_nhds_iff.1 (hfix.and (hconst.and hψ.eventually_analyticAt))
  have hψc : ContinuousOn ψ (ball z r) := fun t ht=>(hnear ht).2.2.continuousAt.continuousWithinAt
  have hmap : MapsTo ψ (ball z r) S := fun t ht=>⟨t,⟨hp,(hnear ht).1⟩,(hnear ht).2.1⟩
  have hconst' : ∀ t∈ball z r,ψ t=c := fun t ht => by
    rw [← hψ0]
    exact (convex_ball z r).isPreconnected.constant_of_mapsTo hS.isDiscrete hψc hmap ht (mem_ball_self hr)
  let Z := {w : ℂ | (criticalIter d c)^[p] w=w}
  have hZ : Z.Finite := RationalRayLanding.finite_fixed_iterate hd c hp
  have hmap' : MapsTo (id:ℂ→ℂ) (ball z r) Z := by
    intro t ht
    have h := (hnear ht).1
    rw [hconst' t ht] at h
    exact h
  let t := z+(r/2:ℝ)
  have htd : ‖t-z‖=r/2 := by
    have he : t-z=(r/2:ℝ) := by dsimp [t]; ring
    rw [he,norm_real,Real.norm_of_nonneg (by positivity : 0≤r/2)] 
  have ht : t∈ball z r := mem_ball_iff_norm.2 (by rw [htd]; linarith)
  have he := (convex_ball z r).isPreconnected.constant_of_mapsTo hZ.isDiscrete
    continuousOn_id hmap' ht (mem_ball_self hr)
  have h0 : t=z := he
  rw [h0,sub_self,norm_zero] at htd
  linarith

/-- Every exact nonrepelling periodic cycle, including a genuine
multiplier-one parabolic cycle, lies at a parameter in the closure of one
actual hyperbolic component. All branches and paths are actual. -/
theorem nonrepelling_exact_in_hyperbolic_closure {d p : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) (hm : ‖cycleMultiplier d c z p‖≤1) :
    ∃ a∈hyperbolicLocus d,c∈closure (connectedComponentIn (hyperbolicLocus d) a) := by
  by_cases hlt : ‖cycleMultiplier d c z p‖<1
  · have hc : c∈hyperbolicLocus d := ⟨p,z,hz.periodic,hlt⟩
    exact ⟨c,hc,subset_closure (mem_connectedComponentIn hc)⟩
  have hunit : ‖cycleMultiplier d c z p‖=1 := le_antisymm hm (le_of_not_gt hlt)
  by_cases hpar : cycleMultiplier d c z p=1
  · have htrans := parabolic_parameterSlope_ne_zero hd hz hpar
    obtain ⟨ψ,hψ0,hψ,hfix⟩ := exists_analytic_parameter_branch_of_transverse hz.periodic.2 htrans
    let g := fun t=>cycleMultiplier d (ψ t) t p
    have hg : AnalyticAt ℂ g z := by
      have hpair : AnalyticAt ℂ (fun t : ℂ=>(ψ t,t)) z := hψ.prod analyticAt_id
      have hh := AnalyticAt.comp (f:=fun t : ℂ=>(ψ t,t)) (analyticAt_cycleMultiplier_joint d p (ψ z,z)) hpair
      exact hh
    have hgu : ‖g z‖=1 := by dsimp [g]; rw [hψ0]; exact hunit
    have hnc : ¬∀ᶠ t in 𝓝 z,g t=g z := parabolic_branch_multiplier_not_constant hd hz.1 hψ0 hψ hfix hpar
    obtain ⟨r,hr,hV⟩ := Metric.mem_nhds_iff.1 (hfix.and hψ.eventually_analyticAt)
    obtain ⟨ε,hε,P,hP0,hP,hpath⟩ := analytic_germ_inward_path hg hnc hgu (ball_mem_nhds z hr)
    let Q := ψ ∘ P
    have hQ0 : Q 0=c := by simp [Q,hP0,hψ0]
    have hPV : MapsTo P (Icc 0 ε) (ball z r) := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with h|h
      · have ht0 : t=0 := h.symm
        rw [ht0,hP0]
        exact mem_ball_self hr
      · exact (hpath t ⟨h,ht.2⟩).1
    have hQc : ContinuousOn Q (Icc 0 ε) :=
      (show ContinuousOn ψ (ball z r) from fun t ht=>(hV ht).2.continuousAt.continuousWithinAt).comp hP hPV
    refine closure_hyperbolic_of_attracting_path hε hQ0 hQc (fun t ht=>?_ )
    obtain ⟨hPV,hgV⟩ := hpath t ht
    exact ⟨p,P t,⟨hz.1,(hV hPV).1⟩,hgV⟩
  · obtain ⟨ψ,hψ0,hψ,hfix⟩ := exists_analytic_periodic_branch hz.periodic.2 hpar
    let g := fun t=>cycleMultiplier d t (ψ t) p
    have hg : AnalyticAt ℂ g c := analyticAt_branch_multiplier hψ
    have hgu : ‖g c‖=1 := by dsimp [g]; rw [hψ0]; exact hunit
    have hm0 : cycleMultiplier d c z p≠0 := norm_ne_zero_iff.mp (by rw [hunit]; norm_num)
    have hder := Levin.nonrepelling_periodic_multiplier_branch_deriv_ne_zero hd hz hψ0 hψ hfix hm0 hpar hm
    have hnc : ¬ ∀ᶠ t in 𝓝 c,g t=g c := by
      intro he
      have hE : g =ᶠ[𝓝 c] fun _=>g c := he
      have hD := hE.deriv_eq
      exact hder (hD.trans (deriv_const _ _))
    obtain ⟨ε,hε,P,hP0,hP,hpath⟩ := analytic_germ_inward_path hg hnc hgu hfix
    refine closure_hyperbolic_of_attracting_path hε hP0 hP (fun t ht=>?_ )
    obtain ⟨hPt,hgt⟩ := hpath t ht
    exact ⟨p,ψ (P t),⟨hz.1,hPt⟩,hgt⟩

/-- Characterization of the closure union of actual hyperbolic components
by existence of a nonrepelling cycle, with no multiplier exclusion. -/
theorem nonrepelling_iff_in_hyperbolic_closure {d : ℕ} (hd : 2≤d) {c : ℂ} :
    (∃ p z,PeriodicPointOfPeriod d c z p ∧ ‖cycleMultiplier d c z p‖≤1) ↔
    ∃ a∈hyperbolicLocus d,c∈closure (connectedComponentIn (hyperbolicLocus d) a) := by
  constructor
  · rintro ⟨p,z,hp,hm⟩
    let n := Function.minimalPeriod (criticalIter d c) z
    have hz : ExactPeriodicPoint d c z n := periodicPoint_minimalPeriod hp
    obtain ⟨k,hk⟩ := (show IsPeriodicPt (criticalIter d c) p z from hp.2).minimalPeriod_dvd
    have hk0 : 0<k := by
      by_contra! h
      have e : k=0 := by omega
      rw [e,mul_zero] at hk
      exact hp.1.ne' hk
    rw [show p=n*k from hk,cycleMultiplier_multiple hz.periodic,norm_pow] at hm
    have hμ : ‖cycleMultiplier d c z n‖≤1 := by
      by_contra! h
      exact not_le_of_gt (one_lt_pow₀ h hk0.ne') hm
    exact nonrepelling_exact_in_hyperbolic_closure hd hz hμ
  · rintro ⟨a,ha,hcl⟩
    rw [hyperbolicLocus_eq_iUnion] at ha
    obtain ⟨p,hp⟩ := mem_iUnion.1 ha
    obtain ⟨A⟩ := hyperbolicComponent_biholomorphic_multiplier_chart hd hp
    obtain ⟨F,hF,hEq,hImage,hfront,hper⟩ := A.continuous_closedDisk_extension hd hp
    have hcI : c∈F '' closedBall (0:ℂ) 1 := by rw [hImage]; exact hcl
    obtain ⟨ζ,hζ,rfl⟩ := hcI
    obtain ⟨z,hz,hμ⟩ := hper ζ hζ
    refine ⟨p,z,hz,?_⟩
    rw [hμ,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hζ)

end GeneralMultibrot.NonrepellingClosure

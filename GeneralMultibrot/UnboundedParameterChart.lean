/-
Private GeneralMultibrot research development.
Actual nonparabolic marked boundary continuation and parameter strips.
The periodic branches are tracked from the real hyperbolic component,
not chosen merely from a resultant fiber at the boundary.
-/
module

public import GeneralMultibrot.HyperbolicBoundaryChart
public import GeneralMultibrot.LevinStrict
public import GeneralMultibrot.RepellingRayStability
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Complex.Schwarz
public import GeneralMultibrot.PeriodicParameterLanding

@[expose] public section

noncomputable section

open Set Filter Topology Metric Complex Function

namespace GeneralMultibrot.UnboundedParameterChart

theorem simplePeriodic_unique_near {d p : ℕ} {c z : ℂ} (hm : cycleMultiplier d c z p≠1) :
    ∀ᶠ v : ℂ × ℂ × ℂ in 𝓝 (c,z,z),
      orbitPoint d v.1 v.2.1 p=v.2.1 → orbitPoint d v.1 v.2.2 p=v.2.2 → v.2.1=v.2.2 := by
  have hsec : ContinuousAt (fun v : ℂ × ℂ × ℂ => RepellingRayStability.secant d v.1 v.2.1 v.2.2 p) (c,z,z) :=
    (RepellingRayStability.continuous_secant_joint d p).continuousAt
  have hne : ((fun v : ℂ × ℂ × ℂ => RepellingRayStability.secant d v.1 v.2.1 v.2.2 p) (c,z,z))≠1 := by
    change RepellingRayStability.secant d c z z p≠1
    rwa [RepellingRayStability.secant_diagonal]
  filter_upwards [hsec.eventually_ne hne] with v hv hx hy
  have he := RepellingRayStability.secant_sub_identity d v.1 v.2.1 v.2.2 p
  rw [hx,hy] at he
  have hprod : (v.2.1-v.2.2)*(RepellingRayStability.secant d v.1 v.2.1 v.2.2 p-1)=0 := by
    linear_combination -he
  exact sub_eq_zero.1 ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.2 hv))

/-- A limit of marked exact-period p roots with nonunit p-return
multiplier is still exact-period p. A smaller limiting period would
continue holomorphically and coincide locally with the tracked p-root. -/
theorem exactPeriod_limit_nonparabolic {ι : Type*} {l : Filter ι} [l.NeBot]
    {d p : ℕ} {a u : ι→ℂ} {c z : ℂ}
    (ha : Tendsto a l (𝓝 c)) (hu : Tendsto u l (𝓝 z))
    (hexact : ∀ᶠ j in l, ExactPeriodicPoint d (a j) (u j) p)
    (hper : PeriodicPointOfPeriod d c z p) (hm : cycleMultiplier d c z p≠1) :
    ExactPeriodicPoint d c z p := by
  let m := minimalPeriod (criticalIter d c) z
  have hmper : ExactPeriodicPoint d c z m := periodicPoint_minimalPeriod hper
  have hdiv : m∣p := (show IsPeriodicPt (criticalIter d c) p z from hper.2).minimalPeriod_dvd
  obtain ⟨k,hk⟩ := hdiv
  have hmul : cycleMultiplier d c z p=(cycleMultiplier d c z m)^k := by rw [hk,cycleMultiplier_period_mul hmper.periodic]
  have hm1 : cycleMultiplier d c z m≠1 := by intro h; rw [h,one_pow] at hmul; exact hm hmul
  obtain ⟨f,hf0,hf,hfix⟩ := exists_analytic_periodic_branch hmper.periodic.2 hm1
  have hfu : Tendsto (fun j => f (a j)) l (𝓝 z) := hf0 ▸ hf.continuousAt.tendsto.comp ha
  have hpair := ha.prodMk_nhds (hu.prodMk_nhds hfu)
  have hnear := hpair.eventually (simplePeriodic_unique_near hm)
  have hfixj := ha.eventually hfix
  have H : ∀ᶠ j in l, minimalPeriod (criticalIter d (a j)) (u j)∣m := by
    filter_upwards [hexact,hnear,hfixj] with j hj hn hfj
    have hP : IsPeriodicPt (criticalIter d (a j)) m (f (a j)) := hfj
    have hPp : IsPeriodicPt (criticalIter d (a j)) p (f (a j)) := hk ▸ hP.mul_const k
    have he := hn hj.periodic.2 hPp
    rw [he]
    exact hP.minimalPeriod_dvd
  obtain ⟨j,hj⟩ := (hexact.and H).exists
  have hpdiv : p∣m := hj.1.2 ▸ hj.2
  have hmp : m≤p := Nat.le_of_dvd hper.1 ⟨k,hk⟩
  have hpm : p≤m := Nat.le_of_dvd hmper.1 hpdiv
  exact ⟨hper.1,le_antisymm hmp hpm⟩

/-- Mark graph over the actual hyperbolic chart, retaining the exact
attracting periodic point and its normalized multiplier. -/
def interiorMarkGraph {d p : ℕ} {c : ℂ} (A : HyperbolicMultiplierChart d p c) : Set (ℂ × ℂ × ℂ) :=
  {v | v.1∈ball (0:ℂ) 1 ∧ v.2.1=A.ψ v.1 ∧
    ExactPeriodicPoint d v.2.1 v.2.2 p ∧ cycleMultiplier d v.2.1 v.2.2 p=v.1^(d-1)}

/-- Boundary values of the actual component chart at a nonparabolic
unit multiplier have a tracked exact-period periodic point. It is
obtained in the closure of the interior mark graph, not from an
unidentified periodic-point resultant fiber. -/
theorem boundary_tracked_nonparabolic_point {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈attractingPeriodLocus d p) (A : HyperbolicMultiplierChart d p c)
    {F : ℂ→ℂ} (hF : ContinuousOn F (closedBall (0:ℂ) 1))
    (hEq : EqOn F A.ψ (ball (0:ℂ) 1)) {ζ : ℂ} (hζ : ‖ζ‖=1)
    (hpar : ζ^(d-1)≠1) :
    ∃ z : ℂ, ExactPeriodicPoint d (F ζ) z p ∧ cycleMultiplier d (F ζ) z p=ζ^(d-1) ∧
      (ζ,F ζ,z)∈closure (interiorMarkGraph A) := by
  let H := connectedComponentIn (hyperbolicLocus d) c
  let G := interiorMarkGraph A
  let B := closedBall (0:ℂ) 1 ×ˢ (closure H ×ˢ closedBall (0:ℂ) 2)
  have hB : IsCompact B := (isCompact_closedBall _ _).prod ((isCompact_hyperbolicComponent_closure hd c).prod (isCompact_closedBall _ _))
  have hG : G⊆B := by
    intro v hv
    obtain ⟨hz,ha,hper,hm⟩ := hv
    have hvH : v.2.1∈H := ha ▸ A.ψ_maps hz
    have hvK : v.2.1∈closure H := subset_closure hvH
    exact ⟨ball_subset_closedBall hz,hvK,mem_closedBall_zero_iff.2 (norm_periodicPoint_over_hyperbolicComponent_closure hd hvK hper.periodic)⟩
  have hGcompact := hB.closure_of_subset hG
  have hπ : IsClosed (Prod.fst '' closure G) := (hGcompact.image continuous_fst).isClosed
  have hcL : c∈hyperbolicLocus d := by obtain ⟨z,hz,hm⟩ := hc; exact ⟨p,z,hz.periodic,hm⟩
  have hperiod : H⊆attractingPeriodLocus d p := attractingPeriod_constant_on_preconnected hd
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) (mem_connectedComponentIn hcL) hc
  have hπD : ball (0:ℂ) 1⊆Prod.fst '' closure G := by
    intro w hw
    obtain ⟨z,hz,hm⟩ := hperiod (A.ψ_maps hw)
    have he : cycleMultiplier d (A.ψ w) z p=w^(d-1) := (attractingMultiplier_eq_of_exact_attracting hd hz hm).symm.trans (A.normalize w hw)
    exact ⟨(w,A.ψ w,z),subset_closure ⟨hw,rfl,hz,he⟩,rfl⟩
  have hζcl : ζ∈closure (ball (0:ℂ) 1) := by rw [closure_ball _ (by norm_num : (1:ℝ)≠0)]; exact mem_closedBall_zero_iff.2 hζ.le
  obtain ⟨v,hv,hvζ⟩ := closure_minimal hπD hπ hζcl
  rcases v with ⟨w,a,z⟩
  change w=ζ at hvζ
  subst w
  let l : Filter (ℂ × ℂ × ℂ) := 𝓝[G] (ζ,a,z)
  have hnb : l.NeBot := mem_closure_iff_nhdsWithin_neBot.1 hv
  have hGevent : ∀ᶠ v in l,v∈G := self_mem_nhdsWithin
  have hζlim : Tendsto (Prod.fst : ℂ × ℂ × ℂ→ℂ) l (𝓝 ζ) := continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have halim : Tendsto (fun v : ℂ × ℂ × ℂ => v.2.1) l (𝓝 a) := (continuous_fst.comp continuous_snd).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hzlim : Tendsto (fun v : ℂ × ℂ × ℂ => v.2.2) l (𝓝 z) := (continuous_snd.comp continuous_snd).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hD : ∀ᶠ v in l, v.1∈closedBall (0:ℂ) 1 := hGevent.mono (fun v hv=>ball_subset_closedBall hv.1)
  have hζD := mem_closedBall_zero_iff.2 hζ.le
  have hFconv : Tendsto (fun v : ℂ × ℂ × ℂ => F v.1) l (𝓝 (F ζ)) :=
    (hF ζ hζD).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hζlim,hD⟩)
  have hFeq : (fun v : ℂ × ℂ × ℂ => F v.1) =ᶠ[l] (fun v=>v.2.1) := by
    filter_upwards [hGevent] with v hv
    exact (hEq hv.1).trans hv.2.1.symm
  have ha : a=F ζ := tendsto_nhds_unique halim (hFconv.congr' hFeq)
  have hfixj : (fun v : ℂ × ℂ × ℂ => orbitPoint d v.2.1 v.2.2 p)=ᶠ[l] (fun v=>v.2.2) := by
    filter_upwards [hGevent] with v hv
    exact hv.2.2.1.periodic.2
  have hfix : orbitPoint d a z p=z := tendsto_nhds_unique
    (((continuous_orbitPoint_joint d p).continuousAt.tendsto.comp (halim.prodMk_nhds hzlim)).congr' hfixj) hzlim
  have hmj : (fun v : ℂ × ℂ × ℂ => cycleMultiplier d v.2.1 v.2.2 p)=ᶠ[l] (fun v=>v.1^(d-1)) :=
    hGevent.mono (fun v hv=>hv.2.2.2)
  have hm : cycleMultiplier d a z p=ζ^(d-1) := tendsto_nhds_unique
    ((continuous_cycleMultiplier_joint d p).continuousAt.tendsto.comp (halim.prodMk_nhds hzlim))
    ((hζlim.pow (d-1)).congr' hmj.symm)
  have hp : 0<p := by obtain ⟨zz,hzz,_⟩ := hc; exact hzz.1
  have hex : ExactPeriodicPoint d a z p := exactPeriod_limit_nonparabolic halim hzlim
    (hGevent.mono (fun v hv=>hv.2.2.1)) ⟨hp,hfix⟩ (hm.symm ▸ hpar)
  rw [← ha]
  exact ⟨z,hex,hm,hv⟩

theorem exactPeriod_persists_branch {d p : ℕ} {c z : ℂ} (hz : ExactPeriodicPoint d c z p)
    {γ : ℂ→ℂ} (hγ0 : γ c=z) (hγ : ContinuousAt γ c)
    (hfix : ∀ᶠ a in 𝓝 c, orbitPoint d a (γ a) p=γ a) :
    ∀ᶠ a in 𝓝 c, ExactPeriodicPoint d a (γ a) p := by
  have hlow : ∀ m ∈ Finset.range p, ∀ᶠ a in 𝓝 c, 0<m → orbitPoint d a (γ a) m≠γ a := by
    intro m hm
    by_cases hm0 : 0<m
    · have hne : orbitPoint d c z m≠z := by
        intro h
        have hdvd := (show IsPeriodicPt (criticalIter d c) m z from h).minimalPeriod_dvd
        rw [hz.2] at hdvd
        exact (not_le_of_gt (Finset.mem_range.1 hm)) (Nat.le_of_dvd hm0 hdvd)
      have hcont : ContinuousAt (fun a => orbitPoint d a (γ a) m-γ a) c :=
        ((continuous_orbitPoint_joint d m).continuousAt.comp (continuousAt_id.prodMk hγ)).sub hγ
      have hne0 : orbitPoint d c (γ c) m-γ c≠0 := by rw [hγ0]; exact sub_ne_zero.2 hne
      filter_upwards [hcont.eventually_ne hne0] with a ha _
      exact sub_ne_zero.1 ha
    · exact Eventually.of_forall (fun _ h=>False.elim (hm0 h))
  have hall := (eventually_all_finset (Finset.range p)).2 hlow
  filter_upwards [hfix,hall] with a ha hA
  have hp : 0<p := hz.1
  let m := minimalPeriod (criticalIter d a) (γ a)
  have hm : ExactPeriodicPoint d a (γ a) m := periodicPoint_minimalPeriod ⟨hp,ha⟩
  have hdiv := (show IsPeriodicPt (criticalIter d a) p (γ a) from ha).minimalPeriod_dvd
  have hmp : m≤p := Nat.le_of_dvd hp hdiv
  by_cases he : m=p
  · exact he ▸ hm
  · have hlt := lt_of_le_of_ne hmp he
    exact False.elim ((hA m (Finset.mem_range.2 hlt) hm.1) hm.periodic.2)

/-- Actual multiplier-chart continuation at a nonparabolic unit
multiplier boundary point. The extension agrees with the actual interior
chart on a whole connected cap; the periodic branch is tracked from
that component and its exact period is proved, not assumed. -/
theorem nonparabolic_boundary_analytic_extension {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈attractingPeriodLocus d p) (A : HyperbolicMultiplierChart d p c)
    {F : ℂ→ℂ} (hF : ContinuousOn F (closedBall (0:ℂ) 1))
    (hEq : EqOn F A.ψ (ball (0:ℂ) 1)) {ζ : ℂ} (hζ : ‖ζ‖=1)
    (hpar : ζ^(d-1)≠1) :
    ∃ (z : ℂ) (γ P : ℂ→ℂ) (r : ℝ), 0<r ∧ ExactPeriodicPoint d (F ζ) z p ∧
      γ (F ζ)=z ∧ AnalyticAt ℂ γ (F ζ) ∧
      (∀ᶠ a in 𝓝 (F ζ), ExactPeriodicPoint d a (γ a) p) ∧
      deriv (fun a=>cycleMultiplier d a (γ a) p) (F ζ)≠0 ∧
      P ζ=F ζ ∧ deriv P ζ≠0 ∧ AnalyticOnNhd ℂ P (ball ζ r) ∧
      (∀ w∈ball ζ r,cycleMultiplier d (P w) (γ (P w)) p=w^(d-1)) ∧
      EqOn P A.ψ (ball ζ r ∩ ball 0 1) := by
  obtain ⟨z,hz,hm,hmark⟩ := boundary_tracked_nonparabolic_point hd hc A hF hEq hζ hpar
  let a0 := F ζ
  have hm1 : cycleMultiplier d a0 z p≠1 := hm.symm ▸ hpar
  have hmN : ‖cycleMultiplier d a0 z p‖=1 := by rw [hm,norm_pow,hζ,one_pow]
  have hmne : cycleMultiplier d a0 z p≠0 := by intro h; rw [h,norm_zero] at hmN; norm_num at hmN
  obtain ⟨γ,hγ0,hγ,hfix⟩ := exists_analytic_periodic_branch hz.periodic.2 hm1
  have hγexact := exactPeriod_persists_branch hz hγ0 hγ.continuousAt hfix
  let L := fun a=>cycleMultiplier d a (γ a) p
  have hL : AnalyticAt ℂ L a0 := analyticAt_branch_multiplier hγ
  have hL0 : L a0=ζ^(d-1) := by unfold L; rw [hγ0,hm]
  have hLd : deriv L a0≠0 := Levin.nonrepelling_periodic_multiplier_branch_deriv_ne_zero hd hz hγ0 hγ hfix hmne hm1 hmN.le
  let I := hL.hasStrictDerivAt.localInverse L (deriv L a0) a0 hLd
  let P := fun w : ℂ=>I (w^(d-1))
  have hI : AnalyticAt ℂ I (ζ^(d-1)) := hL0 ▸ hL.analyticAt_localInverse hLd
  have hpowa : AnalyticAt ℂ (fun w : ℂ=>w^(d-1)) ζ := (analyticAt_id : AnalyticAt ℂ (id:ℂ→ℂ) ζ).pow (d-1)
  have hP : AnalyticAt ℂ P ζ := hI.comp (f:=fun w : ℂ=>w^(d-1)) hpowa
  have hP0 : P ζ=a0 := by
    unfold P
    rw [← hL0]
    exact (hL.hasStrictDerivAt.eventually_left_inverse hLd).self_of_nhds
  have hId : HasDerivAt I (deriv L a0)⁻¹ (ζ^(d-1)) := hL0 ▸ (hL.hasStrictDerivAt.to_localInverse hLd).hasDerivAt
  have hPd : deriv P ζ≠0 := by
    have H := hId.comp ζ (hasDerivAt_pow (d-1) ζ)
    have hζ0 : ζ≠0 := by intro h; rw [h,norm_zero] at hζ; norm_num at hζ
    have hD : (d-1:ℕ)≠0 := by omega
    rw [show deriv P ζ=(deriv L a0)⁻¹*((d-1:ℕ):ℂ)*ζ^((d-1)-1) by
      have hh := H.deriv
      change deriv P ζ=(deriv L a0)⁻¹*(((d-1:ℕ):ℂ)*ζ^((d-1)-1)) at hh
      rw [hh]; ring]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hLd) (Nat.cast_ne_zero.2 hD)) (pow_ne_zero _ hζ0)
  have hright := hL.hasStrictDerivAt.eventually_right_inverse hLd
  rw [hL0] at hright
  have hpow : ContinuousAt (fun w : ℂ=>w^(d-1)) ζ := by fun_prop
  have hPeq : ∀ᶠ w in 𝓝 ζ, L (P w)=w^(d-1) := hpow.tendsto.eventually hright
  obtain ⟨rP,hrP,HP⟩ := Metric.eventually_nhds_iff_ball.1 (hP.eventually_analyticAt.and hPeq)
  have hleft := hL.hasStrictDerivAt.eventually_left_inverse hLd
  have hFData : ∀ᶠ w in 𝓝[closedBall (0:ℂ) 1] ζ,
      AnalyticAt ℂ L (F w) ∧ ExactPeriodicPoint d (F w) (γ (F w)) p ∧ I (L (F w))=F w :=
    (hF ζ (mem_closedBall_zero_iff.2 hζ.le)).tendsto.eventually (hL.eventually_analyticAt.and (hγexact.and hleft))
  obtain ⟨rF,hrF,HF⟩ := Metric.mem_nhdsWithin_iff.1 hFData
  let r := min rP rF
  have hr : 0<r := lt_min hrP hrF
  let U := ball ζ r ∩ ball (0:ℂ) 1
  have hU : IsOpen U := isOpen_ball.inter isOpen_ball
  have hUconn : IsPreconnected U := ((convex_ball ζ r).inter (convex_ball (0:ℂ) 1)).isPreconnected
  have hUData : ∀ w∈U, AnalyticAt ℂ L (A.ψ w) ∧ ExactPeriodicPoint d (A.ψ w) (γ (A.ψ w)) p ∧ I (L (A.ψ w))=A.ψ w := by
    intro w hw
    have hh := HF ⟨ball_subset_ball (min_le_right _ _) hw.1,ball_subset_closedBall hw.2⟩
    change AnalyticAt ℂ L (F w) ∧ ExactPeriodicPoint d (F w) (γ (F w)) p ∧ I (L (F w))=F w at hh
    rw [hEq hw.2] at hh
    exact hh
  have hComp : AnalyticOnNhd ℂ (L ∘ A.ψ) U := by
    intro w hw
    exact (hUData w hw).1.comp (A.ψ_analytic w hw.2)
  let G := interiorMarkGraph A
  let l : Filter (ℂ × ℂ × ℂ) := 𝓝[G] (ζ,a0,z)
  have hnb : l.NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmark
  have hGevent : ∀ᶠ v in l,v∈G := self_mem_nhdsWithin
  have hζlim : Tendsto (Prod.fst : ℂ × ℂ × ℂ→ℂ) l (𝓝 ζ) := continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have halim : Tendsto (fun v : ℂ × ℂ × ℂ => v.2.1) l (𝓝 a0) := (continuous_fst.comp continuous_snd).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hzlim : Tendsto (fun v : ℂ × ℂ × ℂ => v.2.2) l (𝓝 z) := (continuous_snd.comp continuous_snd).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hγlim : Tendsto (fun v : ℂ × ℂ × ℂ => γ v.2.1) l (𝓝 z) := hγ0 ▸ hγ.continuousAt.tendsto.comp halim
  have hpair := halim.prodMk_nhds (hzlim.prodMk_nhds hγlim)
  have hnear := hpair.eventually (simplePeriodic_unique_near hm1)
  have hζnear := hζlim.eventually (ball_mem_nhds ζ hr)
  have hγfix := halim.eventually hfix
  have hSelect : ∀ᶠ v in l,v.1∈U ∧ L (A.ψ v.1)=v.1^(d-1) := by
    filter_upwards [hGevent,hnear,hζnear,hγfix] with v hv hn hζn hf
    have he := hn hv.2.2.1.periodic.2 hf
    have hLtrack : L v.2.1=v.1^(d-1) := by unfold L; rw [← he]; exact hv.2.2.2
    exact ⟨⟨hζn,hv.1⟩,hv.2.1 ▸ hLtrack⟩
  obtain ⟨v,hvU,hvL⟩ := hSelect.exists
  let w0 := v.1
  have hw0 : w0∈U := hvU
  have hLam0 : ‖L (A.ψ w0)‖<1 := by rw [hvL,norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw0.2) (by omega)
  have hLamNear := ((hComp w0 hw0).continuousAt.norm.eventually_lt continuousAt_const hLam0)
  have hLocal : (L ∘ A.ψ)=ᶠ[𝓝 w0] (fun w=>w^(d-1)) := by
    filter_upwards [hU.eventually_mem hw0,hLamNear] with w hw hLam
    have hperiodw := (hUData w hw).2.1
    have hEqw := attractingMultiplier_eq_of_exact_attracting hd hperiodw hLam
    exact hEqw.symm.trans (A.normalize w hw.2)
  have hpowU : AnalyticOnNhd ℂ (fun w : ℂ=>w^(d-1)) U := fun w _=>(analyticAt_id : AnalyticAt ℂ (id:ℂ→ℂ) w).pow (d-1)
  have hAnalyticEq := hComp.eqOn_of_preconnected_of_eventuallyEq hpowU hUconn hw0 hLocal
  refine ⟨z,γ,P,r,hr,hz,hγ0,hγ,hγexact,hLd,hP0,hPd,?_ ,?_ ,?_⟩
  · intro w hw
    exact (HP w (ball_subset_ball (min_le_left _ _) hw)).1
  · intro w hw
    exact (HP w (ball_subset_ball (min_le_left _ _) hw)).2
  · intro w hw
    have he := hAnalyticEq hw
    change L (A.ψ w)=w^(d-1) at he
    unfold P
    rw [← he,(hUData w hw).2.2]

/-- The tracked multiplier of the actual nonparabolic boundary branch
cannot be attracting at parameters on the local exterior side of its
own hyperbolic component. This uses the actual analytic continuation of
the component chart, not merely nonexistence of an attracting orbit. -/
theorem nonparabolic_boundary_local_exterior_repelling {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈attractingPeriodLocus d p) (A : HyperbolicMultiplierChart d p c)
    {F : ℂ→ℂ} (hF : ContinuousOn F (closedBall (0:ℂ) 1))
    (hEq : EqOn F A.ψ (ball (0:ℂ) 1)) {ζ : ℂ} (hζ : ‖ζ‖=1)
    (hpar : ζ^(d-1)≠1) :
    ∃ (z : ℂ) (γ : ℂ→ℂ), ExactPeriodicPoint d (F ζ) z p ∧ γ (F ζ)=z ∧
      AnalyticAt ℂ γ (F ζ) ∧
      (∀ᶠ a in 𝓝 (F ζ), ExactPeriodicPoint d a (γ a) p) ∧
      cycleMultiplier d (F ζ) z p=ζ^(d-1) ∧
      deriv (fun a=>cycleMultiplier d a (γ a) p) (F ζ)≠0 ∧
      ∀ᶠ a in 𝓝 (F ζ), a∉connectedComponentIn (hyperbolicLocus d) c →
       1≤‖cycleMultiplier d a (γ a) p‖ := by
  obtain ⟨z,γ,P,r,hr,hz,hγ0,hγ,hper,hLd,hP0,hPd,hP,hmul,hmatch⟩ :=
    nonparabolic_boundary_analytic_extension hd hc A hF hEq hζ hpar
  have hP0a := hP ζ (mem_ball_self hr)
  let W := hP0a.hasStrictDerivAt.localInverse P (deriv P ζ) ζ hPd
  have hW0 : W (F ζ)=ζ := hP0 ▸ (hP0a.hasStrictDerivAt.eventually_left_inverse hPd).self_of_nhds
  have hW : AnalyticAt ℂ W (F ζ) := hP0 ▸ hP0a.analyticAt_localInverse hPd
  have hright := hP0a.hasStrictDerivAt.eventually_right_inverse hPd
  rw [hP0] at hright
  have hnear : ∀ᶠ a in 𝓝 (F ζ), W a∈ball ζ r := hW.continuousAt.tendsto.eventually (by rw [hW0]; exact ball_mem_nhds ζ hr)
  have hm : cycleMultiplier d (F ζ) z p=ζ^(d-1) := by
    have h := hmul ζ (mem_ball_self hr)
    rwa [hP0,hγ0] at h
  refine ⟨z,γ,hz,hγ0,hγ,hper,hm,hLd,?_⟩
  filter_upwards [hright,hnear] with a ha hWa hext
  by_contra hlt
  have han : ‖cycleMultiplier d a (γ a) p‖<1 := lt_of_not_ge hlt
  have h := hmul (W a) hWa
  change cycleMultiplier d (P (W a)) (γ (P (W a))) p=(W a)^(d-1) at h
  change P (W a)=a at ha
  rw [ha] at h
  rw [h,norm_pow] at han
  have hWu : W a∈ball (0:ℂ) 1 := mem_ball_zero_iff.2 ((pow_lt_one_iff_of_nonneg (norm_nonneg _) (show d-1≠0 by omega)).1 han)
  have he : P (W a)=A.ψ (W a) := hmatch ⟨hWa,hWu⟩
  rw [ha] at he
  exact hext (he ▸ A.ψ_maps hWu)

/-! ## Logarithmic marked-root strip with the actual multiplier branches. -/

def T (w : ℂ) : ℂ := 2*(Real.pi:ℂ)*Complex.I/w

theorem T_im {w : ℂ} (_hw : w≠0) : (T w).im=2*Real.pi*w.re/‖w‖^2 := by
  unfold T
  rw [Complex.div_im,Complex.normSq_eq_norm_sq]
  norm_num [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]

/-- Uniform quadratic remainder from the actual holomorphic chart,
using a second-order Schwarz estimate on its common normalized disk. -/
theorem holomorphic_quadratic_remainder {Z : ℂ→ℂ} {r M : ℝ} (hr : 0<r)
    (hZ : DifferentiableOn ℂ Z (ball (0:ℂ) r)) (hZ0 : Z 0=0)
    (hZd : deriv Z 0=-1) (hM : ∀ w∈ball (0:ℂ) r,‖Z w‖≤M)
    {w : ℂ} (hw : w∈ball (0:ℂ) r) :
    ‖Z w+w‖≤((M+r)/r^2)*‖w‖^2 := by
  let G := fun w : ℂ => Z w+w
  have hG0 : G 0=0 := by unfold G; simp [hZ0]
  have hG : DifferentiableOn ℂ G (ball (0:ℂ) r) := hZ.add differentiableOn_id
  have hGd : HasDerivAt G 0 0 := by
    have hD := (hZ.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasDerivAt
    rw [hZd] at hD
    convert hD.add (hasDerivAt_id' (x:=(0:ℂ))) using 1
    simp
  have hmap : MapsTo G (ball (0:ℂ) r) (closedBall (G 0) (M+r)) := by
    intro w hw
    rw [hG0,mem_closedBall_zero_iff]
    have hn := norm_add_le (Z w) w
    exact le_trans hn (add_le_add (hM w hw) (mem_ball_zero_iff.1 hw).le)
  have hslope := hGd.isLittleO
  have hLittle : (fun w => G w-G 0) =o[𝓝 (0:ℂ)] (fun w=>‖w-0‖^(1:ℕ)) := by
    have h := hslope.norm_right
    simpa only [smul_zero,sub_zero,pow_one] using h
  have H := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hG hmap hLittle hw
  rw [hG0,dist_zero_right,dist_zero_right] at H
  change ‖Z w+w‖≤(M+r)*(‖w‖/r)^2 at H
  convert H using 1
  field_simp

/-- Exact parent-root logarithmic coordinate formed from the actual
tracked multiplier and the child parameter chart. -/
def parentLogCoordinate (d k : ℕ) (parentMultiplier childChart : ℂ→ℂ) (ξ w : ℂ) : ℂ :=
  (k:ℂ)^2*Complex.log (parentMultiplier (childChart (Complex.exp (w/((d-1:ℕ):ℂ))))/ξ)

theorem parentLogCoordinate_zero {d k : ℕ} {L P : ℂ→ℂ} {ξ : ℂ}
    (hξ : ξ≠0) (hL : L (P 1)=ξ) : parentLogCoordinate d k L P ξ 0=0 := by
  unfold parentLogCoordinate
  rw [zero_div,Complex.exp_zero,hL,div_self hξ,Complex.log_one,mul_zero]

/-- At a satellite attachment the derivative normalization of the
marked-root chart is exactly the parent/child bifurcation derivative
identity. This formula identifies that degree-sensitive input explicitly. -/
theorem parentLogCoordinate_hasDerivAt_zero {d k : ℕ} (hd : 2≤d)
    {L P : ℂ→ℂ} {ξ : ℂ} (hξ : ξ≠0) (hL0 : L (P 1)=ξ)
    (hL : AnalyticAt ℂ L (P 1)) (hP : AnalyticAt ℂ P 1) :
    HasDerivAt (parentLogCoordinate d k L P ξ)
      ((k:ℂ)^2*(deriv L (P 1)*deriv P 1)/(ξ*((d-1:ℕ):ℂ))) 0 := by
  have hD : ((d-1:ℕ):ℂ)≠0 := Nat.cast_ne_zero.2 (by omega)
  have hlin : HasDerivAt (fun w : ℂ=>w/((d-1:ℕ):ℂ)) (((d-1:ℕ):ℂ)⁻¹) 0 := by
    have h := (hasDerivAt_id' (x:=(0:ℂ))).div_const (((d-1:ℕ):ℂ))
    simpa only [one_div] using h
  let u := fun w : ℂ=>Complex.exp (w/((d-1:ℕ):ℂ))
  have hu0 : u 0=1 := by simp [u]
  have hExp : HasDerivAt u (((d-1:ℕ):ℂ)⁻¹) 0 := by
    have H := (Complex.hasDerivAt_exp ((0:ℂ)/((d-1:ℕ):ℂ))).comp 0 hlin
    convert H using 1
    all_goals first | rfl | simp
  have hP' : HasDerivAt P (deriv P 1) (u 0) := by rw [hu0]; exact hP.differentiableAt.hasDerivAt
  let v := P ∘ u
  have hPcomp : HasDerivAt v (deriv P 1*((d-1:ℕ):ℂ)⁻¹) 0 := hP'.comp 0 hExp
  have hv0 : v 0=P 1 := by unfold v; rw [Function.comp_apply,hu0]
  have hL' : HasDerivAt L (deriv L (P 1)) (v 0) := by rw [hv0]; exact hL.differentiableAt.hasDerivAt
  have hLP : HasDerivAt (L ∘ v) (deriv L (P 1)*(deriv P 1*((d-1:ℕ):ℂ)⁻¹)) 0 := hL'.comp 0 hPcomp
  let g := fun w => L (v w)/ξ
  have hg0 : g 0=1 := by unfold g; rw [hv0,hL0,div_self hξ]
  have hFrac : HasDerivAt g (deriv L (P 1)*(deriv P 1*((d-1:ℕ):ℂ)⁻¹)/ξ) 0 := hLP.div_const ξ
  have hlog := Complex.hasDerivAt_log (show (1:ℂ)∈Complex.slitPlane by exact Or.inl (by norm_num : (0:ℝ)<1))
  have hlog' : HasDerivAt Complex.log 1 (g 0) := by rw [hg0]; simpa using hlog
  have hLogComp : HasDerivAt (Complex.log ∘ g)
      (deriv L (P 1)*(deriv P 1*((d-1:ℕ):ℂ)⁻¹)/ξ) 0 := by
    simpa only [one_mul] using hlog'.comp 0 hFrac
  have H := hLogComp.const_mul ((k:ℂ)^2)
  convert H using 1
  · rfl
  · field_simp [hξ,hD]

theorem parentLogCoordinate_re {d k : ℕ} {L P : ℂ→ℂ} {ξ w : ℂ} (hξ : ‖ξ‖=1) :
    (parentLogCoordinate d k L P ξ w).re=
      (k:ℝ)^2*Real.log ‖L (P (Complex.exp (w/((d-1:ℕ):ℂ))))‖ := by
  unfold parentLogCoordinate
  have hre : ((k:ℂ)^2).re=(k:ℝ)^2 := by rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.ofReal_re]
  have him : ((k:ℂ)^2).im=0 := by rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.ofReal_im]
  rw [Complex.mul_re,hre,him,zero_mul,sub_zero,Complex.log_re,norm_div,hξ,div_one]

theorem exponential_root_norm {d : ℕ} {w : ℂ} (_hd : 2≤d) :
    ‖Complex.exp (w/((d-1:ℕ):ℂ))‖=Real.exp (w.re/((d-1:ℕ):ℝ)) := by
  rw [Complex.norm_exp]
  -- Express only the inverse denominator as a real scalar.
  have h : (w/((d-1:ℕ):ℂ)).re=w.re/((d-1:ℕ):ℝ) := by
    rw [div_eq_mul_inv,← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    ring
  exact congrArg Real.exp h

/-- The normalized actual child chart detects the exterior side in the
logarithmic multiplier variable: negative real part would place the
parameter in the very hyperbolic component being studied. -/
theorem child_exterior_re_nonneg {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (A : HyperbolicMultiplierChart d p c) {P : ℂ→ℂ} {r : ℝ}
    (hmatch : EqOn P A.ψ (ball (1:ℂ) r ∩ ball 0 1)) {w : ℂ}
    (hnear : Complex.exp (w/((d-1:ℕ):ℂ))∈ball (1:ℂ) r)
    (hext : P (Complex.exp (w/((d-1:ℕ):ℂ)))∉connectedComponentIn (hyperbolicLocus d) c) : 0≤w.re := by
  by_contra hneg
  have hD : 0<((d-1:ℕ):ℝ) := Nat.cast_pos.2 (by omega)
  have hN : ‖Complex.exp (w/((d-1:ℕ):ℂ))‖<1 := by
    rw [exponential_root_norm hd]
    exact Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (lt_of_not_ge hneg) hD)
  have hU : Complex.exp (w/((d-1:ℕ):ℂ))∈ball (0:ℂ) 1 := mem_ball_zero_iff.2 hN
  apply hext
  rw [hmatch ⟨hnear,hU⟩]
  exact A.ψ_maps hU

/-- Strip estimate for the actual marked child chart and tracked parent
multiplier. The precise source bifurcation identity is the derivative
condition `hSat`; the source common chart bound is `hM`. From these
analytic inputs the quantitative strip is derived on the actual
parameter exterior, without assuming an imaginary-coordinate bound. -/
theorem marked_root_parameter_strip {d k p : ℕ} (hd : 2≤d) {c : ℂ}
    (A : HyperbolicMultiplierChart d p c) {L P : ℂ→ℂ} {ξ : ℂ} (hξ : ‖ξ‖=1)
    {rChild r M : ℝ} (hr : 0<r)
    (hmatch : EqOn P A.ψ (ball (1:ℂ) rChild ∩ ball 0 1))
    (hL0 : L (P 1)=ξ) (hL : AnalyticAt ℂ L (P 1)) (hP : AnalyticAt ℂ P 1)
    (hSat : (k:ℂ)^2*(deriv L (P 1)*deriv P 1)/(ξ*((d-1:ℕ):ℂ))=-1)
    (hZ : DifferentiableOn ℂ (parentLogCoordinate d k L P ξ) (ball 0 r))
    (hM : ∀ w∈ball (0:ℂ) r,‖parentLogCoordinate d k L P ξ w‖≤M)
    {w : ℂ} (hw : w∈ball (0:ℂ) r) (hw0 : w≠0)
    (hnear : Complex.exp (w/((d-1:ℕ):ℂ))∈ball (1:ℂ) rChild)
    (hChild : P (Complex.exp (w/((d-1:ℕ):ℂ)))∉connectedComponentIn (hyperbolicLocus d) c)
    (hParent : 1≤‖L (P (Complex.exp (w/((d-1:ℕ):ℂ))))‖) :
    0≤(T w).im ∧ (T w).im≤2*Real.pi*((M+r)/r^2) := by
  have hξ0 : ξ≠0 := by intro h; rw [h,norm_zero] at hξ; norm_num at hξ
  have hZ0 := parentLogCoordinate_zero (d:=d) (k:=k) hξ0 hL0
  have hZd := (parentLogCoordinate_hasDerivAt_zero (k:=k) hd hξ0 hL0 hL hP).deriv
  rw [hSat] at hZd
  have hrem := holomorphic_quadratic_remainder hr hZ hZ0 hZd hM hw
  have hChildRe := child_exterior_re_nonneg hd A hmatch hnear hChild
  have hParentRe : 0≤(parentLogCoordinate d k L P ξ w).re := by
    rw [parentLogCoordinate_re hξ]
    exact mul_nonneg (sq_nonneg _) (Real.log_nonneg hParent)
  have hWre : w.re≤((M+r)/r^2)*‖w‖^2 := by
    have h := Complex.abs_re_le_norm (parentLogCoordinate d k L P ξ w+w)
    rw [Complex.add_re] at h
    linarith [le_abs_self ((parentLogCoordinate d k L P ξ w).re+w.re)]
  rw [T_im hw0]
  have hden : 0<‖w‖^2 := pow_pos (norm_pos_iff.2 hw0) _
  constructor
  · exact div_nonneg (mul_nonneg (by positivity) hChildRe) hden.le
  · apply (div_le_iff₀ hden).2
    nlinarith [mul_nonneg (show 0≤2*Real.pi by positivity) (sub_nonneg.2 hWre)]

/-! ## Actual periodic-ray marking and local attachment localization -/

theorem norm_pow_sub_pow_le_unit {x y : ℂ} (hx : ‖x‖=1) (hy : ‖y‖=1) (n : ℕ) :
    ‖x^n-y^n‖≤(n:ℝ)*‖x-y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : x^(n+1)-y^(n+1)=x*(x^n-y^n)+(x-y)*y^n := by rw [pow_succ,pow_succ]; ring
    rw [he]
    have h := norm_add_le (x*(x^n-y^n)) ((x-y)*y^n)
    rw [norm_mul,norm_mul,norm_pow,hx,hy,one_pow,one_mul,mul_one] at h
    rw [Nat.cast_succ]
    nlinarith only [h,ih]

open scoped BigOperators in
/-- Explicit degree-independent separation for different q-th roots of
unity, proved by the same polynomial secant as the dynamics. -/
theorem unit_roots_eq_of_close {q : ℕ} (hq : 0<q) {x y : ℂ} (hX : x^q=1) (hY : y^q=1)
    (hx : ‖x‖=1) (hy : ‖y‖=1) (hclose : ‖x-y‖<1/(q:ℝ)) : x=y := by
  by_contra hne
  let S := ∑ j∈Finset.range q,x^j*y^(q-1-j)
  have hS : S=0 := by
    have h := (geom_sum₂_mul x y q)
    change S*(x-y)=x^q-y^q at h
    rw [hX,hY,sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.2 hne)
  have hSdiff : S-(q:ℂ)*y^(q-1)=∑ j∈Finset.range q,(x^j*y^(q-1-j)-y^(q-1)) := by
    unfold S
    rw [Finset.sum_sub_distrib]
    simp
  have hterm : ∀ j∈Finset.range q,‖x^j*y^(q-1-j)-y^(q-1)‖≤(q:ℝ)*‖x-y‖ := by
    intro j hj
    have hjs : j+(q-1-j)=q-1 := by have := Finset.mem_range.1 hj; omega
    have he : x^j*y^(q-1-j)-y^(q-1)=(x^j-y^j)*y^(q-1-j) := by rw [sub_mul,← pow_add,hjs]
    rw [he,norm_mul,norm_pow,hy,one_pow,mul_one]
    exact le_trans (norm_pow_sub_pow_le_unit hx hy j) (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.1 hj).le) (norm_nonneg _))
  have hbound : ‖S-(q:ℂ)*y^(q-1)‖≤(q:ℝ)^2*‖x-y‖ := by
    rw [hSdiff]
    calc
      _ ≤ ∑ j∈Finset.range q,‖x^j*y^(q-1-j)-y^(q-1)‖ := norm_sum_le _ _
      _ ≤ ∑ _j∈Finset.range q,(q:ℝ)*‖x-y‖ := Finset.sum_le_sum hterm
      _ = _ := by simp; ring
  have hqR : 0<(q:ℝ) := Nat.cast_pos.2 hq
  rw [hS,zero_sub,norm_neg,norm_mul,norm_pow,hy,one_pow,mul_one,← Complex.ofReal_natCast,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hqR] at hbound
  have hlt := (lt_div_iff₀ hqR).1 hclose
  nlinarith [mul_pos hqR (sub_pos.2 hlt)]

open DynamicalBoettcherGlobal DynamicalRays ActualDynamicalBoettcher PeriodicParameterExclusion in
/-- If the actual periodic parameter phase lands at a parameter whose
same-phase actual dynamical ray marks the tracked parent cycle, then
the parent multiplier is an actual q-th root of unity, not merely
neutral. The repelling alternative of the snail lemma is excluded by
the actual parameter-phase persistence theorem. -/
theorem marked_periodic_phase_multiplier_root {d p q : ℕ} (hd : 2≤d)
    {a z u : ℂ} (ha : a∈multibrotSet d) (hu : ‖u‖=1) (hp : 0<p) (hq : 0<q)
    (hper : ExactPeriodicPoint d a z p) (hphase : u^(d^(p*q))=u)
    (hcl : a∈closure (phaseParameters d (fun v=>globalPhi d hd v.1 v.2) u))
    (hland : Tendsto (rayPt (fun v=>globalChi d hd v.1 v.2) a u) (𝓝[>] 0) (𝓝 z)) :
    (cycleMultiplier d a z p)^q=1 := by
  have hn : 0<p*q := Nat.mul_pos hp hq
  have hfix : orbitPoint d a z (p*q)=z := (show IsPeriodicPt (criticalIter d a) p z from hper.periodic.2).mul_const q
  have hsnail := PeriodicRaySnail.periodic_ray_snail hd (globalChart d hd) ha hu hn hphase hland
  have he : deriv ((criticalIter d a)^[p*q]) z=cycleMultiplier d a z (p*q) := (hasDerivAt_orbitPoint d a z (p*q)).deriv
  rw [he] at hsnail
  rcases hsnail with h|h
  · rwa [← cycleMultiplier_period_mul hper.periodic q]
  · exact False.elim (periodic_phase_cannot_accumulate_at_repelling_landing hd (globalChart d hd) ha hu hn hphase hfix h hland hcl)

open DynamicalBoettcherGlobal DynamicalRays ActualDynamicalBoettcher PeriodicParameterExclusion in
/-- Local identification of a genuine marked periodic parameter phase
with a specific actual parent attachment. The remaining marking input
is that its actual dynamical ray lands on the tracked parent cycle;
no assertion identifying rays from words alone is made here. -/
theorem actual_nonparabolic_attachment_marked_phase_localization {d p q : ℕ} (hd : 2≤d)
    {c : ℂ} (hc : c∈attractingPeriodLocus d p) (A : HyperbolicMultiplierChart d p c)
    {F : ℂ→ℂ} (hF : ContinuousOn F (closedBall (0:ℂ) 1))
    (hEq : EqOn F A.ψ (ball (0:ℂ) 1)) {ζ : ℂ} (hζ : ‖ζ‖=1)
    (hpar : ζ^(d-1)≠1) (hq : 0<q) (hroot : (ζ^(d-1))^q=1) :
    ∃ (γ : ℂ→ℂ) (δ : ℝ), 0<δ ∧ AnalyticAt ℂ γ (F ζ) ∧
      ∀ a∈ball (F ζ) δ, a∈multibrotSet d → ∀ u : ℂ, ‖u‖=1 → u^(d^(p*q))=u →
        a∈closure (phaseParameters d (fun v=>globalPhi d hd v.1 v.2) u) →
        Tendsto (rayPt (fun v=>globalChi d hd v.1 v.2) a u) (𝓝[>] 0) (𝓝 (γ a)) → a=F ζ := by
  obtain ⟨z,γ,P,r,hr,hz,hγ0,hγ,hper,hLd,hP0,hPd,hP,hPmul,hmatch⟩ :=
    nonparabolic_boundary_analytic_extension hd hc A hF hEq hζ hpar
  let a0 := F ζ
  let ξ := ζ^(d-1)
  let L := fun a=>cycleMultiplier d a (γ a) p
  have hL : AnalyticAt ℂ L a0 := analyticAt_branch_multiplier hγ
  have hL0 : L a0=ξ := by
    have h := hPmul ζ (mem_ball_self hr)
    rw [hP0] at h
    exact h
  have hξ : ‖ξ‖=1 := by unfold ξ; rw [norm_pow,hζ,one_pow]
  let I := hL.hasStrictDerivAt.localInverse L (deriv L a0) a0 hLd
  have hleft : ∀ᶠ a in 𝓝 a0,I (L a)=a := hL.hasStrictDerivAt.eventually_left_inverse hLd
  have hI0 : I ξ=a0 := by rw [← hL0]; exact hleft.self_of_nhds
  have hqR : 0<(q:ℝ) := Nat.cast_pos.2 hq
  have hclose : ∀ᶠ a in 𝓝 a0, ‖L a-ξ‖<1/(q:ℝ) := by
    have h := (hL.continuousAt.sub continuousAt_const).norm.eventually_lt continuousAt_const (show ‖L a0-ξ‖<1/(q:ℝ) by rw [hL0,sub_self,norm_zero]; positivity)
    exact h
  obtain ⟨δ,hδ,Hδ⟩ := Metric.eventually_nhds_iff_ball.1 (hper.and (hleft.and hclose))
  refine ⟨γ,δ,hδ,hγ,?_⟩
  intro a ha hM u hu hup hcl hland
  obtain ⟨hPera,hlefta,hclosea⟩ := Hδ a ha
  have hroota : (L a)^q=1 := marked_periodic_phase_multiplier_root hd hM hu hz.1 hq hPera hup hcl hland
  have hnorma : ‖L a‖=1 := by
    have hh := congrArg norm hroota
    rw [norm_pow,norm_one] at hh
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq.ne').1 hh
  have he := unit_roots_eq_of_close hq hroota hroot hnorma hξ hclosea
  rw [he,hI0] at hlefta
  exact hlefta.symm

open ActualDynamicalBoettcher ActualParameterBoettcher PeriodicParameterExclusion in
/-- Actual external parameter-ray version of the local marking theorem:
the phase-cluster premise is supplied by the genuine landed ray itself. -/
theorem actual_nonparabolic_attachment_marked_ray_localization {d p q : ℕ} (hd : 2≤d)
    {c : ℂ} (hc : c∈attractingPeriodLocus d p) (A : HyperbolicMultiplierChart d p c)
    {F : ℂ→ℂ} (hF : ContinuousOn F (closedBall (0:ℂ) 1))
    (hEq : EqOn F A.ψ (ball (0:ℂ) 1)) {ζ : ℂ} (hζ : ‖ζ‖=1)
    (hpar : ζ^(d-1)≠1) (hq : 0<q) (hroot : (ζ^(d-1))^q=1)
    (E : ParameterRaysCore.ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c) :
    ∃ (γ : ℂ→ℂ) (δ : ℝ), 0<δ ∧ AnalyticAt ℂ γ (F ζ) ∧
      ∀ a∈ball (F ζ) δ, a∈multibrotSet d → ∀ u : ℂ, ‖u‖=1 → u^(d^(p*q))=u →
       Tendsto (ParameterRaysCore.rayPt E u) (𝓝[>] 0) (𝓝 a) →
       Tendsto (DynamicalRays.rayPt (fun v=>globalChi d hd v.1 v.2) a u) (𝓝[>] 0) (𝓝 (γ a)) → a=F ζ := by
  obtain ⟨γ,δ,hδ,hγ,H⟩ := actual_nonparabolic_attachment_marked_phase_localization hd hc A hF hEq hζ hpar hq hroot
  refine ⟨γ,δ,hδ,hγ,?_⟩
  intro a ha hM u hu hphase hParam hDyn
  have hA : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), ParameterRaysCore.rayPt E u s∈phaseParameters d (fun v=>globalPhi d hd v.1 v.2) u := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ActualPeriodicParameterLanding.actual_parameter_ray_in_phase hd E hE hu hs
  have hcl := isClosed_closure.mem_of_tendsto hParam (hA.mono (fun _ hs=>subset_closure hs))
  exact H a ha hM u hu hphase hcl hDyn

end GeneralMultibrot.UnboundedParameterChart

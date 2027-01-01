/-
Private GeneralMultibrot research development.
Genuine analytic child multiplier through the ramified satellite
parameter graph, including all actual nearby noncentral periodic points.
-/
module

public import GeneralMultibrot.UnboundedSatelliteDescent
public import GeneralMultibrot.SatelliteMultiplicityComplete
public import GeneralMultibrot.SatelliteChildPeriod
public import GeneralMultibrot.LevinUniqueCycle

@[expose] public section

noncomputable section
open Filter Topology Set Function Metric Complex
namespace GeneralMultibrot.UnboundedSatelliteChildChart

open UnboundedSatelliteDescent

theorem analytic_descended_derivative {k : ℕ} (hk : 0<k) {f g : ℂ→ℂ} {v : ℂ}
    (hg : AnalyticAt ℂ g 0) (hg0 : g 0=f 0)
    (he : ∀ᶠ s in 𝓝 (0:ℂ),g (s^k)=f s)
    (hlim : Tendsto (fun s : ℂ=>(f s-f 0)/s^k) (𝓝[≠] (0:ℂ)) (𝓝 v)) :
    HasDerivAt g v 0 := by
  have hds : ContinuousAt (dslope g 0) 0 := (hg.dslope _).continuousAt
  have hpow : Tendsto (fun s : ℂ=>s^k) (𝓝[≠] (0:ℂ)) (𝓝 (0:ℂ)) := by
    have h := ((continuous_id : Continuous (id : ℂ→ℂ)).pow k).continuousAt (x:=(0:ℂ))
    change ContinuousAt (fun s : ℂ=>s^k) 0 at h
    have ht := h.tendsto.mono_left (show 𝓝[≠] (0:ℂ)≤𝓝 (0:ℂ) from nhdsWithin_le_nhds)
    simpa [zero_pow hk.ne'] using ht
  have hlimd : Tendsto (fun s : ℂ=>dslope g 0 (s^k)) (𝓝[≠] (0:ℂ)) (𝓝 (deriv g 0)) := by
    rw [← dslope_same]
    exact hds.tendsto.comp hpow
  have hlimd' : Tendsto (fun s : ℂ=>(f s-f 0)/s^k) (𝓝[≠] (0:ℂ)) (𝓝 (deriv g 0)) := by
    apply hlimd.congr'
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,(show ∀ᶠ s : ℂ in 𝓝[≠] (0:ℂ),s≠0 from self_mem_nhdsWithin)] with s hs hn
    rw [dslope_of_ne _ (pow_ne_zero k hn),slope_def_field,sub_zero,hs,hg0]
  rw [← tendsto_nhds_unique hlimd' hlim]
  exact hg.differentiableAt.hasDerivAt

/-- Actual local child multiplier on the entire noncentral satellite
periodic locus. The derivative is with respect to the parent
parameter and is not inferred just from a numerical branch limit. -/
theorem actual_child_multiplier_descended_general {d p q k : ℕ} (hd : 2≤d) (hp : 0<p) (hq : 0<q) (hk : 0<k)
    {γ : ℂ→ℂ} {c0 : ℂ} (hγ : AnalyticAt ℂ γ c0)
    (hfix : ∀ᶠ c in 𝓝 c0,orbitPoint d c (γ c) p=γ c)
    (hroot : (cycleMultiplier d c0 (γ c0) p)^q=1)
    (hDeriv : deriv (fun c=>cycleMultiplier d c (γ c) p) c0≠0)
    (hPetalLow : ∀ i : ℕ, 2 ≤ i → i ≤ k → UnboundedSatelliteBifurcation.movedCoefficient d (p*q) γ i c0=0)
    (hPetalHigh : UnboundedSatelliteBifurcation.movedCoefficient d (p*q) γ (k+1) c0≠0) :
    ∃ M : ℂ→ℂ, AnalyticAt ℂ M c0 ∧ M c0=1 ∧
      HasDerivAt M (-(k:ℂ)*((q:ℂ)*(cycleMultiplier d c0 (γ c0) p)^(q-1)*
        deriv (fun c=>cycleMultiplier d c (γ c) p) c0)) c0 ∧
      (∀ᶠ v : ℂ × ℂ in 𝓝 (c0,γ c0),v.2≠γ v.1 →
        orbitPoint d v.1 v.2 (p*q)=v.2 → cycleMultiplier d v.1 v.2 (p*q)=M v.1) := by
  obtain ⟨C,Z,hC,hZ,hC0,hZ0,hGraph,hSame,hRatio,hCov⟩ :=
    actual_satellite_parameter_graph_complete hd hp hq hk hγ hfix hroot hDeriv hPetalLow hPetalHigh
  let f := fun s : ℂ=>cycleMultiplier d (C s) (Z s) (p*q)
  have hf : AnalyticAt ℂ f 0 := AnalyticAt.comp_of_eq (g:=fun v : ℂ × ℂ=>cycleMultiplier d v.1 v.2 (p*q))
    (analyticAt_cycleMultiplier_joint d (p*q) (C 0,Z 0)) (hC.prod hZ) rfl
  have hf0 : f 0=1 := by
    unfold f
    rw [hC0,hZ0,cycleMultiplier_period_mul ⟨hp,hfix.self_of_nhds⟩,hroot]
  obtain ⟨r,hr,Hr⟩ := hSame
  have hCP : ∃ r : ℝ, 0<r ∧ ∀ x y : ℂ, ‖x‖<r → ‖y‖<r → x^k=y^k → C x=C y := ⟨r,hr,fun x y hx hy he=>(Hr x y hx hy he).1⟩
  have hper := hGraph.mono (fun _ h=>h.2.1)
  obtain ⟨r',hr',HH⟩ := actual_multiplier_power_fiber_invariance hd hp hq hk hC hZ hper hCP hRatio
  obtain ⟨g,hg,hg0,hEq⟩ := analytic_descend_power hk hf ⟨r',hr',HH⟩
  have hRatio' : Tendsto (fun s : ℂ=>(f s-f 0)/s^k) (𝓝[≠] (0:ℂ)) (𝓝 (-(k:ℂ))) := by
    simpa [hf0] using hRatio
  have hgd := analytic_descended_derivative hk hg hg0 hEq hRatio'
  let L := fun c=>cycleMultiplier d c (γ c) p
  let a := fun c=>L c^q-1
  have hL : AnalyticAt ℂ L c0 := analyticAt_branch_multiplier hγ
  have ha : AnalyticAt ℂ a c0 := (hL.pow q).sub analyticAt_const
  have ha0 : a c0=0 := by unfold a L; rw [hroot,sub_self]
  let M := g ∘ a
  have hM : AnalyticAt ℂ M c0 := AnalyticAt.comp_of_eq hg ha ha0
  have hM0 : M c0=1 := by unfold M; rw [Function.comp_apply,ha0,hg0,hf0]
  have had : HasDerivAt a ((q:ℂ)*L c0^(q-1)*deriv L c0) c0 :=
    (hL.differentiableAt.hasDerivAt.pow q).sub_const 1
  have hgda : HasDerivAt g (-(k:ℂ)) (a c0) := by rw [ha0]; exact hgd
  have hMd := hgda.comp c0 had
  refine ⟨M,hM,hM0,hMd,?_⟩
  let U := {s : ℂ | g (s^k)=f s ∧ a (C s)=s^k}
  have hU : U∈𝓝 (0:ℂ) := hEq.and (hGraph.mono (fun _ h=>h.1))
  filter_upwards [hCov U hU] with v hv
  intro hn hper
  obtain ⟨s,hs,hCs,hZs⟩ := hv hn hper
  have hEq' : g (s^k)=f s ∧ a (C s)=s^k := hs
  change cycleMultiplier d v.1 v.2 (p*q)=g (a v.1)
  rw [← hCs,← hZs,hEq'.2,hEq'.1]

/-- The coefficient order and nonzero transversal derivative are actual
theorems for every unicritical satellite root; both explicit assumptions
of the preceding general local graph theorem are discharged here. -/
theorem actual_satellite_child_multiplier {d p q : ℕ} (hd : 2≤d) (hq : 2≤q) {c0 z : ℂ}
    (hz : ExactPeriodicPoint d c0 z p) (hμ : IsPrimitiveRoot (cycleMultiplier d c0 z p) q)
    {γ : ℂ→ℂ} (hγ0 : γ c0=z) (hγ : AnalyticAt ℂ γ c0)
    (hfix : ∀ᶠ c in 𝓝 c0,orbitPoint d c (γ c) p=γ c) :
    ∃ M : ℂ→ℂ, AnalyticAt ℂ M c0 ∧ M c0=1 ∧
      HasDerivAt M (-(q:ℂ)*((q:ℂ)*(cycleMultiplier d c0 (γ c0) p)^(q-1)*
        deriv (fun c=>cycleMultiplier d c (γ c) p) c0)) c0 ∧ deriv M c0≠0 ∧
      (∀ᶠ v : ℂ × ℂ in 𝓝 (c0,z), v.2≠γ v.1 →
        orbitPoint d v.1 v.2 (p*q)=v.2 → cycleMultiplier d v.1 v.2 (p*q)=M v.1) := by
  have hq0 : 0<q := by omega
  have hm0 := hμ.ne_zero hq0.ne'
  have hm1 : cycleMultiplier d c0 z p≠1 := by
    intro h
    have hdiv := hμ.dvd_of_pow_eq_one 1 (by rw [h,one_pow])
    have hle := Nat.le_of_dvd (by norm_num : 0<1) hdiv
    omega
  have hmN : ‖cycleMultiplier d c0 z p‖=1 := Complex.norm_eq_one_of_pow_eq_one hμ.pow_eq_one hq0.ne'
  have hDeriv := Levin.nonrepelling_periodic_multiplier_branch_deriv_ne_zero hd hz hγ0 hγ hfix hm0 hm1 hmN.le
  obtain ⟨hLow,hHigh⟩ := SatelliteMultiplicity.actual_satellite_coefficients hd hq hz hμ
  have hLow' : ∀ i : ℕ, 2 ≤ i → i ≤ q → UnboundedSatelliteBifurcation.movedCoefficient d (p*q) γ i c0=0 := by
    intro i hi hil
    unfold UnboundedSatelliteBifurcation.movedCoefficient
    rw [hγ0]
    exact hLow _ hi hil
  have hHigh' : UnboundedSatelliteBifurcation.movedCoefficient d (p*q) γ (q+1) c0≠0 := by
    unfold UnboundedSatelliteBifurcation.movedCoefficient
    rw [hγ0]
    exact hHigh
  have hroot : (cycleMultiplier d c0 (γ c0) p)^q=1 := by rw [hγ0];exact hμ.pow_eq_one
  obtain ⟨M,hM,hM0,hMd,hEval⟩:= actual_child_multiplier_descended_general hd hz.1 hq0 hq0 hγ hfix hroot hDeriv hLow' hHigh'
  have hMne : deriv M c0≠0 := by
    rw [hMd.deriv,hγ0]
    exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.2 hq0.ne'))
      (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hq0.ne') (pow_ne_zero _ hm0)) hDeriv)
  exact ⟨M,hM,hM0,hMd,hMne,by rwa [hγ0] at hEval⟩

/-- The actual satellite child multiplier has a genuine inverse
parameter coordinate normalized by the degree-(d−1) power on the
conformal parameter disk. -/
theorem satellite_child_inverse_parameter_chart {d p q : ℕ} (hd : 2≤d) (hq : 2≤q) {c0 z : ℂ}
    (hz : ExactPeriodicPoint d c0 z p) (hμ : IsPrimitiveRoot (cycleMultiplier d c0 z p) q)
    {γ : ℂ→ℂ} (hγ0 : γ c0=z) (hγ : AnalyticAt ℂ γ c0)
    (hfix : ∀ᶠ c in 𝓝 c0,orbitPoint d c (γ c) p=γ c) :
    ∃ M P : ℂ→ℂ, AnalyticAt ℂ M c0 ∧ M c0=1 ∧ deriv M c0≠0 ∧
      P 1=c0 ∧ AnalyticAt ℂ P 1 ∧ deriv P 1≠0 ∧
      (∀ᶠ w in 𝓝 (1:ℂ), M (P w)=w^(d-1)) ∧
      deriv P 1=(deriv M c0)⁻¹*((d-1:ℕ):ℂ) ∧
      (q:ℂ)^2*(deriv (fun c=>cycleMultiplier d c (γ c) p) c0*deriv P 1)/
        (cycleMultiplier d c0 z p*((d-1:ℕ):ℂ))=-1 ∧
      (∀ᶠ v : ℂ × ℂ in 𝓝 (c0,z), v.2≠γ v.1 →
        orbitPoint d v.1 v.2 (p*q)=v.2 → cycleMultiplier d v.1 v.2 (p*q)=M v.1) := by
  obtain ⟨M,hM,hM0,hMd,hMne,hEval⟩ := actual_satellite_child_multiplier hd hq hz hμ hγ0 hγ hfix
  let I := hM.hasStrictDerivAt.localInverse M (deriv M c0) c0 hMne
  let P := fun w : ℂ=>I (w^(d-1))
  have hI : AnalyticAt ℂ I 1 := hM0 ▸ hM.analyticAt_localInverse hMne
  have hP : AnalyticAt ℂ P 1 := hI.comp_of_eq ((analyticAt_id : AnalyticAt ℂ (id:ℂ→ℂ) 1).pow (d-1)) (by simp)
  have hI0 : I 1=c0 := hM0 ▸ (hM.hasStrictDerivAt.eventually_left_inverse hMne).self_of_nhds
  have hP0 : P 1=c0 := by unfold P;rw [one_pow,hI0]
  have hId : HasDerivAt I (deriv M c0)⁻¹ 1 := hM0 ▸ (hM.hasStrictDerivAt.to_localInverse hMne).hasDerivAt
  have hPd0 := hId.comp_of_eq 1 (hasDerivAt_pow (d-1) (1:ℂ)) (by simp)
  have hPd : deriv P 1=(deriv M c0)⁻¹*((d-1:ℕ):ℂ) := by
    have hh := hPd0.deriv
    change deriv P 1=(deriv M c0)⁻¹*(((d-1:ℕ):ℂ)*(1:ℂ)^((d-1)-1)) at hh
    simpa only [one_pow,mul_one] using hh
  have hD : ((d-1:ℕ):ℂ)≠0 := Nat.cast_ne_zero.2 (by omega)
  have hPne : deriv P 1≠0 := by rw [hPd]; exact mul_ne_zero (inv_ne_zero hMne) hD
  have hright : ∀ᶠ t in 𝓝 (1:ℂ), M (I t)=t := hM0 ▸ hM.hasStrictDerivAt.eventually_right_inverse hMne
  have hpow : ContinuousAt (fun w : ℂ=>w^(d-1)) 1 := by fun_prop
  have hpEq : ∀ᶠ w in 𝓝 (1:ℂ), M (P w)=w^(d-1) := by
    have hh := hpow.tendsto
    change Tendsto (fun w : ℂ=>w^(d-1)) (𝓝 1) (𝓝 ((1:ℂ)^(d-1))) at hh
    rw [one_pow] at hh
    exact hh.eventually hright
  let ξ := cycleMultiplier d c0 z p
  let L := fun c=>cycleMultiplier d c (γ c) p
  have hξ : ξ≠0 := hμ.ne_zero (by omega)
  have hq0 : (q:ℂ)≠0 := Nat.cast_ne_zero.2 (by omega)
  have hξpow : ξ^q=1 := hμ.pow_eq_one
  have hPow : ξ^(q-1)*ξ=1 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1≤q),hξpow]
  have hMul : deriv M c0=-(q:ℂ)*((q:ℂ)*ξ^(q-1)*deriv L c0) := by rw [hMd.deriv,hγ0]
  have hLne : deriv L c0≠0 := by intro he;rw [hMul,he,mul_zero,mul_zero] at hMne;exact hMne rfl
  have hInv : ξ^(q-1)=ξ⁻¹ := by
    have hh := (eq_div_iff hξ).2 hPow
    simpa [one_div] using hh
  refine ⟨M,P,hM,hM0,hMne,hP0,hP,hPne,hpEq,hPd,?_,hEval⟩
  change (q:ℂ)^2*(deriv L c0*deriv P 1)/(ξ*((d-1:ℕ):ℂ))=-1
  rw [hPd,hMul,hInv]
  field_simp [hξ,hq0,hD,hLne]

open UnboundedParameterChart

/-- The limit of a tracked child orbit at a satellite root still has
the true return period as a multiple, but not necessarily minimal
period. This distinction permits the exact parabolic case. -/
theorem boundary_tracked_periodic_mark {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈attractingPeriodLocus d p) (A : HyperbolicMultiplierChart d p c)
    {F : ℂ→ℂ} (hF : ContinuousOn F (closedBall (0:ℂ) 1))
    (hEq : EqOn F A.ψ (ball (0:ℂ) 1)) {ζ : ℂ} (hζ : ‖ζ‖=1) :
    ∃ z : ℂ, PeriodicPointOfPeriod d (F ζ) z p ∧ cycleMultiplier d (F ζ) z p=ζ^(d-1) ∧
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
  rw [← ha]
  exact ⟨z,⟨hp,hfix⟩,hm,hv⟩

/-- The ramified child multiplier just constructed is the multiplier
of the given actual hyperbolic component near its marked satellite
root, not an unrelated algebraic branch. The proof first aligns the
compact interior mark graph by a periodic orbit shift, then uses a
local attracting continuation and the analytic identity theorem. -/
theorem actual_satellite_child_chart_matches {d p q : ℕ} (hd : 2≤d) (hq : 2≤q)
    {c0 z c : ℂ} (hz : ExactPeriodicPoint d c0 z p)
    (hμ : IsPrimitiveRoot (cycleMultiplier d c0 z p) q)
    {γ : ℂ→ℂ} (hγ0 : γ c0=z) (hγ : AnalyticAt ℂ γ c0)
    (hfix : ∀ᶠ a in 𝓝 c0,orbitPoint d a (γ a) p=γ a)
    (hc : c∈attractingPeriodLocus d (p*q)) (A : HyperbolicMultiplierChart d (p*q) c)
    {F : ℂ→ℂ} (hF : ContinuousOn F (closedBall (0:ℂ) 1)) (hEq : EqOn F A.ψ (ball (0:ℂ) 1))
    (hF0 : F 1=c0) :
    ∃ M P : ℂ→ℂ, ∃ r : ℝ, 0<r ∧ AnalyticAt ℂ M c0 ∧ M c0=1 ∧ deriv M c0≠0 ∧
      P 1=c0 ∧ AnalyticOnNhd ℂ P (ball 1 r) ∧ deriv P 1≠0 ∧
      (∀ w∈ball 1 r,M (P w)=w^(d-1)) ∧ EqOn P A.ψ (ball 1 r ∩ ball 0 1) ∧
      (q:ℂ)^2*(deriv (fun a=>cycleMultiplier d a (γ a) p) c0*deriv P 1)/
        (cycleMultiplier d c0 z p*((d-1:ℕ):ℂ))=-1 := by
  obtain ⟨M,P,hM,hM0,hMne,hP0,hP,hPne,hPeq,hPd,hSat,hEval⟩ :=
    satellite_child_inverse_parameter_chart hd hq hz hμ hγ0 hγ hfix
  let I := hM.hasStrictDerivAt.localInverse M (deriv M c0) c0 hMne
  have hleft : ∀ᶠ a in 𝓝 c0,I (M a)=a := hM.hasStrictDerivAt.eventually_left_inverse hMne
  have hPconv : Tendsto P (𝓝 1) (𝓝 c0) := hP0 ▸ hP.continuousAt.tendsto
  obtain ⟨rP,hrP,HP⟩ := Metric.eventually_nhds_iff_ball.1 (hP.eventually_analyticAt.and (hPeq.and (hPconv.eventually hleft)))
  have hFconv : Tendsto F (𝓝[closedBall (0:ℂ) 1] (1:ℂ)) (𝓝 c0) := by
    rw [← hF0]
    exact (hF 1 (mem_closedBall_zero_iff.2 (by simp))).tendsto
  have hFD := hFconv.eventually (hM.eventually_analyticAt.and (hγ.eventually_analyticAt.and (hfix.and hleft)))
  obtain ⟨rF,hrF,HF⟩ := Metric.mem_nhdsWithin_iff.1 hFD
  let r := min rP rF
  have hr : 0<r := lt_min hrP hrF
  let U := ball (1:ℂ) r∩ball (0:ℂ) 1
  have hU : IsOpen U := isOpen_ball.inter isOpen_ball
  have hUconn : IsPreconnected U := ((convex_ball (1:ℂ) r).inter (convex_ball (0:ℂ) 1)).isPreconnected
  have hUD : ∀ w∈U, AnalyticAt ℂ M (A.ψ w) ∧ AnalyticAt ℂ γ (A.ψ w) ∧
      orbitPoint d (A.ψ w) (γ (A.ψ w)) p=γ (A.ψ w) ∧ I (M (A.ψ w))=A.ψ w := by
    intro w hw
    have hh := HF ⟨ball_subset_ball (min_le_right _ _) hw.1,ball_subset_closedBall hw.2⟩
    change AnalyticAt ℂ M (F w) ∧ AnalyticAt ℂ γ (F w) ∧ orbitPoint d (F w) (γ (F w)) p=γ (F w) ∧ I (M (F w))=F w at hh
    rwa [hEq hw.2] at hh
  have hComp : AnalyticOnNhd ℂ (M ∘ A.ψ) U := fun w hw=>(hUD w hw).1.comp (A.ψ_analytic w hw.2)
  obtain ⟨z0,hz0,hm0,hmark⟩ := boundary_tracked_periodic_mark hd hc A hF hEq (show ‖(1:ℂ)‖=1 by simp)
  rw [hF0] at hz0 hm0 hmark
  rw [one_pow] at hm0
  let m := minimalPeriod (criticalIter d c0) z0
  have hz0m : ExactPeriodicPoint d c0 z0 m := periodicPoint_minimalPeriod hz0
  obtain ⟨k,hk⟩ := (show IsPeriodicPt (criticalIter d c0) (p*q) z0 from hz0.2).minimalPeriod_dvd
  have hk0 : 0<k := by
    by_contra! hn
    have hek : k=0 := Nat.eq_zero_of_le_zero hn
    rw [hek,mul_zero] at hk
    exact hz0.1.ne' hk
  have hpowm : (cycleMultiplier d c0 z0 m)^k=1 := by rw [← cycleMultiplier_period_mul hz0m.periodic,← hk,hm0]
  have hnm : ‖cycleMultiplier d c0 z0 m‖=1 := Complex.norm_eq_one_of_pow_eq_one hpowm hk0.ne'
  have hnz : ‖cycleMultiplier d c0 z p‖=1 := Complex.norm_eq_one_of_pow_eq_one hμ.pow_eq_one (by omega)
  obtain ⟨j,hj⟩ := LevinMixed.nonrepelling_cycles_same_orbit hd hz0m hz hnm.le hnz.le
  let G := interiorMarkGraph A
  let l : Filter (ℂ × ℂ × ℂ) := 𝓝[G] (1,c0,z0)
  have hnb : l.NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmark
  have hG : ∀ᶠ v in l,v∈G := self_mem_nhdsWithin
  have hwlim : Tendsto (Prod.fst : ℂ × ℂ × ℂ→ℂ) l (𝓝 1) := continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have halim : Tendsto (fun v : ℂ × ℂ × ℂ=>v.2.1) l (𝓝 c0) := (continuous_fst.comp continuous_snd).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hzlim : Tendsto (fun v : ℂ × ℂ × ℂ=>v.2.2) l (𝓝 z0) := (continuous_snd.comp continuous_snd).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  let Y := fun v : ℂ × ℂ × ℂ=>orbitPoint d v.2.1 v.2.2 j
  have hYlim : Tendsto Y l (𝓝 z) := by
    rw [← hj]
    exact (continuous_orbitPoint_joint d j).continuousAt.tendsto.comp (halim.prodMk_nhds hzlim)
  obtain ⟨δ,hδ,Hδ⟩ := Metric.eventually_nhds_iff_ball.1 hEval
  have hmarknear := (halim.prodMk_nhds hYlim).eventually (ball_mem_nhds (c0,z) hδ)
  have hWnear := hwlim.eventually (ball_mem_nhds (1:ℂ) hr)
  obtain ⟨v,hv,hvnear,hwnear⟩ := (hG.and (hmarknear.and hWnear)).exists
  let w0 := v.1
  let a0 := v.2.1
  let y0 := Y v
  have hw0 : w0∈U := ⟨hwnear,hv.1⟩
  have ha0 : a0=A.ψ w0 := hv.2.1
  have hzper : ExactPeriodicPoint d a0 v.2.2 (p*q) := hv.2.2.1
  have hyper : ExactPeriodicPoint d a0 y0 (p*q) := by
    refine ⟨hzper.1,?_⟩
    change minimalPeriod (criticalIter d a0) ((criticalIter d a0)^[j] v.2.2)=p*q
    rw [minimalPeriod_apply_iterate (mk_mem_periodicPts hzper.1 hzper.periodic.2),hzper.2]
  have hym : cycleMultiplier d a0 y0 (p*q)=w0^(d-1) := by
    unfold y0 Y
    rw [cycleMultiplier_periodic_shift hzper.periodic]
    exact hv.2.2.2
  have hyat : ‖cycleMultiplier d a0 y0 (p*q)‖<1 := by
    rw [hym,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw0.2) (by omega)
  have hyne : y0≠γ a0 := by
    intro he
    have hparfix : orbitPoint d a0 (γ a0) p=γ a0 := ha0 ▸ (hUD w0 hw0).2.2.1
    have hper := (show IsPeriodicPt (criticalIter d a0) p (γ a0) from hparfix).minimalPeriod_dvd
    rw [← he,hyper.2] at hper
    have hle := Nat.le_of_dvd hz.1 hper
    have hlt : p<p*q := by simpa using Nat.mul_lt_mul_of_pos_left (show 1<q by omega) hz.1
    exact (not_le_of_gt hlt) hle
  have hy1 : cycleMultiplier d a0 y0 (p*q)≠1 := by
    intro h;rw [h,norm_one] at hyat;exact (lt_irrefl 1) hyat
  obtain ⟨α,hα0,hα,hαfix⟩ := exists_analytic_periodic_branch hyper.periodic.2 hy1
  have hαex := exactPeriod_persists_branch hyper hα0 hα.continuousAt hαfix
  have hγa : AnalyticAt ℂ γ a0 := ha0 ▸ (hUD w0 hw0).2.1
  have hαne : ∀ᶠ a in 𝓝 a0,α a≠γ a := by
    have h := (hα.continuousAt.sub hγa.continuousAt).eventually_ne (show α a0-γ a0≠0 by rw [hα0];exact sub_ne_zero.2 hyne)
    exact h.mono (fun _ hh=>sub_ne_zero.1 hh)
  have hNear : ∀ᶠ a in 𝓝 a0,(a,α a)∈ball (c0,z) δ := by
    have hh : (a0,α a0)∈ball (c0,z) δ := by rw [hα0];exact hvnear
    exact (continuousAt_id.prodMk hα.continuousAt).eventually (isOpen_ball.eventually_mem hh)
  have hαm : ContinuousAt (fun a=>cycleMultiplier d a (α a) (p*q)) a0 :=
    (analyticAt_branch_multiplier hα).continuousAt
  have hαat : ∀ᶠ a in 𝓝 a0,‖cycleMultiplier d a (α a) (p*q)‖<1 :=
    hαm.norm.eventually_lt continuousAt_const (by rw [hα0];exact hyat)
  have hE : ∀ᶠ a in 𝓝 a0, M a=attractingMultiplier d (p*q) a := by
    filter_upwards [hαex,hαne,hNear,hαat] with a ha hn hnear hat
    exact (Hδ (a,α a) hnear hn ha.periodic.2).symm.trans (attractingMultiplier_eq_of_exact_attracting hd ha hat).symm
  have hψconv : Tendsto A.ψ (𝓝 w0) (𝓝 a0) := ha0.symm ▸ (A.ψ_analytic w0 hw0.2).continuousAt.tendsto
  have hLoc : (M ∘ A.ψ)=ᶠ[𝓝 w0] (fun w:ℂ=>w^(d-1)) := by
    filter_upwards [hψconv.eventually hE,hU.eventually_mem hw0] with w hw hwu
    exact hw.trans (A.normalize w hwu.2)
  have hpow : AnalyticOnNhd ℂ (fun w : ℂ=>w^(d-1)) U := fun _ _=>(analyticAt_id.pow _)
  have he := hComp.eqOn_of_preconnected_of_eventuallyEq hpow hUconn hw0 hLoc
  refine ⟨M,P,r,hr,hM,hM0,hMne,hP0,?_,hPne,?_,?_,hSat⟩
  · intro w hw
    exact (HP w (ball_subset_ball (min_le_left _ _) hw)).1
  · intro w hw
    exact (HP w (ball_subset_ball (min_le_left _ _) hw)).2.1
  · intro w hw
    have hpw := HP w (ball_subset_ball (min_le_left _ _) hw.1)
    have hmw : M (P w)=M (A.ψ w) := hpw.2.1.trans (he hw).symm
    calc
      P w=I (M (P w)) := hpw.2.2.symm
      _=I (M (A.ψ w)) := congrArg I hmw
      _=A.ψ w := (hUD w hw).2.2.2

/-- Genuine local satellite parameter strip for the two actual
adjacent components. This is a local statement; no period-independent
analytic radius is asserted. -/
theorem actual_satellite_two_component_strip {d p q : ℕ} (hd : 2≤d) (hq : 2≤q)
    {cPar cChild : ℂ}
    (hcPar : cPar∈attractingPeriodLocus d p) (hcChild : cChild∈attractingPeriodLocus d (p*q))
    (APar : HyperbolicMultiplierChart d p cPar) (AChild : HyperbolicMultiplierChart d (p*q) cChild)
    {FPar FChild : ℂ→ℂ}
    (hFPar : ContinuousOn FPar (closedBall (0:ℂ) 1)) (hEqPar : EqOn FPar APar.ψ (ball (0:ℂ) 1))
    (hFChild : ContinuousOn FChild (closedBall (0:ℂ) 1)) (hEqChild : EqOn FChild AChild.ψ (ball (0:ℂ) 1))
    {ζ : ℂ} (hζ : ‖ζ‖=1) (hξ : IsPrimitiveRoot (ζ^(d-1)) q) (hAttach : FChild 1=FPar ζ) :
    ∃ P : ℂ→ℂ, ∃ r C : ℝ, 0<r ∧ 0<C ∧ P 1=FPar ζ ∧
      AnalyticAt ℂ P 1 ∧ EqOn P AChild.ψ (ball 1 r ∩ ball 0 1) ∧
      (∀ w∈ball (0:ℂ) r,w≠0 →
        P (Complex.exp (w/((d-1:ℕ):ℂ)))∉connectedComponentIn (hyperbolicLocus d) cPar →
        P (Complex.exp (w/((d-1:ℕ):ℂ)))∉connectedComponentIn (hyperbolicLocus d) cChild →
        0≤(T w).im ∧ (T w).im≤C) := by
  have hξ1 : ζ^(d-1)≠1 := by
    intro he
    have hdiv := hξ.dvd_of_pow_eq_one 1 (by rw [he,one_pow])
    have hle := Nat.le_of_dvd (by norm_num : 0<1) hdiv
    omega
  obtain ⟨z,γ,hz,hγ0,hγ,hper,hm,hLd,hParRep⟩ :=
    nonparabolic_boundary_local_exterior_repelling hd hcPar APar hFPar hEqPar hζ hξ1
  let c0 := FPar ζ
  let ξ := ζ^(d-1)
  let L := fun a=>cycleMultiplier d a (γ a) p
  have hμ : IsPrimitiveRoot (cycleMultiplier d c0 z p) q := hm.symm ▸ hξ
  have hfix := hper.mono (fun _ h=>h.periodic.2)
  obtain ⟨M,P,rChild,hrChild,hM,hM0,hMne,hP0,hP,hPne,hMP,hmatch,hSat⟩ :=
    actual_satellite_child_chart_matches hd hq hz hμ hγ0 hγ hfix hcChild AChild hFChild hEqChild hAttach
  have hξN : ‖ξ‖=1 := by unfold ξ;rw [norm_pow,hζ,one_pow]
  have hξ0 : ξ≠0 := hξ.ne_zero (by omega)
  have hL0 : L (P 1)=ξ := by unfold L;rw [hP0,hγ0];exact hm
  have hLa : AnalyticAt ℂ L (P 1) := by rw [hP0];exact analyticAt_branch_multiplier hγ
  have hPa := hP 1 (mem_ball_self hrChild)
  have hSat' : (q:ℂ)^2*(deriv L (P 1)*deriv P 1)/(ξ*((d-1:ℕ):ℂ))=-1 := by
    unfold ξ
    rw [hP0,← hm]
    exact hSat
  let E := fun w : ℂ=>Complex.exp (w/((d-1:ℕ):ℂ))
  have hD : ((d-1:ℕ):ℂ)≠0 := Nat.cast_ne_zero.2 (by omega)
  have hEa : AnalyticAt ℂ E 0 := ((analyticAt_id : AnalyticAt ℂ (id:ℂ→ℂ) 0).fun_div analyticAt_const hD).cexp
  have hE0 : E 0=1 := by simp [E]
  let B := P ∘ E
  have hBa : AnalyticAt ℂ B 0 := hPa.comp_of_eq hEa hE0
  have hB0 : B 0=P 1 := congrArg P hE0
  have hBV : Tendsto B (𝓝 0) (𝓝 c0) := by unfold c0;rw [← hP0,← hB0];exact hBa.continuousAt.tendsto
  have hLA : AnalyticAt ℂ (L ∘ B) 0 := hLa.comp_of_eq hBa hB0
  have hf : AnalyticAt ℂ (fun w=>L (B w)/ξ) 0 := hLA.fun_div analyticAt_const hξ0
  have hf0 : L (B 0)/ξ=1 := by rw [hB0,hL0,div_self hξ0]
  have hfSlit : L (B 0)/ξ∈Complex.slitPlane := by rw [hf0];exact Or.inl (by norm_num : (0:ℝ)<1)
  let Z := parentLogCoordinate d q L P ξ
  have hZ : AnalyticAt ℂ Z 0 := analyticAt_const.fun_mul (hf.clog hfSlit)
  have hZ0 : Z 0=0 := parentLogCoordinate_zero hξ0 hL0
  have hBound : ∀ᶠ w in 𝓝 (0:ℂ), ‖Z w‖<1 := hZ.continuousAt.norm.eventually_lt continuousAt_const (by rw [hZ0,norm_zero];norm_num)
  have hEnear : ∀ᶠ w in 𝓝 (0:ℂ),E w∈ball 1 rChild := hEa.continuousAt.eventually (by rw [hE0];exact ball_mem_nhds _ hrChild)
  have hParNear := hBV.eventually hParRep
  obtain ⟨r0,hr0,H0⟩ := Metric.eventually_nhds_iff_ball.1 (hZ.eventually_analyticAt.and (hBound.and (hEnear.and hParNear)))
  let r := min r0 rChild
  have hr : 0<r := lt_min hr0 hrChild
  let C := 2*Real.pi*((1+r)/r^2)
  have hC : 0<C := by unfold C;positivity
  refine ⟨P,r,C,hr,hC,hP0,hPa,?_,?_⟩
  · intro w hw
    exact hmatch ⟨ball_subset_ball (min_le_right _ _) hw.1,hw.2⟩
  · intro w hw hw0 hParExt hChildExt
    have hdw : w∈ball (0:ℂ) r0 := ball_subset_ball (min_le_left _ _) hw
    have H := H0 w hdw
    have hZDiff : DifferentiableOn ℂ Z (ball (0:ℂ) r) := fun a ha=>
      (H0 a (ball_subset_ball (min_le_left _ _) ha)).1.differentiableAt.differentiableWithinAt
    have hMbound : ∀ w∈ball (0:ℂ) r,‖Z w‖≤1 := fun a ha=>
      (H0 a (ball_subset_ball (min_le_left _ _) ha)).2.1.le
    exact marked_root_parameter_strip hd AChild hξN hr hmatch hL0 hLa hPa hSat'
      hZDiff hMbound hw hw0 H.2.2.1 hChildExt (H.2.2.2 hParExt)

end GeneralMultibrot.UnboundedSatelliteChildChart

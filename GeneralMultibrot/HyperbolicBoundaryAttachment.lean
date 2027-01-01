/-
Actual boundary attachment classification: same-period components have disjoint
closures unless equal, and a meeting pair has parent/satellite periods determined
by the unique actual neutral cycle.
-/
module

public import GeneralMultibrot.HyperbolicBoundaryJordan

@[expose] public section

open Set Filter Topology Metric Function Complex
open scoped BigOperators

namespace GeneralMultibrot
open GeneralMultibrot.LocalPeriodicMultiplier

/-- Near an actual neutral exact p-phase, if exact n-cycle parameters accumulate there,
then n is either p or p times the primitive multiplier order. -/
theorem exact_period_of_neutral_phase_closure {d p n : ℕ} {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) (hn : PeriodicPointOfPeriod d c z n)
    (hcl : (c,z)∈closure {v : ℂ × ℂ | ExactPeriodicPoint d v.1 v.2 n}) :
    n=p ∨ ∃ q : ℕ,2≤q ∧ IsPrimitiveRoot (cycleMultiplier d c z p) q ∧ n=p*q := by
  let muParent := cycleMultiplier d c z p
  obtain ⟨k,hk⟩ := (show IsPeriodicPt (criticalIter d c) n z from hn.2).minimalPeriod_dvd
  rw [hz.2] at hk
  have hk0 : 0<k := by
    by_contra! h
    have hh : k=0 := by omega
    rw [hh,mul_zero] at hk
    exact hn.1.ne' hk
  have hmN : cycleMultiplier d c z n=muParent^k := by rw [hk,cycleMultiplier_multiple hz.periodic]
  by_cases hm1 : cycleMultiplier d c z n=1
  · have hpow : muParent^k=1 := hmN.symm.trans hm1
    let q := orderOf muParent
    have hq0 : 0<q := (isOfFinOrder_iff_pow_eq_one.2 ⟨k,hk0,hpow⟩).orderOf_pos
    have hprim : IsPrimitiveRoot muParent q := IsPrimitiveRoot.orderOf muParent
    obtain ⟨l,hl⟩ := (hprim.pow_eq_one_iff_dvd k).1 hpow
    have hl0 : 0<l := by
      by_contra! h
      have hh : l=0 := by omega
      rw [hh,mul_zero] at hl
      exact hk0.ne' hl
    have hN : n=(p*q)*l := by rw [hk,hl,Nat.mul_assoc]
    have hpq : PeriodicPointOfPeriod d c z (p*q) :=
      ⟨Nat.mul_pos hz.1 hq0,by
        simpa only [orbitPoint,Function.iterate_mul] using
          (Function.iterate_fixed (show (criticalIter d c)^[p] z=z from hz.periodic.2) q)⟩
    have hmpq : cycleMultiplier d c z (p*q)=1 := by rw [cycleMultiplier_multiple hz.periodic];exact hprim.pow_eq_one
    have hreduce := eventual_iterate_unit_reduction hl0 hpq hmpq
    rw [← hN] at hreduce
    obtain ⟨v,hv,hvx⟩ := mem_closure_iff_nhds.mp hcl _ hreduce
    have hpv : IsPeriodicPt (criticalIter d v.1) (p*q) v.2 := hv hvx.periodic.2
    have hle := hpv.minimalPeriod_le (Nat.mul_pos hz.1 hq0)
    rw [hvx.2] at hle
    have hge : p*q≤n := by rw [hN];exact Nat.le_mul_of_pos_right _ hl0
    have he : n=p*q := le_antisymm hle hge
    by_cases hq1 : q=1
    · left;rw [he,hq1,mul_one]
    · exact Or.inr ⟨q,by omega,hprim,he⟩
  · have hM1 : muParent≠1 := by intro he;apply hm1;rw [hmN,he,one_pow]
    obtain ⟨ψ,hψ0,hψ,hfix⟩ := exists_analytic_periodic_branch hz.periodic.2 hM1
    have hfixN : ∀ᶠ t in 𝓝 c,orbitPoint d t (ψ t) n=ψ t := by
      filter_upwards [hfix] with t ht
      rw [hk]
      simpa only [orbitPoint,Function.iterate_mul] using
        (Function.iterate_fixed (show (criticalIter d t)^[p] (ψ t)=ψ t from ht) k)
    have hnear := eventual_periodic_point_eq_branch hψ0 hψ.continuousAt hfixN hm1
    have hfix' : ∀ᶠ v : ℂ × ℂ in 𝓝 (c,z),orbitPoint d v.1 (ψ v.1) p=ψ v.1 :=
      (show Tendsto (Prod.fst : ℂ × ℂ→ℂ) (𝓝 (c,z)) (𝓝 c) from continuous_fst.continuousAt.tendsto).eventually hfix
    obtain ⟨v,⟨hv,hfv⟩,hvx⟩ := mem_closure_iff_nhds.mp hcl _ (inter_mem hnear hfix')
    have hve := hv hvx.periodic.2
    have hpv : IsPeriodicPt (criticalIter d v.1) p v.2 := by rw [hve];exact hfv
    have hle := hpv.minimalPeriod_le hz.1
    rw [hvx.2] at hle
    have hge : p≤n := by rw [hk];exact Nat.le_mul_of_pos_right _ hk0
    exact Or.inl (le_antisymm hle hge)

/-- Actual phase at a boundary of a hyperbolic component is in the joint closure of the
component's attracting exact positive-period points. -/
theorem HyperbolicMultiplierChart.neutral_boundary_phase_closure {d p : ℕ} (hd : 2≤d)
    {c : ℂ} (hc : c∈attractingPeriodLocus d p) (A : HyperbolicMultiplierChart d p c)
    {F : ℂ→ℂ} (hF : ContinuousOn F (closedBall 0 1)) (hEq : EqOn F A.ψ (ball 0 1))
    {x z : ℂ} (hx : ‖x‖=1) (hz : PeriodicPointOfPeriod d (F x) z p)
    (hm : ‖cycleMultiplier d (F x) z p‖≤1) :
    (F x,z)∈closure {v : ℂ × ℂ | ExactPeriodicPoint d v.1 v.2 p} := by
  rw [mem_closure_iff_nhds]
  intro U hU
  have hr := A.eventual_radial_phase hd hc hF hEq hx hz hm hU
  have hcl : (1:ℝ)∈closure (Ioo (0:ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0:ℝ)≠1)]
    exact right_mem_Icc.2 (by norm_num)
  have : (𝓝[Ioo (0:ℝ) 1] 1).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  obtain ⟨t,w,hw,hwp,_⟩ := hr.exists
  exact ⟨(F ((t:ℂ)*x),w),hw,hwp⟩

/-- Two actual hyperbolic components of the same exact period cannot have intersecting
closures unless they are the same component. -/
theorem same_period_hyperbolic_closure_intersect_eq {d p : ℕ} (hd : 2≤d) {a b x : ℂ}
    (ha : a∈attractingPeriodLocus d p) (hb : b∈attractingPeriodLocus d p)
    (hxA : x∈closure (connectedComponentIn (hyperbolicLocus d) a))
    (hxB : x∈closure (connectedComponentIn (hyperbolicLocus d) b)) :
    connectedComponentIn (hyperbolicLocus d) a=connectedComponentIn (hyperbolicLocus d) b := by
  let H := connectedComponentIn (hyperbolicLocus d) a
  let J := connectedComponentIn (hyperbolicLocus d) b
  have hH : IsOpen H := isOpen_hyperbolicComponent d a
  have hJ : IsOpen J := isOpen_hyperbolicComponent d b
  have eqOfOverlap (u : ℂ) (huH : u∈H) (huJ : u∈J) : H=J :=
    (connectedComponentIn_eq huH).trans (connectedComponentIn_eq huJ).symm
  by_cases hxH : x∈H
  · obtain ⟨u,huH,huJ⟩ := mem_closure_iff_nhds.mp hxB H (hH.mem_nhds hxH)
    exact eqOfOverlap u huH huJ
  by_cases hxJ : x∈J
  · obtain ⟨u,huJ,huH⟩ := mem_closure_iff_nhds.mp hxA J (hJ.mem_nhds hxJ)
    exact eqOfOverlap u huH huJ
  obtain ⟨A⟩ := hyperbolicComponent_biholomorphic_multiplier_chart hd ha
  obtain ⟨B⟩ := hyperbolicComponent_biholomorphic_multiplier_chart hd hb
  obtain ⟨F,hF,hFEq,hFImg,hFfront,hFrel⟩ := A.continuous_closedDisk_extension hd ha
  obtain ⟨G,hG,hGEq,hGImg,hGfront,hGrel⟩ := B.continuous_closedDisk_extension hd hb
  have hxFH : x∈F '' sphere 0 1 := by rw [hFfront,hH.frontier_eq];exact ⟨hxA,hxH⟩
  have hxFJ : x∈G '' sphere 0 1 := by rw [hGfront,hJ.frontier_eq];exact ⟨hxB,hxJ⟩
  obtain ⟨ζ,hζ,hζx⟩ := hxFH
  obtain ⟨η,hη,hηx⟩ := hxFJ
  have hζN : ‖ζ‖=1 := by simpa only [mem_sphere,dist_zero_right] using hζ
  have hηN : ‖η‖=1 := by simpa only [mem_sphere,dist_zero_right] using hη
  obtain ⟨z,hz,hmz⟩ := hFrel ζ (sphere_subset_closedBall hζ)
  obtain ⟨w,hw,hmw⟩ := hGrel η (sphere_subset_closedBall hη)
  rw [hζx] at hz hmz
  rw [hηx] at hw hmw
  have hm : ‖cycleMultiplier d x z p‖=1 := by rw [hmz,norm_pow,hζN,one_pow]
  have hm' : ‖cycleMultiplier d x w p‖=1 := by rw [hmw,norm_pow,hηN,one_pow]
  have hePow : ζ^(d-1)=η^(d-1) := hmz.symm.trans
    ((nonrepelling_same_period_multiplier_unique hd hz hw hm.le hm'.le).trans hmw)
  obtain ⟨U,hU,hUnique⟩ := local_neutral_multiplier_parameter_unique hd hz hm
  have hzF : PeriodicPointOfPeriod d (F ζ) z p := hζx.symm ▸ hz
  have hzG : PeriodicPointOfPeriod d (G η) z p := hηx.symm ▸ hz
  have hmF : ‖cycleMultiplier d (F ζ) z p‖≤1 := by rw [hζx];exact hm.le
  have hmG : ‖cycleMultiplier d (G η) z p‖≤1 := by rw [hηx];exact hm.le
  have hUF : U∈𝓝 (F ζ,z) := by rw [hζx];exact hU
  have hUG : U∈𝓝 (G η,z) := by rw [hηx];exact hU
  have hrf := A.eventual_radial_phase hd ha hF hFEq hζN hzF hmF hUF
  have hrg := B.eventual_radial_phase hd hb hG hGEq hηN hzG hmG hUG
  have hall : ∀ᶠ t : ℝ in 𝓝[Ioo (0:ℝ) 1] 1,H=J := by
    filter_upwards [self_mem_nhdsWithin,hrf,hrg] with t ht htf htg
    obtain ⟨u,hu,hup,hμu⟩ := htf
    obtain ⟨v,hv,hvp,hμv⟩ := htg
    have hμ : cycleMultiplier d (F ((t:ℂ)*ζ)) u p=cycleMultiplier d (G ((t:ℂ)*η)) v p := by
      rw [hμu,hμv,mul_pow,mul_pow,hePow]
    have he := hUnique _ hu _ hv hup hvp hμ
    have htfB : (t:ℂ)*ζ∈ball 0 1 := by
      rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1.le,hζN,mul_one]
      exact ht.2
    have htgB : (t:ℂ)*η∈ball 0 1 := by
      rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1.le,hηN,mul_one]
      exact ht.2
    have hHF : F ((t:ℂ)*ζ)∈H := by rw [hFEq htfB];exact A.ψ_maps htfB
    have hJG : G ((t:ℂ)*η)∈J := by rw [hGEq htgB];exact B.ψ_maps htgB
    change F ((t:ℂ)*ζ)=G ((t:ℂ)*η) at he
    rw [← he] at hJG
    exact eqOfOverlap _ hHF hJG
  have hcl : (1:ℝ)∈closure (Ioo (0:ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0:ℝ)≠1)]
    exact right_mem_Icc.2 (by norm_num)
  have : (𝓝[Ioo (0:ℝ) 1] 1).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  exact eventually_const.mp hall


/-- At a boundary parameter of any actual component, its period is either the exact period
of the unique nonrepelling cycle or the corresponding primitive satellite multiple. -/
theorem hyperbolic_boundary_period_options {d p n : ℕ} (hd : 2≤d) {a x z : ℂ}
    (ha : a∈attractingPeriodLocus d n)
    (hx : x∈frontier (connectedComponentIn (hyperbolicLocus d) a))
    (hz : ExactPeriodicPoint d x z p) (hm : ‖cycleMultiplier d x z p‖≤1) :
    n=p ∨ ∃ q : ℕ,2≤q ∧ IsPrimitiveRoot (cycleMultiplier d x z p) q ∧ n=p*q := by
  obtain ⟨A⟩ := hyperbolicComponent_biholomorphic_multiplier_chart hd ha
  obtain ⟨F,hF,hEq,hImg,hfront,hrel⟩ := A.continuous_closedDisk_extension hd ha
  rw [← hfront] at hx
  obtain ⟨ζ,hζ,hζx⟩ := hx
  have hζN : ‖ζ‖=1 := by simpa only [mem_sphere,dist_zero_right] using hζ
  obtain ⟨w,hw,hmw⟩ := hrel ζ (sphere_subset_closedBall hζ)
  rw [hζx] at hw hmw
  have hmwN : ‖cycleMultiplier d x w n‖=1 := by rw [hmw,norm_pow,hζN,one_pow]
  obtain ⟨i,hi⟩ := nonrepelling_periodic_iterates_same_orbit hd hw hz.periodic hmwN.le hm
  have hzn : PeriodicPointOfPeriod d x z n := by rw [← hi];exact hw.iterate i
  have hmzn : ‖cycleMultiplier d x z n‖≤1 := by
    rw [← hi,cycleMultiplier_periodic_shift hw]
    exact hmwN.le
  have hzF : PeriodicPointOfPeriod d (F ζ) z n := by rwa [hζx]
  have hmF : ‖cycleMultiplier d (F ζ) z n‖≤1 := by rwa [hζx]
  have hcl := A.neutral_boundary_phase_closure hd ha hF hEq hζN hzF hmF
  rw [hζx] at hcl
  exact exact_period_of_neutral_phase_closure hz hzn hcl

/-- Distinct actual hyperbolic components meeting in their closures meet at a common
boundary point, rather than in the interior of either component. -/
theorem distinct_hyperbolic_closure_meeting_boundary {d : ℕ} {a b x : ℂ}
    (hAB : connectedComponentIn (hyperbolicLocus d) a≠connectedComponentIn (hyperbolicLocus d) b)
    (hxA : x∈closure (connectedComponentIn (hyperbolicLocus d) a))
    (hxB : x∈closure (connectedComponentIn (hyperbolicLocus d) b)) :
    x∈frontier (connectedComponentIn (hyperbolicLocus d) a) ∧
      x∈frontier (connectedComponentIn (hyperbolicLocus d) b) := by
  let H := connectedComponentIn (hyperbolicLocus d) a
  let J := connectedComponentIn (hyperbolicLocus d) b
  have hH : IsOpen H := isOpen_hyperbolicComponent d a
  have hJ : IsOpen J := isOpen_hyperbolicComponent d b
  have eqOfOverlap (u : ℂ) (huH : u∈H) (huJ : u∈J) : H=J :=
    (connectedComponentIn_eq huH).trans (connectedComponentIn_eq huJ).symm
  have hxH : x∉H := by
    intro he
    obtain ⟨u,huH,huJ⟩ := mem_closure_iff_nhds.mp hxB H (hH.mem_nhds he)
    exact hAB (eqOfOverlap u huH huJ)
  have hxJ : x∉J := by
    intro he
    obtain ⟨u,huJ,huH⟩ := mem_closure_iff_nhds.mp hxA J (hJ.mem_nhds he)
    exact hAB (eqOfOverlap u huH huJ)
  rw [hH.frontier_eq,hJ.frontier_eq]
  exact ⟨⟨hxA,hxH⟩,⟨hxB,hxJ⟩⟩

/-- Actual attachment theorem: every distinct pair meeting in closure consists of
a parent of exact period p and satellite of exact period pq, q≥2, at the parameter's
unique neutral period-p phase of primitive q-th root multiplier. -/
theorem distinct_hyperbolic_closure_meeting_satellite {d n m : ℕ} (hd : 2≤d)
    {a b x : ℂ} (ha : a∈attractingPeriodLocus d n) (hb : b∈attractingPeriodLocus d m)
    (hAB : connectedComponentIn (hyperbolicLocus d) a≠connectedComponentIn (hyperbolicLocus d) b)
    (hxA : x∈closure (connectedComponentIn (hyperbolicLocus d) a))
    (hxB : x∈closure (connectedComponentIn (hyperbolicLocus d) b)) :
    ∃ (p q : ℕ) (z : ℂ),2≤q ∧ ExactPeriodicPoint d x z p ∧
      IsPrimitiveRoot (cycleMultiplier d x z p) q ∧
      ((n=p∧m=p*q)∨(m=p∧n=p*q)) := by
  have hfront := distinct_hyperbolic_closure_meeting_boundary hAB hxA hxB
  obtain ⟨A⟩ := hyperbolicComponent_biholomorphic_multiplier_chart hd ha
  obtain ⟨F,hF,hEq,hImg,hfrontA,hrel⟩ := A.continuous_closedDisk_extension hd ha
  have hxF : x∈F '' sphere 0 1 := by rw [hfrontA];exact hfront.1
  obtain ⟨ζ,hζ,hζx⟩ := hxF
  have hζN : ‖ζ‖=1 := by simpa only [mem_sphere,dist_zero_right] using hζ
  obtain ⟨z,hz,hmz⟩ := hrel ζ (sphere_subset_closedBall hζ)
  rw [hζx] at hz hmz
  have hmn : ‖cycleMultiplier d x z n‖=1 := by rw [hmz,norm_pow,hζN,one_pow]
  let p := minimalPeriod (criticalIter d x) z
  have hp : ExactPeriodicPoint d x z p := periodicPoint_minimalPeriod hz
  have hmp : ‖cycleMultiplier d x z p‖≤1 := exact_multiplier_le_of_iterate_multiplier_le hz hmn.le
  have hoptA := hyperbolic_boundary_period_options hd ha hfront.1 hp hmp
  have hoptB := hyperbolic_boundary_period_options hd hb hfront.2 hp hmp
  have hnm : n≠m := by
    intro he
    rw [← he] at hb
    exact hAB (same_period_hyperbolic_closure_intersect_eq hd ha hb hxA hxB)
  rcases hoptA with hA|⟨qA,hqA,hμA,hA⟩
  · rcases hoptB with hB|⟨qB,hqB,hμB,hB⟩
    · exact False.elim (hnm (hA.trans hB.symm))
    · exact ⟨p,qB,z,hqB,hp,hμB,Or.inl ⟨hA,hB⟩⟩
  · rcases hoptB with hB|⟨qB,hqB,hμB,hB⟩
    · exact ⟨p,qA,z,hqA,hp,hμA,Or.inr ⟨hB,hA⟩⟩
    · have hq : qA=qB := hμA.unique hμB
      exact False.elim (hnm (by rw [hA,hB,hq]))

/-- At most two distinct actual hyperbolic components can meet the same parameter. -/
theorem three_hyperbolic_closures_meeting_not_pairwise_distinct {d n m k : ℕ} (hd : 2≤d)
    {a b e x : ℂ} (ha : a∈attractingPeriodLocus d n) (hb : b∈attractingPeriodLocus d m)
    (he : e∈attractingPeriodLocus d k)
    (hxA : x∈closure (connectedComponentIn (hyperbolicLocus d) a))
    (hxB : x∈closure (connectedComponentIn (hyperbolicLocus d) b))
    (hxE : x∈closure (connectedComponentIn (hyperbolicLocus d) e)) :
    connectedComponentIn (hyperbolicLocus d) a=connectedComponentIn (hyperbolicLocus d) b ∨
      connectedComponentIn (hyperbolicLocus d) a=connectedComponentIn (hyperbolicLocus d) e ∨
      connectedComponentIn (hyperbolicLocus d) b=connectedComponentIn (hyperbolicLocus d) e := by
  classical
  by_cases hAB : connectedComponentIn (hyperbolicLocus d) a=connectedComponentIn (hyperbolicLocus d) b
  · exact Or.inl hAB
  by_cases hAE : connectedComponentIn (hyperbolicLocus d) a=connectedComponentIn (hyperbolicLocus d) e
  · exact Or.inr (Or.inl hAE)
  obtain ⟨p,q,z,hq,hz,hμ,hopts⟩ :=
    distinct_hyperbolic_closure_meeting_satellite hd ha hb hAB hxA hxB
  have hfE := (distinct_hyperbolic_closure_meeting_boundary hAE hxA hxE).2
  have hmz : ‖cycleMultiplier d x z p‖≤1 :=
    (Complex.norm_eq_one_of_pow_eq_one hμ.pow_eq_one (by omega)).le
  have hoptE := hyperbolic_boundary_period_options hd he hfE hz hmz
  have hke : k=n∨k=m := by
    rcases hoptE with hE|⟨q',hq',hμ',hE⟩
    · rcases hopts with ⟨hn,hm⟩|⟨hm,hn⟩
      · exact Or.inl (hE.trans hn.symm)
      · exact Or.inr (hE.trans hm.symm)
    · have hEq : q'=q := hμ'.unique hμ
      rw [hEq] at hE
      rcases hopts with ⟨hn,hm⟩|⟨hm,hn⟩
      · exact Or.inr (hE.trans hm.symm)
      · exact Or.inl (hE.trans hn.symm)
  rcases hke with hke|hke
  · rw [hke] at he
    exact Or.inr (Or.inl (same_period_hyperbolic_closure_intersect_eq hd ha he hxA hxE))
  · rw [hke] at he
    exact Or.inr (Or.inr (same_period_hyperbolic_closure_intersect_eq hd hb he hxB hxE))

end GeneralMultibrot

/-
Period-independent annular nonstationarity, all unicritical degrees.
Both large and bounded minimum/second-minimum phase ratios are
eliminated by actual verified geometry and invariant differentials.
-/
module
public import GeneralMultibrot.OffOneStationaryBounded
public import GeneralMultibrot.UnboundedOffOneRatioBound
public import GeneralMultibrot.UnboundedGlobalCollar

@[expose] public section
noncomputable section
open Set Filter Function Topology Metric Complex
open scoped Real
namespace GeneralMultibrot.UnboundedA2
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.UnboundedCuspOrbitGeometry (MinPair)
open GeneralMultibrot.Levin
variable [Deg : CuspDegree]
set_option maxHeartbeats 2000000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
theorem actual_off_one_stationary_ratio_named {ε : ℝ} (hε : 0<ε) :
    ∃ K≥1,∃ η>0,∀ (c : ℂ) (p : ℕ) [NeZero p] (B : Cycle c p),
      B.mult≠0→ε≤‖1-B.mult‖→|‖B.mult‖-1|<η→B.Stationary→RatioLe B K := by
  obtain ⟨K,hK,η,hη,hbound⟩ := UnboundedActualCuspTransport.actual_off_one_stationary_ratio_bound Deg.hd hε
  refine ⟨K,hK,η,hη,?_⟩
  intro c p _ B h0 h1 hc hstat
  have hp := stationary_two_le B hstat
  obtain ⟨t,ht,hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (ZMod p))
    (fun t=>‖B.b t‖) ⟨0,Finset.mem_univ _⟩
  let B' := B.shift t
  have hEq : B'.mult=B.mult := B.shift_mult t
  have h0' : B'.mult≠0 := by rwa [hEq]
  have h1' : ε≤‖1-B'.mult‖ := by rwa [hEq]
  have hstat' := B.shiftStationary hstat t
  have hmin' : ∀ i : ZMod p,‖B'.b 0‖≤‖B'.b i‖ := fun i=>by
    change ‖B.b (0+t)‖≤‖B.b (i+t)‖
    rw [zero_add];exact hmin _ (Finset.mem_univ _)
  obtain ⟨j,hj,hjmin⟩ := Finset.exists_min_image (Finset.Ico 1 p) (fun j : ℕ=>‖B'.b (j:ZMod p)‖)
    ⟨1,by rw [Finset.mem_Ico];omega⟩
  rw [Finset.mem_Ico] at hj
  let R := ‖B'.b (j:ZMod p)‖
  have hR : MinPair Deg.d p c (B'.b 0) R :=
    ⟨B'.b_ne h0' _,fun i hi=>by rw [B'.actual_orbit];exact hmin' _,
      fun i hi hi0=>by rw [B'.actual_orbit];exact hjmin i (Finset.mem_Ico.2 ⟨hi0,hi⟩),
      ⟨j,hj.2,hj.1,by rw [B'.actual_orbit]⟩⟩
  have hRatio := hbound p c (B'.b 0) R B'.exact_at_zero hp hR
    (by rwa [B'.actual_mult,hEq]) (by rwa [B'.actual_mult,hEq]) hstat'
  have hB' : RatioLe B' K := by
    refine ⟨0,(j:ZMod p),fun h=>?_,hmin',hRatio.le⟩
    have hh : ((0:ℕ):ZMod p)=(j:ZMod p) := by simpa using h
    rw [ZMod.natCast_eq_natCast_iff',Nat.zero_mod,Nat.mod_eq_of_lt hj.2] at hh
    omega
  obtain ⟨i,k,hik,hmin,hk⟩ := hB'
  refine ⟨i+t,k+t,fun he=>hik (add_right_cancel he),?_,hk⟩
  intro m
  have hh := hmin (m-t)
  change ‖B.b (i+t)‖≤‖B.b (m-t+t)‖ at hh
  rwa [sub_add_cancel] at hh

/-- Uniform stationary exclusion away from one, with no period
restriction. The minimum-ratio bound is applied before selecting
the closest pair and passing to the unit-multiplier limit. -/
theorem actual_uniform_off_one_nonstationary_named {ε : ℝ} (hε : 0<ε) :
    ∃ η>0,∀ (c : ℂ) (p : ℕ) [NeZero p] (B : Cycle c p),
      ε≤‖1-B.mult‖→|‖B.mult‖-1|<η→¬B.Stationary := by
  classical
  obtain ⟨K,hK,η,hη,hRatio⟩ := actual_off_one_stationary_ratio_named hε
  by_contra! H
  have hseq : ∀ n : ℕ,∃ (c : ℂ) (p : ℕ) (_ : NeZero p) (B : Cycle c p) (j : ℕ),
      |‖B.mult‖-1|<1/((n:ℝ)+2) ∧ ε≤‖1-B.mult‖ ∧ B.Stationary ∧ 2≤p ∧
      RatioLe B K ∧ Closest B j ∧ ell B j≠0 := by
    intro n
    obtain ⟨c,p,inst,B,haway,hclose,hstat⟩ :=
      H (min η (1/((n:ℝ)+2))) (lt_min hη (by positivity))
    have hc : |‖B.mult‖-1|<1/((n:ℝ)+2) := hclose.trans_le (min_le_right _ _)
    have h0 : B.mult≠0 := by
      intro hm
      rw [hm,norm_zero,zero_sub,abs_neg,abs_one] at hc
      linarith [one_div_le_half n]
    have hp2 := stationary_two_le B hstat
    have hR := hRatio c p B h0 haway (hclose.trans_le (min_le_left _ _)) hstat
    obtain ⟨t,j,hcl,hj⟩ := exists_closest B hp2
    exact ⟨c,p,inst,B.shift t,j,by rwa [B.shift_mult],by rwa [B.shift_mult],B.shiftStationary hstat t,
      hp2,B.shiftRatio hR t,hcl,hj⟩
  choose c p inst B j hclose haway hstat hp hL hcl hj using hseq
  have hlo : ∀ n,(1/2:ℝ)≤‖(B n).mult‖ := fun n=>by linarith [(abs_lt.mp (hclose n)).1,one_div_le_half n]
  have hup : ∀ n,‖(B n).mult‖≤2 := fun n=>by linarith [(abs_lt.mp (hclose n)).2,one_div_le_half n]
  have hμnorm : Tendsto (fun n=>‖(B n).mult‖) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht : Tendsto (fun n : ℕ=>1/((n:ℝ)+2)) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ=>(n:ℝ)+2) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop ht
    exact squeeze_zero (fun n=>norm_nonneg _) (fun n=>by rw [Real.norm_eq_abs];exact (hclose n).le) ht
  let 𝒰 := hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ)≤atTop := Nat.hyperfilter_le_atTop
  obtain ⟨ξ,hμ,hξ2⟩ := exists_lim (𝒰:=𝒰) (u:=fun n=>(B n).mult) (B:=2)
    (Eventually.of_forall hup)
  have hξ : ‖ξ‖=1 := tendsto_nhds_unique hμ.norm (hμnorm.mono_left h𝒰)
  have hξ1 : ξ≠1 := by
    intro he
    have ht : Tendsto (fun n=>‖1-(B n).mult‖) 𝒰 (𝓝 ‖(1:ℂ)-ξ‖) := (tendsto_const_nhds.sub hμ).norm
    have hw := ge_of_tendsto ht (Eventually.of_forall haway)
    rw [he,sub_self,norm_zero] at hw
    linarith
  exact no_off_one_stationary_bounded_closest B j hp hcl hj hK hL hε hlo hup haway h𝒰 hξ hξ1 hμ hstat

omit Deg in
theorem actual_uniform_annular_nonstationary {d : ℕ} (hd : 2≤d) :
    ∃ η>0,η≤1/2∧∀ (p : ℕ) (c z : ℂ),ExactPeriodicPoint d c z p→
      cycleMultiplier d c z p≠1→|‖cycleMultiplier d c z p‖-1|<η→
      ¬Nonempty (InvariantCycleData d p c z) := by
  letI : CuspDegree := ⟨d,hd⟩
  obtain ⟨δ,hδ,hδ1,hNear⟩ := actual_uniform_near_one_nonstationary hd
  obtain ⟨η,hη,hAway⟩ := actual_uniform_off_one_nonstationary_named hδ
  refine ⟨min η (1/2),lt_min hη (by norm_num),min_le_right _ _,?_⟩
  intro p c z hp hm hclose hstat
  by_cases h : ‖cycleMultiplier d c z p-1‖<δ
  · exact hNear p c z hp hm h hstat
  · letI : NeZero p := ⟨hp.1.ne'⟩
    let B := Cycle.ofExact hp
    have h0 : B.b 0=z := Cycle.ofExact_zero hp
    have hM : B.mult=cycleMultiplier d c z p := by rw [←B.actual_mult,h0];rfl
    have hD : δ≤‖1-B.mult‖ := by rw [hM,norm_sub_rev];exact le_of_not_gt h
    have hη' : |‖B.mult‖-1|<η := by rw [hM];exact hclose.trans_le (min_le_left _ _)
    exact hAway c p B hD hη' (by rwa [Cycle.Stationary,h0])

omit Deg in
/-- General-degree actual uniform noncriticality of the analytic
periodic multiplier branches near the entire unit circle. -/
theorem actual_uniform_annular_noncriticality {d : ℕ} (hd : 2≤d) :
    UnboundedGlobalCollar.UniformAnnularNoncriticality d := by
  obtain ⟨η,hη,hη1,hNo⟩ := actual_uniform_annular_nonstationary hd
  refine ⟨η,hη,?_⟩
  intro p hp v hv γ hγ0 hγ hfix hder
  change ExactPeriodicPoint d v.1 v.2 p ∧
    |‖cycleMultiplier d v.1 v.2 p‖-1|<η ∧ cycleMultiplier d v.1 v.2 p≠1 at hv
  obtain ⟨hv,hclose,hm1⟩ := hv
  have hm0 : cycleMultiplier d v.1 v.2 p≠0 := by
    intro h
    rw [h,norm_zero,zero_sub,abs_neg,abs_one] at hclose
    linarith
  obtain ⟨A⟩ := exists_invariantCycleData_of_periodic_branch_deriv_zero hd hv hγ0 hγ hfix hm0 hm1 hder
  exact hNo p v.1 v.2 hv hm1 hclose ⟨A⟩

end GeneralMultibrot.UnboundedA2

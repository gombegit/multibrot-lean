/-
Strict defect for invariant finite-cycle rational differentials, in every degree.
A rotated preimage of a marked cycle pole is not another pole. The regularized
quotient of the two terms is analytic and vanishes at the pole; equality in
the triangle inequality would force it to be real-valued near that pole.
-/
module

public import GeneralMultibrot.LevinAttracting
public import GeneralMultibrot.LevinStrictFlux
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

open Set Filter Topology Metric Function Complex MeasureTheory Polynomial
open scoped BigOperators

namespace GeneralMultibrot.Levin

noncomputable def cyclePoleSet (d p : ℕ) (c z : ℂ) : Set ℂ :=
  range (fun i : Fin p=>orbitPoint d c z i)

theorem cyclePoleSet_finite (d p : ℕ) (c z : ℂ) : (cyclePoleSet d p c z).Finite :=
  finite_range _

/-- The actual periodic-point set of a cycle contains at most one point over each
value of the polynomial: apply the remaining p−1 iterates to the equal images. -/
theorem criticalIter_inj_on_periodicPoints {d p : ℕ} {c u v : ℂ}
    (hu : PeriodicPointOfPeriod d c u p) (hv : PeriodicPointOfPeriod d c v p)
    (he : criticalIter d c u=criticalIter d c v) : u=v := by
  have h := congrArg ((criticalIter d c)^[p-1]) he
  have hp : (p-1).succ=p := Nat.sub_add_cancel hu.1
  rw [← Function.iterate_succ_apply,← Function.iterate_succ_apply,hp] at h
  exact hu.2.symm.trans (h.trans hv.2)

/-- Nontrivial root-of-unity rotation of any nonzero actual cycle point cannot
land on another marked pole of the same cycle. -/
theorem rotated_cyclePoint_not_pole {d p : ℕ} (hd : 2≤d) {c z ζ : ℂ}
    (hz : PeriodicPointOfPeriod d c z p) (hm : cycleMultiplier d c z p≠0)
    (hζ : ζ^d=1) (hζ1 : ζ≠1) {i : ℕ} (hi : i<p) :
    ζ*orbitPoint d c z i∉cyclePoleSet d p c z := by
  intro h
  obtain ⟨j,hj⟩ := h
  let b := orbitPoint d c z i
  let a := orbitPoint d c z j
  have he : a=ζ*b := hj
  have hfe : criticalIter d c a=criticalIter d c b := by rw [he,criticalIter,criticalIter,mul_pow,hζ,one_mul]
  have hab := criticalIter_inj_on_periodicPoints (hz.iterate j) (hz.iterate i) hfe
  have hb : b≠0 := fun e=>hm ((cycleMultiplier_eq_zero_iff hd c z p).2 ⟨i,hi,e⟩)
  have he' : ζ*b=1*b := by rw [← he,one_mul]; exact hab
  exact hζ1 (mul_right_cancel₀ hb he')

noncomputable def poleTerm (d : ℕ) (c z A : ℂ) (i : ℕ) (w : ℂ) : ℂ :=
  1/(w-orbitPoint d c z i)^2 + poleCoeff d c z A i*(1/(w-orbitPoint d c z i))

theorem analyticAt_poleTerm_off_pole {d : ℕ} {c z A w : ℂ} {i : ℕ}
    (hw : w≠orbitPoint d c z i) : AnalyticAt ℂ (poleTerm d c z A i) w := by
  have hsub : AnalyticAt ℂ (fun u : ℂ=>u-orbitPoint d c z i) w :=
    analyticAt_id.sub analyticAt_const
  exact (analyticAt_const.div (hsub.pow 2) (pow_ne_zero _ (sub_ne_zero.mpr hw))).add
    (analyticAt_const.mul (analyticAt_const.div hsub (sub_ne_zero.mpr hw)))

theorem analyticOnNhd_cycleQ_off_poles {d p : ℕ} {c z A : ℂ} :
    AnalyticOnNhd ℂ (cycleQ d p c z A) (cyclePoleSet d p c z)ᶜ := by
  intro w hw
  change AnalyticAt ℂ (fun u=>∑ i∈Finset.range p,poleTerm d c z A i u) w
  exact Finset.analyticAt_fun_sum _ (fun i hi=>analyticAt_poleTerm_off_pole (fun he =>
    hw ⟨⟨i,Finset.mem_range.1 hi⟩,he.symm⟩))

/-- Explicit analytic regularization at the initial marked double pole. -/
noncomputable def regularizedFirstPole (d p : ℕ) (c z A w : ℂ) : ℂ :=
  1+A*(w-z)+∑ i∈Finset.range (p-1),(w-z)^2*poleTerm d c z A (i+1) w

theorem regularizedFirstPole_value (d p : ℕ) (c z A : ℂ) :
    regularizedFirstPole d p c z A z=1 := by simp [regularizedFirstPole]

theorem regularizedFirstPole_eq {d p : ℕ} (hp : 0<p) {c z A w : ℂ} (hw : w≠z) :
    regularizedFirstPole d p c z A w=(w-z)^2*cycleQ d p c z A w := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  change 1+A*(w-z)+∑ i∈Finset.range n,(w-z)^2*poleTerm d c z A (i+1) w =
    (w-z)^2*(∑ i∈Finset.range (n+1),poleTerm d c z A i w)
  rw [Finset.sum_range_succ',mul_add,Finset.mul_sum]
  simp only [poleTerm,orbitPoint_zero,poleCoeff_zero]
  field_simp [sub_ne_zero.mpr hw]
  ring

theorem regularizedFirstPole_analyticAt {d p : ℕ} {c z A : ℂ}
    (hz : ExactPeriodicPoint d c z p) : AnalyticAt ℂ (regularizedFirstPole d p c z A) z := by
  have hsub : AnalyticAt ℂ (fun w : ℂ=>w-z) z := analyticAt_id.sub analyticAt_const
  refine (analyticAt_const.add (analyticAt_const.mul hsub)).add ?_
  exact Finset.analyticAt_fun_sum _ (fun i hi=>(hsub.pow 2).mul
    (analyticAt_poleTerm_off_pole (fun he=>by
      have h := (show IsPeriodicPt (criticalIter d c) (i+1) z from he.symm).minimalPeriod_le (Nat.succ_pos i)
      rw [hz.2] at h
      have hi' := Finset.mem_range.1 hi
      omega)))

/-- The normalized double pole prevents the rational cycle differential from
vanishing identically on the complement of its poles. -/
theorem cycleQ_not_eqOn_zero {d p : ℕ} {c z A : ℂ}
    (hz : ExactPeriodicPoint d c z p) : ¬ EqOn (cycleQ d p c z A) 0 (cyclePoleSet d p c z)ᶜ := by
  intro he
  let H := regularizedFirstPole d p c z A
  have hH : ContinuousAt H z := (regularizedFirstPole_analyticAt hz).continuousAt
  have hH0 : H z=1 := regularizedFirstPole_value _ _ _ _ _
  have hN : {w : ℂ | H w≠0}∈𝓝 z :=
    hH.preimage_mem_nhds (isOpen_ne.mem_nhds (by rw [hH0]; exact one_ne_zero))
  have hInf := infinite_of_mem_nhds z hN
  apply hInf ((cyclePoleSet_finite d p c z).subset ?_)
  intro w hw
  by_contra hwb
  have hwz : w≠z := fun h=>hwb (by rw [h]; exact ⟨⟨0,hz.1⟩,orbitPoint_zero _ _ _⟩)
  have hQ := he hwb
  change cycleQ d p c z A w=0 at hQ
  apply hw
  rw [show H w=(w-z)^2*cycleQ d p c z A w from regularizedFirstPole_eq hz.1 hwz,hQ,mul_zero]

/-- Finite preimage of any finite set under the actual nonconstant polynomial. -/
theorem finite_preimage_finset {d : ℕ} (hd : 0<d) (c : ℂ) {S : Set ℂ} (hS : S.Finite) :
    (criticalIter d c ⁻¹'S).Finite := by
  have hfib (w : ℂ) : {u : ℂ | criticalIter d c u=w}.Finite := by
    refine (Polynomial.finite_setOfPred_isRoot
      (monic_X_pow_sub_C (w-c) hd.ne').ne_zero).subset ?_
    intro u hu
    change criticalIter d c u=w at hu
    change ((X:Polynomial ℂ)^d-C (w-c)).eval u=0
    rw [eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
    unfold criticalIter at hu
    exact eq_sub_iff_add_eq.2 hu
  refine (hS.biUnion (fun w _=>hfib w)).subset ?_
  intro u hu
  exact mem_iUnion₂.2 ⟨criticalIter d c u,hu,rfl⟩

/-- Near a marked pole, removing the pole itself avoids all preimages of the pole
set and the critical value, since that exceptional preimage set is finite. -/
theorem eventually_target_good_near_pole {d p : ℕ} (hd : 0<d) {c z : ℂ} :
    ∀ᶠ w in 𝓝 z, w≠z → criticalIter d c w≠c ∧
      criticalIter d c w∉cyclePoleSet d p c z := by
  let B := criticalIter d c ⁻¹' insert c (cyclePoleSet d p c z)
  have hB := finite_preimage_finset hd c ((cyclePoleSet_finite d p c z).insert c)
  have hclosed : IsClosed (B\{z}) := hB.sdiff.isClosed
  have hN : (B\{z})ᶜ∈𝓝 z := hclosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [hN] with w hw hwz
  have hb : w∉B := fun h=>hw ⟨h,hwz⟩
  exact ⟨fun he=>hb (Or.inl he),fun he=>hb (Or.inr he)⟩

/-- Analytic functions that are real-valued on a neighborhood are locally constant. -/
theorem analyticAt_eventually_eq_of_im_zero {R : ℂ→ℂ} {z : ℂ}
    (hR : AnalyticAt ℂ R z) (him : ∀ᶠ w in 𝓝 z,(R w).im=0) :
    ∀ᶠ w in 𝓝 z,R w=R z := by
  rcases hR.eventually_constant_or_nhds_le_map_nhds with h|h
  · exact h
  · exfalso
    have hN : {w : ℂ | w.im=0}∈𝓝 (R z) := h him
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hN
    let y := R z+(r/2:ℝ)*Complex.I
    have hy : y∈ball (R z) r := by
      apply mem_ball_iff_norm.2
      have he : y-R z=(r/2:ℝ)*Complex.I := by dsimp [y]; ring
      rw [he,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_of_nonneg (by linarith)]
      linarith
    have hj := hball hy
    change y.im=0 at hj
    have hyim : y.im=r/2 := by simp [y,him.self_of_nhds,Complex.mul_im]
    rw [hyim] at hj
    linarith

/-- Equality for the norm of a multiset sum forces equality in the triangle
inequality for any pair of distinct summation labels. -/
theorem norm_add_eq_of_norm_multiset_sum_eq {M : Multiset ℂ} {F : ℂ→ℂ} {u v : ℂ}
    (hu : u∈M) (hv : v∈M) (hne : u≠v)
    (heq : ‖(M.map F).sum‖=(M.map (fun w=>‖F w‖)).sum) :
    ‖F u+F v‖=‖F u‖+‖F v‖ := by
  classical
  have hv' : v∈M.erase u := Multiset.mem_erase_of_ne hne.symm |>.2 hv
  let T := (M.erase u).erase v
  have hm : M=u::ₘv::ₘT := by
    rw [show T=(M.erase u).erase v from rfl,Multiset.cons_erase hv',Multiset.cons_erase hu]
  rw [hm] at heq
  simp only [Multiset.map_cons,Multiset.sum_cons] at heq
  have h1 := norm_add_le (F u+F v) ((T.map F).sum)
  rw [add_assoc] at h1
  have h2 := norm_multiset_sum_le (T.map F)
  simp only [Multiset.map_map,Function.comp_apply] at h2
  exact le_antisymm (norm_add_le _ _) (by linarith)


/-- Two complex summands realizing equality in the triangle inequality
have real nonnegative quotient (when the denominator is nonzero). -/
theorem div_im_zero_of_norm_add_eq {u v : ℂ} (hu : u≠0)
    (he : ‖u+v‖=‖u‖+‖v‖) : (v/u).im=0 := by
  have h := (norm_add_eq_iff_real.1 he)
  change (‖v‖:ℂ)*u=(‖u‖:ℂ)*v at h
  have hn : (‖u‖:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.2 hu)
  have hq : v/u=(‖v‖:ℂ)/(‖u‖:ℂ) := by
    apply (div_eq_div_iff hu hn).2
    simpa only [mul_comm] using h.symm
  rw [hq,← Complex.ofReal_div,Complex.ofReal_im]

/-- An invariant normalized finite-cycle rational differential has a strictly positive
pushforward triangle defect at some regular target. This is an all-degree statement. -/
theorem invariant_cycle_strict_defect {d p : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) (hm : cycleMultiplier d c z p≠0)
    (D : InvariantCycleData d p c z) :
    ∃ v : ℂ,v≠c ∧ v∉cyclePoleSet d p c z ∧
      ‖cycleQ d p c z D.initialCoeff v‖ <
        pushDensity d c (fun u=>‖cycleQ d p c z D.initialCoeff u‖) v := by
  classical
  let Q := cycleQ d p c z D.initialCoeff
  let H := regularizedFirstPole d p c z D.initialCoeff
  let ζ := Complex.exp (2*Real.pi*Complex.I/(d:ℂ))
  have hprim : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d (by omega)
  have hζpow : ζ^d=1 := hprim.pow_eq_one
  have hζ0 : ζ≠0 := fun he=>by rw [he,zero_pow (by omega : d≠0)] at hζpow; exact zero_ne_one hζpow
  have hζ1 : ζ≠1 := by
    intro he
    have hh := (hprim.pow_eq_one_iff_dvd 1).1 (by simp [he])
    have := Nat.dvd_one.mp hh
    omega
  have hz0 : z≠0 := fun he=>hm ((cycleMultiplier_eq_zero_iff hd c z p).2
    ⟨0,hz.1,by simpa using he⟩)
  have hrot : ζ*z∉cyclePoleSet d p c z := by
    simpa only [orbitPoint_zero] using
      (rotated_cyclePoint_not_pole hd hz.periodic hm hζpow hζ1 (i:=0) hz.1)
  have hQa := analyticOnNhd_cycleQ_off_poles (d:=d) (p:=p) (c:=c) (z:=z) (A:=D.initialCoeff)
  have hHa : AnalyticAt ℂ H z := regularizedFirstPole_analyticAt hz
  have hH0 : H z=1 := regularizedFirstPole_value _ _ _ _ _
  have hHne : ∀ᶠ w in 𝓝 z,H w≠0 :=
    hHa.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (by rw [hH0]; exact one_ne_zero))
  let R : ℂ→ℂ := fun w => (w-z)^2*Q (ζ*w)*(factor d w)^2/(H w*(factor d (ζ*w))^2)
  have hRa : AnalyticAt ℂ R z := by
    have hsub : AnalyticAt ℂ (fun w : ℂ=>w-z) z := analyticAt_id.sub analyticAt_const
    have hrotA : AnalyticAt ℂ (fun w : ℂ=>ζ*w) z := analyticAt_const.mul analyticAt_id
    have hQrot : AnalyticAt ℂ (fun w : ℂ=>Q (ζ*w)) z :=
      AnalyticAt.comp (f:=fun w : ℂ=>ζ*w) (hQa (ζ*z) hrot) hrotA
    have hfact : AnalyticAt ℂ (factor d) z := analyticAt_const.mul (analyticAt_id.pow _)
    have hfactRot : AnalyticAt ℂ (fun w : ℂ=>factor d (ζ*w)) z :=
      analyticAt_const.mul (hrotA.pow _)
    apply (((hsub.pow 2).mul hQrot).mul (hfact.pow 2)).div (hHa.mul (hfactRot.pow 2))
    exact mul_ne_zero (by rw [hH0]; exact one_ne_zero)
      (pow_ne_zero _ (factor_ne_zero hd (mul_ne_zero hζ0 hz0)))
  have hR0 : R z=0 := by simp [R]
  by_contra hno
  have hEq (v : ℂ) (hvc : v≠c) (hvp : v∉cyclePoleSet d p c z) :
      ‖Q v‖=pushDensity d c (fun u=>‖Q u‖) v := by
    refine le_antisymm ?_ (le_of_not_gt (fun h=>hno ⟨v,hvc,hvp,h⟩))
    have he : push d c Q v=Q v := D.pushInvariant v hvc (fun i hi he=>hvp ⟨⟨i,hi⟩,he.symm⟩)
    rw [← he]
    exact norm_push_le_pushDensity d c v Q
  have hRreal : ∀ᶠ w in 𝓝 z,(R w).im=0 := by
    filter_upwards [hHne,eventually_target_good_near_pole (by omega : 0<d) (p:=p) (c:=c) (z:=z)] with w hwH hwgood
    by_cases hwz : w=z
    · simp [hwz,hR0]
    have hgood := hwgood hwz
    let t := criticalIter d c w
    let M := powerRoots d (t-c)
    let T : ℂ→ℂ := fun u=>Q u/(factor d u)^2
    have hw0 : w≠0 := by
      intro he
      apply hgood.1
      rw [he,criticalIter,zero_pow (by omega : d≠0),zero_add]
    have hwt : w^d=t-c := by simp [t,criticalIter]
    have hζwt : (ζ*w)^d=t-c := by rw [mul_pow,hζpow,one_mul,hwt]
    have hwM : w∈M := (mem_powerRoots_iff (by omega : 0<d)).2 hwt
    have hζM : ζ*w∈M := (mem_powerRoots_iff (by omega : 0<d)).2 hζwt
    have hwζ : w≠ζ*w := by
      intro he
      apply hζ1
      exact (mul_right_cancel₀ hw0 (by rw [one_mul]; exact he)).symm
    have hsum : ‖(M.map T).sum‖=(M.map (fun u=>‖T u‖)).sum := by
      have hnorm : (M.map (fun u=>‖T u‖)).sum=pushDensity d c (fun u=>‖Q u‖) t := by
        simp [M,T,pushDensity,norm_pow]
      rw [hnorm]
      change ‖push d c Q t‖=_
      rw [D.pushInvariant t hgood.1 (fun i hi he=>hgood.2 ⟨⟨i,hi⟩,he.symm⟩)]
      exact hEq t hgood.1 hgood.2
    have hpair := norm_add_eq_of_norm_multiset_sum_eq hwM hζM hwζ hsum
    have hHweq : H w=(w-z)^2*Q w := regularizedFirstPole_eq hz.1 hwz
    have hQw : Q w≠0 := by
      intro he
      rw [he,mul_zero] at hHweq
      exact hwH hHweq
    have hfw : factor d w≠0 := factor_ne_zero hd hw0
    have hfζw : factor d (ζ*w)≠0 := factor_ne_zero hd (mul_ne_zero hζ0 hw0)
    have hTw : T w≠0 := div_ne_zero hQw (pow_ne_zero _ hfw)
    have hratio : R w=T (ζ*w)/T w := by
      dsimp only [R,T]
      rw [hHweq]
      field_simp [hQw,hfw,hfζw,sub_ne_zero.mpr hwz]
    rw [hratio]
    exact div_im_zero_of_norm_add_eq hTw hpair
  have hRzero : ∀ᶠ w in 𝓝 z,R w=0 :=
    (analyticAt_eventually_eq_of_im_zero hRa hRreal).mono (fun w hw=>hw.trans hR0)
  have hw0N : ∀ᶠ w in 𝓝 z,w≠0 := isOpen_ne.mem_nhds hz0
  have hQrotZero : ∀ᶠ w in 𝓝 z,w≠z→Q (ζ*w)=0 := by
    filter_upwards [hRzero,hHne,hw0N] with w hRw hHw hw0 hwz
    have hfw := factor_ne_zero hd hw0
    have hfζw := factor_ne_zero hd (mul_ne_zero hζ0 hw0)
    change (w-z)^2*Q (ζ*w)*(factor d w)^2/(H w*(factor d (ζ*w))^2)=0 at hRw
    have hnum := (div_eq_zero_iff.1 hRw).resolve_right (mul_ne_zero hHw (pow_ne_zero _ hfζw))
    exact ((mul_eq_zero.1 hnum).resolve_right (pow_ne_zero _ hfw) |> mul_eq_zero.1).resolve_left
      (pow_ne_zero _ (sub_ne_zero.mpr hwz))
  have hDiv : ContinuousAt (fun u : ℂ=>u/ζ) (ζ*z) := continuousAt_id.div_const ζ
  have hDivz : ζ*z/ζ=z := by rw [mul_comm ζ z,mul_div_cancel_right₀ _ hζ0]
  have hQrotZero' : ∀ᶠ w in 𝓝 (ζ*z/ζ),w≠z→Q (ζ*w)=0 := by rwa [hDivz]
  have hPull : ∀ᶠ u in 𝓝 (ζ*z),u/ζ≠z→Q (ζ*(u/ζ))=0 :=
    hDiv.eventually hQrotZero'
  have hQev : ∀ᶠ u in 𝓝[≠] (ζ*z),Q u=0 := by
    filter_upwards [hPull.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hu hune
    have hwz : u/ζ≠z := by
      intro he
      apply hune
      have hh := (div_eq_iff hζ0).1 he
      simpa [mul_comm] using hh
    have he := hu hwz
    rwa [← mul_div_assoc,mul_div_cancel_left₀ u hζ0] at he
  have hconn := (cyclePoleSet_finite d p c z).countable.isConnected_compl_of_one_lt_rank
    (by simp [Complex.rank_real_complex])
  have hQeq := hQa.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hconn.isPreconnected
    hrot hQev.frequently
  exact cycleQ_not_eqOn_zero hz hQeq


/-- The actual rational push-density is continuous at every target avoiding the critical value
and marked pole set. A locally rescaled slit-plane radical handles a target on any argument cut. -/
theorem continuousAt_cycleQ_pushDensity {d p : ℕ} (hd : 2≤d) {c z A v : ℂ}
    (hz : ExactPeriodicPoint d c z p) (hv : v≠c) (hvp : v∉cyclePoleSet d p c z) :
    ContinuousAt (pushDensity d c (fun w=>‖cycleQ d p c z A w‖)) v := by
  classical
  let Q := cycleQ d p c z A
  let s₀ := v-c
  let r₀ : ℂ := s₀^((d:ℂ)⁻¹)
  let r : ℂ→ℂ := fun w=>r₀*(((w-c)/s₀)^((d:ℂ)⁻¹))
  have hs₀ : s₀≠0 := sub_ne_zero.mpr hv
  have hr₀ : r₀^d=s₀ := Complex.cpow_nat_inv_pow _ (by omega : d≠0)
  have hrpow (w : ℂ) : (r w)^d=w-c := by
    rw [show r w=r₀*(((w-c)/s₀)^((d:ℂ)⁻¹)) from rfl,mul_pow,hr₀,
      Complex.cpow_nat_inv_pow _ (by omega : d≠0),← mul_div_assoc,mul_comm s₀, mul_div_cancel_right₀ _ hs₀]
  have hquot : ContinuousAt (fun w : ℂ=>(w-c)/s₀) v := (continuousAt_id.sub continuousAt_const).div_const _
  have hslit : (v-c)/s₀∈slitPlane := by
    change s₀/s₀∈slitPlane
    rw [div_self hs₀]
    exact Or.inl (by simp)
  have hrc : ContinuousAt r v := continuousAt_const.mul
    (ContinuousAt.comp' (f:=fun w : ℂ=>(w-c)/s₀) (g:=fun u : ℂ=>u^((d:ℂ)⁻¹))
      (continuousAt_cpow_const hslit) hquot)
  let R := (powerRoots d 1).toFinset
  let F (ζ w : ℂ) := ‖Q (ζ*r w)‖/‖factor d (ζ*r w)‖^2
  have hterm (ζ : ℂ) (hζ : ζ∈R) : ContinuousAt (F ζ) v := by
    have hζpow : ζ^d=1 := (mem_powerRoots_iff (by omega : 0<d)).1 (Multiset.mem_toFinset.1 hζ)
    have hpow : (ζ*r v)^d=v-c := by rw [mul_pow,hζpow,one_mul,hrpow]
    have hpre : criticalIter d c (ζ*r v)=v := by rw [criticalIter,hpow,sub_add_cancel]
    have hregular : ζ*r v∉cyclePoleSet d p c z := by
      rintro ⟨i,hi⟩
      apply hvp
      refine ⟨cycleNext hz i,?_⟩
      change orbitPoint d c z (cycleNext hz i)=v
      change orbitPoint d c z i=ζ*r v at hi
      rw [← cycleNext_step hz i,hi,hpre]
    have hpre0 : ζ*r v≠0 := by
      intro he
      rw [he,zero_pow (by omega : d≠0)] at hpow
      exact hs₀ hpow.symm
    have hQc : ContinuousAt Q (ζ*r v) :=
      (analyticOnNhd_cycleQ_off_poles (d:=d) (p:=p) (c:=c) (z:=z) (A:=A) _ hregular).continuousAt
    have hprod : ContinuousAt (fun w : ℂ=>ζ*r w) v := continuousAt_const.mul hrc
    have hfact : ContinuousAt (factor d) (ζ*r v) := by
      unfold factor
      exact continuousAt_const.mul (continuousAt_id.pow _)
    have hQ := (ContinuousAt.comp' (f:=fun w : ℂ=>ζ*r w) (g:=Q) hQc hprod).norm
    have hF := ((ContinuousAt.comp' (f:=fun w : ℂ=>ζ*r w) (g:=factor d) hfact hprod).norm).pow 2
    exact hQ.div hF (pow_ne_zero _ (norm_ne_zero_iff.2 (factor_ne_zero hd hpre0)))
  have hsum : ContinuousAt (fun w=>∑ ζ∈R,F ζ w) v := by
    have h (T : Finset ℂ) (hTR : T⊆R) : ContinuousAt (fun w=>∑ ζ∈T,F ζ w) v := by
      induction T using Finset.induction_on with
      | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℂ=>0:ℂ→ℝ) v)
      | insert ζ T hζ ih =>
          have hζR : ζ∈R := hTR (Finset.mem_insert_self _ _)
          have hTR' : T⊆R := (Finset.subset_insert _ _).trans hTR
          simp only [Finset.sum_insert hζ]
          exact (hterm ζ hζR).add (ih hTR')
    exact h R subset_rfl
  apply hsum.congr
  filter_upwards [isOpen_ne.mem_nhds hv] with w hw
  have hm := powerRoots_scale (by omega : 0<d) (sub_ne_zero.mpr hw) (hrpow w)
  change (∑ ζ∈R,F ζ w)=pushDensity d c (fun u=>‖Q u‖) w
  rw [pushDensity,hm,Multiset.map_map]
  change (∑ ζ∈R,F ζ w)=((powerRoots d 1).map (fun ζ=>F ζ w)).sum
  rw [Finset.sum,show R=(powerRoots d 1).toFinset from rfl,
    Multiset.toFinset_val,(powerRoots_nodup (by omega : 0<d) one_ne_zero).dedup]

/-- A fixed compact disk of uniformly positive defect can be chosen away from all poles
and the translated real line. The pole-distance bound makes it survive every small
pole removal in the one-sided flux argument. -/
theorem invariant_cycle_positive_defect_disk {d p : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) (hm : cycleMultiplier d c z p≠0)
    (D : InvariantCycleData d p c z) :
    ∃ (v : ℂ) (r ε : ℝ), 0<r ∧ 0<ε ∧
      ∀ w∈closedBall v r,
        ‖cycleQ d p c z D.initialCoeff w‖+ε ≤
          pushDensity d c (fun u=>‖cycleQ d p c z D.initialCoeff u‖) w ∧
        (w-c).im≠0 ∧ ∀ i<p,r≤dist w (orbitPoint d c z i) := by
  obtain ⟨v₀,hvc,hvp,hstrict⟩ := invariant_cycle_strict_defect hd hz hm D
  let Q := cycleQ d p c z D.initialCoeff
  let g : ℂ→ℝ := fun w=>pushDensity d c (fun u=>‖Q u‖) w-‖Q w‖
  have hg : ContinuousAt g v₀ :=
    (continuousAt_cycleQ_pushDensity hd hz hvc hvp).sub
      (analyticOnNhd_cycleQ_off_poles (d:=d) (p:=p) (c:=c) (z:=z) (A:=D.initialCoeff)
        v₀ hvp).continuousAt.norm
  let ε := g v₀/2
  have hg0 : 0<g v₀ := sub_pos.2 hstrict
  have hε : 0<ε := half_pos hg0
  have hgN : ∀ᶠ w in 𝓝 v₀, ε<g w :=
    hg.preimage_mem_nhds (Ioi_mem_nhds (show ε<g v₀ by dsimp [ε]; linarith))
  have hpN : ∀ᶠ w in 𝓝 v₀,w∉cyclePoleSet d p c z :=
    (cyclePoleSet_finite d p c z).isClosed.isOpen_compl.mem_nhds hvp
  have hgood : ∀ᶠ w in 𝓝 v₀,ε<g w ∧ w∉cyclePoleSet d p c z := hgN.and hpN
  obtain ⟨R,hR,hRgood⟩ := Metric.eventually_nhds_iff_ball.1 hgood
  let v := if (v₀-c).im=0 then v₀+(R/2:ℝ)*Complex.I else v₀
  have hvR : v∈ball v₀ R := by
    classical
    by_cases h:(v₀-c).im=0
    · apply mem_ball_iff_norm.2
      have he : v-v₀=(R/2:ℝ)*Complex.I := by rw [show v=v₀+(R/2:ℝ)*Complex.I from ite_eq_left h]; ring
      rw [he,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_of_nonneg (by linarith)]
      linarith
    · rw [show v=v₀ from ite_eq_right h]; exact mem_ball_self hR
  have hvslit : (v-c).im≠0 := by
    by_cases h:(v₀-c).im=0
    · have he : (v₀+(R/2:ℝ)*Complex.I-c).im=(v₀-c).im+R/2 := by simp [Complex.add_im,Complex.sub_im,Complex.mul_im]; ring
      rw [show v=v₀+(R/2:ℝ)*Complex.I from ite_eq_left h,he,h,zero_add]
      linarith
    · rwa [show v=v₀ from ite_eq_right h]
  have hopen : IsOpen {w : ℂ | (w-c).im≠0} :=
    isOpen_ne_fun (continuous_im.comp (continuous_id.sub continuous_const)) continuous_const
  have hN : ball v₀ R ∩ {w : ℂ | (w-c).im≠0}∈𝓝 v :=
    (isOpen_ball.inter hopen).mem_nhds ⟨hvR,hvslit⟩
  obtain ⟨s,hs,hsmall⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨v,s/2,ε,half_pos hs,hε,?_⟩
  intro w hw
  have hw' : w∈ball v s := closedBall_subset_ball (half_lt_self hs) hw
  have hwdisk := hsmall hw'
  have hwg := hRgood w hwdisk.1
  have hgap : ‖Q w‖+ε≤pushDensity d c (fun u=>‖Q u‖) w := by
    have hh := hwg.1
    change ε<pushDensity d c (fun u=>‖Q u‖) w-‖Q w‖ at hh
    linarith
  refine ⟨hgap,hwdisk.2,?_⟩
  intro i hi
  have hnot : orbitPoint d c z i∉ball v s := by
    intro hb
    have hbad := (hRgood _ (hsmall hb).1).2
    exact hbad ⟨⟨i,hi⟩,rfl⟩
  have hbD : s≤dist v (orbitPoint d c z i) := by
    rw [dist_comm]
    exact le_of_not_gt (fun h=>hnot h)
  have htri := dist_triangle v w (orbitPoint d c z i)
  have hwd : dist v w≤s/2 := by rw [dist_comm]; exact hw
  linarith


/-- Actual pushforward mass comparison with a strictly positive defect on a fixed
measurable integration subset inside the shifted slit plane. -/
theorem integral_norm_with_gap_le {d : ℕ} (hd : 2≤d) {c : ℂ}
    {Q : ℂ→ℂ} (hInv : ∀ᵐ w : ℂ ∂volume,push d c Q w=Q w)
    {S A E : Set ℂ} (hS : MeasurableSet S) (hsub : criticalIter d c ⁻¹'S⊆A)
    (hIS : IntegrableOn (fun w=>‖Q w‖) S) (hIA : IntegrableOn (fun w=>‖Q w‖) A)
    (hE : MeasurableSet E) (hEfin : volume E≠⊤) (hES : E⊆S) (hEslit : ∀ w∈E,(w-c).im≠0)
    {ε : ℝ} (hgap : ∀ w∈E,‖Q w‖+ε≤pushDensity d c (fun u=>‖Q u‖) w) :
    volume.real E*ε + ∫ w in S,‖Q w‖ ≤ ∫ w in A,‖Q w‖ := by
  let T := S ∩ {w : ℂ | (w-c).im≠0}
  have hTmeas : MeasurableSet T := hS.inter
    (measurableSet_eq_fun (Complex.measurable_im.comp (measurable_id.sub measurable_const)) measurable_const).compl
  have hT : T=ᵐ[volume] S := by
    refine ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 inter_subset_left]; simp,?_⟩
    apply measure_mono_null (t:={w : ℂ | (w-c).im=0}) _ (volume_null_shifted_real_line c)
    intro w hw
    change (w-c).im=0
    by_contra hne
    exact hw.2 ⟨hw.1,hne⟩
  have hET : E⊆T := fun w hw=>⟨hES hw,hEslit w hw⟩
  have htSub : criticalIter d c ⁻¹'T⊆A := fun w hw=>hsub hw.1
  have hJ := integral_pushDensity_le hd hTmeas (fun w hw=>Or.inr hw.2) htSub hIA
    (fun w=>norm_nonneg (Q w))
  let I := E.indicator (fun _ : ℂ=>ε)
  have hIint : Integrable I := (integrable_indicator_iff hE).2 (integrableOn_const hEfin)
  have hIval : ∫ w in T,I w=volume.real E*ε := by
    rw [show I=E.indicator (fun _ : ℂ=>ε) from rfl,setIntegral_indicator hE,
      inter_eq_right.2 hET,setIntegral_const,smul_eq_mul]
  have hnorm : ∀ᵐ w : ℂ ∂volume.restrict T,
      ‖Q w‖+I w≤pushDensity d c (fun u=>‖Q u‖) w := by
    filter_upwards [ae_restrict_of_ae hInv] with w hw
    by_cases hwE:w∈E
    · simpa only [I,indicator_of_mem hwE] using hgap w hwE
    · rw [show I w=0 from indicator_of_notMem hwE _,add_zero,←hw]
      exact norm_push_le_pushDensity d c w Q
  have hNormT : IntegrableOn (fun w=>‖Q w‖) T := hIS.mono_set inter_subset_left
  have hmono := integral_mono_ae (hNormT.add hIint.integrableOn) hJ.1 hnorm
  calc
    _ = ∫ w in T,‖Q w‖+I w := by
      rw [integral_add hNormT hIint.integrableOn,hIval,setIntegral_congr_set hT]
      ring
    _ ≤ ∫ w in T,pushDensity d c (fun u=>‖Q u‖) w := hmono
    _ ≤ _ := hJ.2

open GeneralMultibrot.LevinFlux

/-- Uniform strictly positive mass gap for an invariant normalized closed cycle differential. -/
theorem invariant_cycle_mass_gap {d p : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) (hm0 : cycleMultiplier d c z p≠0)
    (A : InvariantCycleData d p c z) :
    ∃ δ>0, let D := A.fluxData hz
      ; ∀ᶠ t : ℝ in 𝓝[>] 0,
          δ+(∫ w in (D.removed (fun _=>t))ᶜ,‖D.Q w‖) ≤
            ∫ w in ((criticalIter d c)⁻¹'D.removed (fun _=>t))ᶜ,‖D.Q w‖ := by
  obtain ⟨v,r,ε,hr,hε,hgap⟩ := invariant_cycle_positive_defect_disk hd hz hm0 A
  let E := closedBall v r
  have hEmeas : MeasurableSet E := measurableSet_closedBall
  have hEfin : volume E≠⊤ := (isCompact_closedBall v r).measure_ne_top
  have hEpos : 0<volume E := by
    exact (isOpen_ball.measure_pos (volume : Measure ℂ) ⟨v,mem_ball_self hr⟩).trans_le
      (measure_mono ball_subset_closedBall)
  let δ := volume.real E*ε
  have hδ : 0<δ := mul_pos (ENNReal.toReal_pos hEpos.ne' hEfin) hε
  refine ⟨δ,hδ,?_⟩
  let D := A.fluxData hz
  let F := criticalIter d c
  let M : Fin p→ℝ := fun i=>‖factor d (D.b i)‖+1
  have hM : ∀ i,0<M i := fun _=>by dsimp [M]; positivity
  have hlocal : ∀ i,∃ s>0,∀ w∈ball (D.b i) s,‖F w-F (D.b i)‖≤M i*‖w-D.b i‖ :=
    fun i=>local_lipschitz_of_hasDerivAt (hasDerivAt_criticalIter d c (D.b i))
      (by dsimp [M,factor]; linarith)
  choose s hs hbound using hlocal
  obtain ⟨ρ,hρ,hsep⟩ := D.exists_sep
  have l0 : Tendsto (id : ℝ→ℝ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have l1 : ∀ i,Tendsto (fun t : ℝ=>t/M i) (𝓝[>] 0) (𝓝 0) := fun i=>by
    simpa using l0.div_const (M i)
  have hgood : ∀ᶠ t : ℝ in 𝓝[>] 0,0<t ∧ t≤r ∧ t≤ρ ∧ (∀ i,t/M i≤ρ) ∧ ∀ i,t/M i≤s i :=
    (show ∀ᶠ t : ℝ in 𝓝[>] 0,0<t from self_mem_nhdsWithin).and
      ((l0.eventually_le_const hr).and ((l0.eventually_le_const hρ).and
       ((eventually_all.2 fun i=>(l1 i).eventually_le_const hρ).and
        (eventually_all.2 fun i=>(l1 i).eventually_le_const (hs i)))))
  have hinv : ∀ᵐ w : ℂ ∂volume,push d c D.Q w=D.Q w := by
    change ∀ᵐ w : ℂ ∂volume,push d c (A.fluxData hz).Q w=(A.fluxData hz).Q w
    rw [A.flux_Q_eq hz]
    exact invariantCycleData_push_ae A
  filter_upwards [hgood] with t ⟨ht,htr,htρ,hB,hsmall⟩
  let S := (D.removed (fun _=>t))ᶜ
  let B := D.removed (fun i=>t/M i)
  have MA := D.mass hρ hsep (A:=D.removed (fun _=>t)) (s:=fun _=>t) (fun _=>ht) (fun _=>htρ)
    (fun i=>inter_balls D.b (fun _=>t) i (fun _=>htρ) fun j hj=>hsep i j hj.symm)
  have MB := D.mass hρ hsep (A:=B) (s:=fun i=>t/M i) (fun i=>div_pos ht (hM i)) hB
    (fun i=>inter_balls D.b (fun i=>t/M i) i hB fun j hj=>hsep i j hj.symm)
  have hinner : B⊆F⁻¹'D.removed (fun _=>t) := by
    intro w hw
    obtain ⟨i,hi⟩ := mem_iUnion.1 hw
    have hi' : ‖w-D.b i‖<t/M i := mem_ball_iff_norm.1 hi
    have hloc := hbound i w (mem_ball_iff_norm.2 (hi'.trans_le (hsmall i)))
    apply mem_iUnion.2
    refine ⟨cycleNext hz i,mem_ball_iff_norm.2 ?_⟩
    have hstep : F (D.b i)=D.b (cycleNext hz i) := cycleNext_step hz i
    rw [← hstep]
    calc
      ‖F w-F (D.b i)‖ ≤ M i*‖w-D.b i‖ := hloc
      _ < t := by simpa [mul_comm] using (lt_div_iff₀ (hM i)).1 hi'
  have hpre : F⁻¹'S⊆Bᶜ := compl_subset_compl.2 hinner
  have hES : E⊆S := by
    intro w hw hwb
    obtain ⟨i,hi⟩ := mem_iUnion.1 hwb
    have hi' : dist w (orbitPoint d c z i)<t := hi
    have hdi := (hgap w hw).2.2 i i.isLt
    exact (not_lt_of_ge (htr.trans hdi)) hi'
  have hEslit : ∀ w∈E,(w-c).im≠0 := fun w hw=>(hgap w hw).2.1
  have hStrict (w : ℂ) (hw : w∈E) :
      ‖D.Q w‖+ε≤pushDensity d c (fun u=>‖D.Q u‖) w := by
    change ‖(A.fluxData hz).Q w‖+ε≤pushDensity d c (fun u=>‖(A.fluxData hz).Q u‖) w
    rw [A.flux_Q_eq hz]
    exact (hgap w hw).1
  change δ+(∫ w in S,‖D.Q w‖) ≤ ∫ w in (F⁻¹'S),‖D.Q w‖
  exact integral_norm_with_gap_le hd hinv (D.removed_measurable _).compl subset_rfl MA.1
    (MB.1.mono_set hpre) hEmeas hEfin hES hEslit hStrict

/-- An invariant normalized rational cycle differential forces strict expansion of
the cycle multiplier; it cannot exist even for a neutral cycle. -/
theorem invariantCycleData_impossible_nonrepelling {d p : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) (hm0 : cycleMultiplier d c z p≠0)
    (hm : ‖cycleMultiplier d c z p‖≤1) (A : InvariantCycleData d p c z) : False := by
  let D := A.fluxData hz
  let df : Fin p→ℂ := fun i=>factor d (orbitPoint d c z i)
  have hd0 : ∀ i : Fin p,df i≠0 := by
    intro i
    apply factor_ne_zero hd
    intro he
    exact hm0 ((cycleMultiplier_eq_zero_iff hd c z p).2 ⟨i,i.isLt,he⟩)
  obtain ⟨δ,hδ,hcmp⟩ := invariant_cycle_mass_gap hd hz hm0 A
  have hu := D.log_derivative_sum_lower_of_mass_gap (cycleNext hz) (cycleNext_step hz)
    (fun i=>hasDerivAt_criticalIter d c (orbitPoint d c z i)) hd0 hcmp
  have hlog : ∑ i : Fin p,Real.log ‖df i‖=Real.log ‖cycleMultiplier d c z p‖ := by
    change ∑ i : Fin p,Real.log ‖factor d (orbitPoint d c z i)‖=_
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ=>Real.log ‖factor d (orbitPoint d c z i)‖)]
    rw [← Real.log_prod (fun i hi=>norm_ne_zero_iff.mpr (hd0 ⟨i,Finset.mem_range.1 hi⟩))]
    rw [cycleMultiplier,Complex.norm_prod]
    rfl
  have hsum : δ≤2*Real.pi*∑ i : Fin p,Real.log ‖df i‖ := by
    simpa only [D,InvariantCycleData.fluxData,norm_one,one_mul,df,factor] using hu
  rw [hlog] at hsum
  have hnon := Real.log_nonpos (norm_nonneg _) hm
  have hnon' : 2*Real.pi*Real.log ‖cycleMultiplier d c z p‖≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hnon
  linarith

/-- The same actual Levin invariant exists for any analytically continued nonzero,
non-unit periodic multiplier, if its parameter derivative were zero. -/
theorem exists_invariantCycleData_of_periodic_branch_deriv_zero {d p : ℕ} (hd : 2≤d)
    {c z : ℂ} (hz : ExactPeriodicPoint d c z p)
    {ψ : ℂ→ℂ} (hψ0 : ψ c=z) (hψ : AnalyticAt ℂ ψ c)
    (hfix : ∀ᶠ t in 𝓝 c,orbitPoint d t (ψ t) p=ψ t)
    (hm0 : cycleMultiplier d c z p≠0) (hm1 : cycleMultiplier d c z p≠1)
    (hder : deriv (fun t=>cycleMultiplier d t (ψ t) p) c=0) :
    Nonempty (InvariantCycleData d p c z) := by
  obtain ⟨A,hA⟩ := exists_periodic_poleCoeff hd c z hm0 hm1
  have hsum := poleCoeff_sum_eq_multiplier_logderiv hd (A:=A) hψ hfix
    (by rwa [hψ0]) (by rwa [hψ0])
  rw [hψ0,hder,zero_div] at hsum
  have hmoment := poleCoeff_first_moment hd hz.periodic hm0 hA
  rw [hsum,mul_zero,add_zero] at hmoment
  have hd1 : (d:ℂ)-1≠0 := by
    rw [← show ((d-1:ℕ):ℂ)=(d:ℂ)-1 by exact_mod_cast (Nat.cast_sub (by omega : 1≤d))]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hmoment' : (∑ i∈Finset.range p,orbitPoint d c z i*poleCoeff d c z A i)=-(p:ℂ) := by
    apply mul_left_cancel₀ hd1
    linear_combination hmoment
  refine ⟨⟨A,hA,hsum,hmoment',?_⟩⟩
  intro w hwc hwb
  rw [push_cycleQ hd hz.periodic hm0 hA hwc (fun i hi=>hwb i hi),hsum,zero_mul,sub_zero]

/-- At every actual nonzero, non-parabolic nonrepelling exact periodic multiplier,
the parameter derivative of any analytic continuation is nonzero.
In particular this covers all irrationally neutral multipliers and rational neutral
multipliers other than 1, without assuming hyperbolicity density or local connectivity. -/
theorem nonrepelling_periodic_multiplier_branch_deriv_ne_zero {d p : ℕ} (hd : 2≤d)
    {c z : ℂ} (hz : ExactPeriodicPoint d c z p)
    {ψ : ℂ→ℂ} (hψ0 : ψ c=z) (hψ : AnalyticAt ℂ ψ c)
    (hfix : ∀ᶠ t in 𝓝 c,orbitPoint d t (ψ t) p=ψ t)
    (hm0 : cycleMultiplier d c z p≠0) (hm1 : cycleMultiplier d c z p≠1)
    (hm : ‖cycleMultiplier d c z p‖≤1) :
    deriv (fun t=>cycleMultiplier d t (ψ t) p) c≠0 := by
  intro hder
  obtain ⟨D⟩ := exists_invariantCycleData_of_periodic_branch_deriv_zero hd hz hψ0 hψ hfix hm0 hm1 hder
  exact invariantCycleData_impossible_nonrepelling hd hz hm0 hm D

end GeneralMultibrot.Levin

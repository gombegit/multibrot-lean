/-
Strict invariant differential obstruction for independent simple/double coefficients,
including genuine parabolic simple poles. A selected nonzero principal part of order
one or two can be regularized; the same actual rotation and analytic quotient argument
gives a strict positive mass gap.
-/
module

public import GeneralMultibrot.LevinMixedFlux
public import GeneralMultibrot.LevinStrictGeneral

@[expose] public section

open Set Filter Topology Metric Function Complex MeasureTheory
open scoped BigOperators

namespace GeneralMultibrot.LevinMixed
open GeneralMultibrot.Levin GeneralMultibrot.LevinFlux GeneralMultibrot.LevinMixedFlux

variable {ι : Type} [Fintype ι]

noncomputable def mixedTerm (D : MixedFluxData ι) (i : ι) (w : ℂ) : ℂ :=
  D.β i/(w-D.b i)^2+D.γ i/(w-D.b i)

theorem mixedTerm_analyticAt {D : MixedFluxData ι} {i : ι} {w : ℂ}
    (hw : w≠D.b i) : AnalyticAt ℂ (mixedTerm D i) w := by
  have hsub : AnalyticAt ℂ (fun u : ℂ=>u-D.b i) w := analyticAt_id.sub analyticAt_const
  exact (analyticAt_const.div (hsub.pow 2) (pow_ne_zero _ (sub_ne_zero.mpr hw))).add
    (analyticAt_const.div hsub (sub_ne_zero.mpr hw))

theorem mixedQ_analyticOnNhd {D : MixedFluxData ι} : AnalyticOnNhd ℂ D.Q (range D.b)ᶜ := by
  intro w hw
  change AnalyticAt ℂ (fun u=>∑ i,mixedTerm D i u) w
  exact Finset.analyticAt_fun_sum _ (fun i _=>mixedTerm_analyticAt (fun he=>hw ⟨i,he.symm⟩))

/-- The actual local pole order used in the regularized quotient. -/
noncomputable def poleOrder (D : MixedFluxData ι) (i : ι) : ℕ := by
  classical
  exact if D.β i=0 then 1 else 2

theorem poleOrder_pos (D : MixedFluxData ι) (i : ι) : 0<poleOrder D i := by
  classical
  unfold poleOrder
  split_ifs <;> norm_num

noncomputable def regularizedMixedPole (D : MixedFluxData ι) (i : ι) (w : ℂ) : ℂ := by
  classical
  exact (if D.β i=0 then D.γ i else D.β i+D.γ i*(w-D.b i)) +
    ∑ j∈Finset.univ.erase i,(w-D.b i)^(poleOrder D i)*mixedTerm D j w

theorem regularizedMixedPole_value_ne (D : MixedFluxData ι) (i : ι)
    (hi : D.β i≠0∨D.γ i≠0) : regularizedMixedPole D i (D.b i)≠0 := by
  classical
  by_cases hb:D.β i=0
  · have hγ := hi.resolve_left (not_not_intro hb)
    simp [regularizedMixedPole,hb,poleOrder,hγ]
  · simpa [regularizedMixedPole,hb,poleOrder] using hb

theorem regularizedMixedPole_eq (D : MixedFluxData ι) (i : ι) {w : ℂ} (hw : w≠D.b i) :
    regularizedMixedPole D i w=(w-D.b i)^(poleOrder D i)*D.Q w := by
  classical
  change _=(w-D.b i)^(poleOrder D i)*(∑ j,mixedTerm D j w)
  rw [← Finset.sum_erase_add _ (fun j=>mixedTerm D j w) (Finset.mem_univ i)]
  conv_rhs => rw [mul_add,Finset.mul_sum]
  unfold regularizedMixedPole
  by_cases hb:D.β i=0
  · simp only [hb,ite_eq_left,poleOrder,pow_one,mixedTerm,zero_div,zero_add]
    field_simp [sub_ne_zero.mpr hw]
    ring
  · simp only [poleOrder, hb, ite_false, mixedTerm]
    field_simp [sub_ne_zero.mpr hw]
    ring

theorem regularizedMixedPole_analyticAt (D : MixedFluxData ι) (i : ι) :
    AnalyticAt ℂ (regularizedMixedPole D i) (D.b i) := by
  classical
  have hsub : AnalyticAt ℂ (fun w : ℂ=>w-D.b i) (D.b i) := analyticAt_id.sub analyticAt_const
  have hterm : AnalyticAt ℂ (fun w=>if D.β i=0 then D.γ i else D.β i+D.γ i*(w-D.b i)) (D.b i) := by
    by_cases hb:D.β i=0
    · simpa only [hb,ite_eq_left] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ=>D.γ i) (D.b i))
    · simpa only [hb,ite_false] using
        (analyticAt_const.fun_add (analyticAt_const.fun_mul hsub) : AnalyticAt ℂ (fun w=>D.β i+D.γ i*(w-D.b i)) (D.b i))
  exact hterm.add (Finset.analyticAt_fun_sum _ (fun j hj=>(hsub.pow _).mul
    (mixedTerm_analyticAt (fun he=>(Finset.mem_erase.1 hj).1 (D.b_inj he).symm))))

/-- A genuine nonzero principal part makes the mixed rational differential nontrivial. -/
theorem mixedQ_not_eqOn_zero (D : MixedFluxData ι) (i : ι) (hi : D.β i≠0∨D.γ i≠0) :
    ¬ EqOn D.Q 0 (range D.b)ᶜ := by
  intro h
  let H := regularizedMixedPole D i
  have hH : ContinuousAt H (D.b i) := (regularizedMixedPole_analyticAt D i).continuousAt
  have hH0 : H (D.b i)≠0 := regularizedMixedPole_value_ne D i hi
  have hn : {w : ℂ | H w≠0}∈𝓝 (D.b i) := hH.preimage_mem_nhds (isOpen_ne.mem_nhds hH0)
  have hInf := infinite_of_mem_nhds (D.b i) hn
  apply hInf ((finite_range D.b).subset ?_)
  intro w hw
  by_contra hwb
  have hwz : w≠D.b i := fun he=>hwb ⟨i,he.symm⟩
  have hQ := h hwb
  change D.Q w=0 at hQ
  apply hw
  rw [show H w=(w-D.b i)^(poleOrder D i)*D.Q w from regularizedMixedPole_eq D i hwz,hQ,mul_zero]

/-- Rotating any marked nonzero pole by a nontrivial d-th root of unity cannot
meet another marked pole, when the return map permutes these marked poles injectively. -/
theorem rotated_mixedPole_not_range (D : MixedFluxData ι) {d : ℕ} {c ζ : ℂ} {σ : ι→ι}
    (hσ : Injective σ) (hstep : ∀ i,criticalIter d c (D.b i)=D.b (σ i))
    (hζ : ζ^d=1) (hζ1 : ζ≠1) (i : ι) (hb : D.b i≠0) : ζ*D.b i∉range D.b := by
  rintro ⟨j,hj⟩
  have he : criticalIter d c (D.b j)=criticalIter d c (D.b i) := by
    rw [hj,criticalIter,criticalIter,mul_pow,hζ,one_mul]
  rw [hstep,hstep] at he
  have hji := hσ (D.b_inj he)
  subst j
  exact hζ1 (mul_right_cancel₀ hb (by rw [← hj,one_mul]))

/-- Near any selected marked pole, all other sufficiently close points have
regular targets away from the critical value and all marked poles. -/
theorem eventually_target_good_near_mixedPole (D : MixedFluxData ι) {d : ℕ} (hd : 0<d)
    {c : ℂ} (i : ι) :
    ∀ᶠ w in 𝓝 (D.b i),w≠D.b i→criticalIter d c w≠c∧criticalIter d c w∉range D.b := by
  let B := criticalIter d c ⁻¹' insert c (range D.b)
  have hB := finite_preimage_finset hd c ((finite_range D.b).insert c)
  have hclosed : IsClosed (B\{D.b i}) := hB.sdiff.isClosed
  have hn : (B\{D.b i})ᶜ∈𝓝 (D.b i) := hclosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [hn] with w hw hwne
  have hBnot : w∉B := fun he=>hw ⟨he,hwne⟩
  exact ⟨fun he=>hBnot (Or.inl he),fun he=>hBnot (Or.inr he)⟩

/-- Any invariant finite weighted pole collection with at least one nonzero double coefficient
has strictly positive triangle defect at a regular target. -/
theorem mixed_strict_defect (D : MixedFluxData ι) {d : ℕ} (hd : 2≤d) {c : ℂ}
    {σ : ι→ι} (hσ : Injective σ) (hstep : ∀ i,criticalIter d c (D.b i)=D.b (σ i))
    (hb0 : ∀ i,D.b i≠0) (i : ι) (hβ : D.β i≠0∨D.γ i≠0)
    (hInv : ∀ w : ℂ,w≠c→w∉range D.b→push d c D.Q w=D.Q w) :
    ∃ v : ℂ,v≠c∧v∉range D.b∧‖D.Q v‖<pushDensity d c (fun u=>‖D.Q u‖) v := by
  let z := D.b i
  classical
  let Q := D.Q
  let H := regularizedMixedPole D i
  let ζ := Complex.exp (2*Real.pi*Complex.I/(d:ℂ))
  have hprim : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d (by omega)
  have hζpow : ζ^d=1 := hprim.pow_eq_one
  have hζ0 : ζ≠0 := fun he=>by rw [he,zero_pow (by omega : d≠0)] at hζpow; exact zero_ne_one hζpow
  have hζ1 : ζ≠1 := by
    intro he
    have hh := (hprim.pow_eq_one_iff_dvd 1).1 (by simp [he])
    have := Nat.dvd_one.mp hh
    omega
  have hz0 : z≠0 := hb0 i
  have hrot : ζ*z∉range D.b := rotated_mixedPole_not_range D hσ hstep hζpow hζ1 i (hb0 i)
  have hQa := mixedQ_analyticOnNhd (D:=D)
  have hHa : AnalyticAt ℂ H z := regularizedMixedPole_analyticAt D i
  have hH0 : H z≠0 := regularizedMixedPole_value_ne D i hβ
  have hHne : ∀ᶠ w in 𝓝 z,H w≠0 :=
    hHa.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hH0)
  let R : ℂ→ℂ := fun w => (w-z)^(poleOrder D i)*Q (ζ*w)*(factor d w)^2/(H w*(factor d (ζ*w))^2)
  have hRa : AnalyticAt ℂ R z := by
    have hsub : AnalyticAt ℂ (fun w : ℂ=>w-z) z := analyticAt_id.sub analyticAt_const
    have hrotA : AnalyticAt ℂ (fun w : ℂ=>ζ*w) z := analyticAt_const.mul analyticAt_id
    have hQrot : AnalyticAt ℂ (fun w : ℂ=>Q (ζ*w)) z :=
      AnalyticAt.comp (f:=fun w : ℂ=>ζ*w) (hQa (ζ*z) hrot) hrotA
    have hfact : AnalyticAt ℂ (factor d) z := analyticAt_const.mul (analyticAt_id.pow _)
    have hfactRot : AnalyticAt ℂ (fun w : ℂ=>factor d (ζ*w)) z :=
      analyticAt_const.mul (hrotA.pow _)
    apply (((hsub.pow (poleOrder D i)).mul hQrot).mul (hfact.pow 2)).div (hHa.mul (hfactRot.pow 2))
    exact mul_ne_zero hH0
      (pow_ne_zero _ (factor_ne_zero hd (mul_ne_zero hζ0 hz0)))
  have hR0 : R z=0 := by simp [R,(poleOrder_pos D i).ne']
  by_contra hno
  have hEq (v : ℂ) (hvc : v≠c) (hvp : v∉range D.b) :
      ‖Q v‖=pushDensity d c (fun u=>‖Q u‖) v := by
    refine le_antisymm ?_ (le_of_not_gt (fun h=>hno ⟨v,hvc,hvp,h⟩))
    have he : push d c Q v=Q v := hInv v hvc hvp
    rw [← he]
    exact norm_push_le_pushDensity d c v Q
  have hRreal : ∀ᶠ w in 𝓝 z,(R w).im=0 := by
    filter_upwards [hHne,eventually_target_good_near_mixedPole D (by omega : 0<d) (c:=c) i] with w hwH hwgood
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
      rw [hInv t hgood.1 hgood.2]
      exact hEq t hgood.1 hgood.2
    have hpair := norm_add_eq_of_norm_multiset_sum_eq hwM hζM hwζ hsum
    have hHweq : H w=(w-z)^(poleOrder D i)*Q w := regularizedMixedPole_eq D i hwz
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
    change (w-z)^(poleOrder D i)*Q (ζ*w)*(factor d w)^2/(H w*(factor d (ζ*w))^2)=0 at hRw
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
  have hconn := (finite_range D.b).countable.isConnected_compl_of_one_lt_rank
    (by simp [Complex.rank_real_complex])
  have hQeq := hQa.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hconn.isPreconnected
    hrot hQev.frequently
  exact mixedQ_not_eqOn_zero D i hβ hQeq



/-- Push-density of any weighted finite-pole rational differential is continuous at each
regular target, provided its marked pole set is forward invariant. -/
theorem continuousAt_mixed_pushDensity (D : MixedFluxData ι) {d : ℕ} (hd : 2≤d)
    {c v : ℂ} {σ : ι→ι} (hstep : ∀ i,criticalIter d c (D.b i)=D.b (σ i))
    (hv : v≠c) (hvp : v∉range D.b) :
    ContinuousAt (pushDensity d c (fun w=>‖D.Q w‖)) v := by
  classical
  let Q := D.Q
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
    have hregular : ζ*r v∉range D.b := by
      rintro ⟨i,hi⟩
      apply hvp
      refine ⟨σ i,?_⟩
      change D.b i=ζ*r v at hi
      rw [← hstep i,hi,hpre]
    have hpre0 : ζ*r v≠0 := by
      intro he
      rw [he,zero_pow (by omega : d≠0)] at hpow
      exact hs₀ hpow.symm
    have hQc : ContinuousAt Q (ζ*r v) :=
      (mixedQ_analyticOnNhd (D:=D) _ hregular).continuousAt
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

/-- Uniform strict-defect disk separated from every pole of a finite weighted collection. -/
theorem mixed_positive_defect_disk (D : MixedFluxData ι) {d : ℕ} (hd : 2≤d) {c : ℂ}
    {σ : ι→ι} (hσ : Injective σ) (hstep : ∀ i,criticalIter d c (D.b i)=D.b (σ i))
    (hb0 : ∀ i,D.b i≠0) (i : ι) (hβ : D.β i≠0∨D.γ i≠0)
    (hInv : ∀ w : ℂ,w≠c→w∉range D.b→push d c D.Q w=D.Q w) :
    ∃ (v : ℂ) (r ε : ℝ), 0<r ∧ 0<ε ∧
      ∀ w∈closedBall v r,‖D.Q w‖+ε≤pushDensity d c (fun u=>‖D.Q u‖) w ∧
        (w-c).im≠0 ∧ ∀ j,r≤dist w (D.b j) := by
  obtain ⟨v₀,hvc,hvp,hstrict⟩ := mixed_strict_defect D hd hσ hstep hb0 i hβ hInv
  let Q := D.Q
  let g : ℂ→ℝ := fun w=>pushDensity d c (fun u=>‖Q u‖) w-‖Q w‖
  have hg : ContinuousAt g v₀ :=
    (continuousAt_mixed_pushDensity D hd hstep hvc hvp).sub
      (mixedQ_analyticOnNhd (D:=D) v₀ hvp).continuousAt.norm
  let ε := g v₀/2
  have hg0 : 0<g v₀ := sub_pos.2 hstrict
  have hε : 0<ε := half_pos hg0
  have hgN : ∀ᶠ w in 𝓝 v₀, ε<g w :=
    hg.preimage_mem_nhds (Ioi_mem_nhds (show ε<g v₀ by dsimp [ε]; linarith))
  have hpN : ∀ᶠ w in 𝓝 v₀,w∉range D.b :=
    (finite_range D.b).isClosed.isOpen_compl.mem_nhds hvp
  have hgood : ∀ᶠ w in 𝓝 v₀,ε<g w ∧ w∉range D.b := hgN.and hpN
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
  intro j
  have hnot : D.b j∉ball v s := by
    intro hb
    have hbad := (hRgood _ (hsmall hb).1).2
    exact hbad ⟨j,rfl⟩
  have hbD : s≤dist v (D.b j) := by
    rw [dist_comm]
    exact le_of_not_gt (fun h=>hnot h)
  have htri := dist_triangle v w (D.b j)
  have hwd : dist v w≤s/2 := by rw [dist_comm]; exact hw
  linarith


/-- Uniform strict mass gap for any invariant weighted finite-pole collection. -/
theorem mixed_strict_mass_gap (D : MixedFluxData ι) {d : ℕ} (hd : 2≤d) {c : ℂ}
    {σ : ι→ι} (hσ : Injective σ) (hstep : ∀ i,criticalIter d c (D.b i)=D.b (σ i))
    (hb0 : ∀ i,D.b i≠0) (i : ι) (hβ : D.β i≠0∨D.γ i≠0)
    (hInv : ∀ w : ℂ,w≠c→w∉range D.b→push d c D.Q w=D.Q w) :
    ∃ δ>0,∀ᶠ t : ℝ in 𝓝[>] 0,
      δ+(∫ w in (D.removed (fun _=>t))ᶜ,‖D.Q w‖) ≤
        ∫ w in ((criticalIter d c)⁻¹'D.removed (fun _=>t))ᶜ,‖D.Q w‖ := by
  obtain ⟨v,r,ε,hr,hε,hgap⟩ := mixed_positive_defect_disk D hd hσ hstep hb0 i hβ hInv
  let E := closedBall v r
  have hEmeas : MeasurableSet E := measurableSet_closedBall
  have hEfin : volume E≠⊤ := (isCompact_closedBall v r).measure_ne_top
  have hEpos : 0<volume E := by
    exact (isOpen_ball.measure_pos (volume : Measure ℂ) ⟨v,mem_ball_self hr⟩).trans_le
      (measure_mono ball_subset_closedBall)
  let δ := volume.real E*ε
  have hδ : 0<δ := mul_pos (ENNReal.toReal_pos hEpos.ne' hEfin) hε
  refine ⟨δ,hδ,?_⟩
  let F := criticalIter d c
  let M : ι→ℝ := fun i=>‖factor d (D.b i)‖+1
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
    filter_upwards [(countable_singleton c).ae_notMem volume,(finite_range D.b).countable.ae_notMem volume] with w hw hwb
    exact hInv w (by simpa using hw) hwb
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
    refine ⟨σ i,mem_ball_iff_norm.2 ?_⟩
    have he : F (D.b i)=D.b (σ i) := hstep i
    rw [← he]
    calc
      ‖F w-F (D.b i)‖ ≤ M i*‖w-D.b i‖ := hloc
      _ < t := by simpa [mul_comm] using (lt_div_iff₀ (hM i)).1 hi'
  have hpre : F⁻¹'S⊆Bᶜ := compl_subset_compl.2 hinner
  have hES : E⊆S := by
    intro w hw hwb
    obtain ⟨i,hi⟩ := mem_iUnion.1 hwb
    have hi' : dist w (D.b i)<t := hi
    have hdi := (hgap w hw).2.2 i
    exact (not_lt_of_ge (htr.trans hdi)) hi'
  have hEslit : ∀ w∈E,(w-c).im≠0 := fun w hw=>(hgap w hw).2.1
  have hStrict (w : ℂ) (hw : w∈E) :
      ‖D.Q w‖+ε≤pushDensity d c (fun u=>‖D.Q u‖) w := (hgap w hw).1
  change δ+(∫ w in S,‖D.Q w‖) ≤ ∫ w in (F⁻¹'S),‖D.Q w‖
  exact integral_norm_with_gap_le hd hinv (D.removed_measurable _).compl subset_rfl MA.1
    (MB.1.mono_set hpre) hEmeas hEfin hES hEslit hStrict

/-- General weighted strict logarithmic expansion obstruction. -/
theorem mixed_log_derivative_sum_strict_pos (D : MixedFluxData ι) {d : ℕ} (hd : 2≤d)
    {c : ℂ} {σ : ι→ι} (hσ : Injective σ)
    (hstep : ∀ i,criticalIter d c (D.b i)=D.b (σ i))
    (hb0 : ∀ i,D.b i≠0) (i : ι) (hβ : D.β i≠0∨D.γ i≠0)
    (hInv : ∀ w : ℂ,w≠c→w∉range D.b→push d c D.Q w=D.Q w) :
    0<∑ j,‖D.β j‖*Real.log ‖factor d (D.b j)‖ := by
  obtain ⟨δ,hδ,hcmp⟩ := mixed_strict_mass_gap D hd hσ hstep hb0 i hβ hInv
  have h := D.log_derivative_sum_lower_of_mass_gap σ hstep
    (fun j=>hasDerivAt_criticalIter d c (D.b j)) (fun j=>factor_ne_zero hd (hb0 j)) hcmp
  exact pos_of_mul_pos_right (hδ.trans_le h) (by positivity)

end GeneralMultibrot.LevinMixed

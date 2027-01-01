/-
Private GeneralMultibrot research development.
Uniform inverse disks at arbitrary (possibly co-root-close) primitive
root attachments of a component with a regular common collar.
-/
module
public import GeneralMultibrot.UnboundedGlobalCollar

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped BigOperators
namespace GeneralMultibrot.UnboundedParentLocalInverse
open UnboundedChartDistortion UnboundedParameterChart
set_option maxHeartbeats 1000000

/-- Remove a finite set of simple zeros by actual analytic divided
differences; the quotient is analytic and nowhere zero throughout
the original domain, including the former zeros. -/
theorem factor_simple_zeros {U : Set ℂ} (hU : IsOpen U)
    (S : Finset ℂ) (hS : (↑S : Set ℂ) ⊆ U) (g : ℂ→ℂ)
    (hg : AnalyticOnNhd ℂ g U)
    (hzero : ∀ w∈U,g w=0 ↔ w∈S) (hsimple : ∀ w∈S,deriv g w≠0) :
    ∃ h : ℂ→ℂ,AnalyticOnNhd ℂ h U ∧
      (∀ w∈U,h w≠0) ∧
      (∀ w∈U,g w=h w * ∏ a∈S,(w-a)) := by
  classical
  induction S using Finset.induction_on generalizing g with
  | empty =>
    exact ⟨g,hg,fun w hw hz=>Finset.notMem_empty w ((hzero w hw).1 hz),by simp⟩
  | @insert a S ha ih =>
    have haU : a∈U := hS (by simp)
    have hS' : (↑S : Set ℂ)⊆U := fun w hw=>hS (by simp only [Finset.coe_insert,Set.mem_insert_iff];exact Or.inr hw)
    let g' := dslope g a
    have hg' : AnalyticOnNhd ℂ g' U := fun w hw=>(hg w hw).dslope a
    have hga : g a=0 := (hzero a haU).2 (Finset.mem_insert_self _ _)
    have hrel : ∀ w : ℂ,g w=(w-a)*g' w := by
      intro w
      have hh := sub_smul_dslope g a w
      simpa [g',hga,smul_eq_mul] using hh.symm
    have hg'a : g' a≠0 := by
      rw [show g' a=deriv g a from dslope_same g a]
      exact hsimple a (Finset.mem_insert_self _ _)
    have hz' : ∀ w∈U,g' w=0↔w∈S := by
      intro w hw
      by_cases he : w=a
      · subst w
        exact ⟨fun h=>False.elim (hg'a h),fun h=>False.elim (ha h)⟩
      · rw [(show g' w=0 ↔ g w=0 from by rw [hrel w,mul_eq_zero];exact ⟨Or.inr,fun h=>h.resolve_left (sub_ne_zero.2 he)⟩),hzero w hw]
        simp [he]
    have hSimp' : ∀ w∈S,deriv g' w≠0 := by
      intro w hw
      have hwU := hS' hw
      have hwne : w≠a := fun h=>ha (h ▸ hw)
      have hg'0 := (hz' w hwU).2 hw
      have hder := ((((hasDerivAt_id w).sub_const a).mul (hg' w hwU).differentiableAt.hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall (fun x=>hrel x)))
      have he := hsimple w (Finset.mem_insert_of_mem hw)
      rw [hder.deriv,hg'0,mul_zero,zero_add] at he
      exact right_ne_zero_of_mul he
    obtain ⟨h,hh,hn,hfac⟩ := ih hS' g' hg' hz' hSimp'
    refine ⟨h,hh,hn,fun w hw=>?_⟩
    rw [hrel w,hfac w hw,Finset.prod_insert ha]
    ring

/-- Lower product bound at arbitrary distinct primitive attachment.
At most one unit zero can be near the attachment; all other factors
are uniformly bounded below, even as the denominator grows. -/
theorem root_product_lower {m k : ℕ} (hm : 0<m) (hk : 2≤k) {ζ : ℂ}
    (hζ : ‖ζ‖=1) (hξ : IsPrimitiveRoot (ζ^m) k)
    (S : Finset ℂ) (hS : ∀ a∈S,a^m=1) (hcard : S.card≤m) :
    (1/(2*(m:ℝ)))^m/(k:ℝ) ≤ ∏ a∈S,‖ζ-a‖ := by
  classical
  let b := 1/(2*(m:ℝ))
  have hmR : 0<(m:ℝ) := Nat.cast_pos.2 hm
  have hkR : 1≤(k:ℝ) := by exact_mod_cast (show 1≤k by omega)
  have hb : 0<b := by dsimp [b];positivity
  have hb1 : b≤1 := by
    dsimp [b]
    apply (div_le_iff₀ (by positivity)).2
    have hm1 : 1≤(m:ℝ) := by exact_mod_cast hm
    linarith
  have hξne : ζ^m≠1 := by
    intro h
    have hv := hξ.dvd_of_pow_eq_one 1 (by rw [h,one_pow])
    exact (by omega : ¬ k≤1) (Nat.le_of_dvd one_pos hv)
  have hroot : ∀ a∈S,‖a‖=1 := fun a ha=>Complex.norm_eq_one_of_pow_eq_one (hS a ha) hm.ne'
  have hlow : ∀ a∈S,b/(k:ℝ)≤‖ζ-a‖ := by
    intro a ha
    have hNorm : ‖ζ^m‖=1 := by rw [norm_pow,hζ,one_pow]
    have h := norm_pow_sub_pow_le_unit hζ (hroot a ha) m
    rw [hS a ha] at h
    have h' : (1:ℝ)/(k:ℝ)≤‖ζ^m-1‖ := by
      by_contra! h'
      exact hξne (unit_roots_eq_of_close (by omega) hξ.pow_eq_one (one_pow _) hNorm norm_one h')
    have h'' := h'.trans h
    have hkpos : 0<(k:ℝ) := lt_of_lt_of_le zero_lt_one hkR
    dsimp [b]
    apply (div_le_iff₀ hkpos).2
    apply (div_le_iff₀ (by positivity : 0<2*(m:ℝ))).2
    have hh := (div_le_iff₀ hkpos).1 h''
    nlinarith [mul_nonneg hmR.le (norm_nonneg (ζ-a)),mul_nonneg hkpos.le (norm_nonneg (ζ-a))]
  have hFar : ∀ a∈S,∀ c∈S,a≠c→‖ζ-a‖<b→b≤‖ζ-c‖ := by
    intro a ha c hc hne hclose
    by_contra! hcclose
    have h := norm_sub_le (a-ζ) (c-ζ)
    rw [show a-ζ-(c-ζ)=a-c by ring,norm_sub_rev a ζ,norm_sub_rev c ζ] at h
    have hb' : b+b=1/(m:ℝ) := by dsimp [b];ring
    exact hne (unit_roots_eq_of_close hm (hS a ha) (hS c hc) (hroot a ha) (hroot c hc)
      (h.trans_lt (by linarith)))
  change b^m/(k:ℝ)≤_
  by_cases hex : ∃ a∈S,‖ζ-a‖<b
  · obtain ⟨a,ha,hclose⟩ := hex
    have hcEr : (S.erase a).card+1=S.card := Finset.card_erase_add_one ha
    have hrest : b^(S.erase a).card≤∏ c∈S.erase a,‖ζ-c‖ := by
      simpa using Finset.prod_le_prod₀ (fun c (_ : c∈S.erase a)=>hb.le)
        (fun c hc=>hFar a ha c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc).symm hclose)
    have hprod := mul_le_mul (hlow a ha) hrest (by positivity) (by positivity : 0≤‖ζ-a‖)
    rw [Finset.mul_prod_erase S (fun c=>‖ζ-c‖) ha] at hprod
    have hpow : b^m≤b^(S.erase a).card * b := by
      rw [← pow_succ]
      exact pow_le_pow_of_le_one hb.le hb1 (hcEr ▸ hcard)
    calc
      _≤(b^(S.erase a).card*b)/(k:ℝ) := div_le_div_of_nonneg_right hpow (by positivity)
      _=(b/(k:ℝ))*b^(S.erase a).card := by ring
      _≤_ := hprod
  · push_neg at hex
    have hP : b^S.card≤∏ a∈S,‖ζ-a‖ := by
      simpa using Finset.prod_le_prod₀ (fun a (_ : a∈S)=>hb.le) hex
    have hpow : b^m≤b^S.card := pow_le_pow_of_le_one hb.le hb1 hcard
    exact (div_le_self (by positivity) hkR).trans (hpow.trans hP)


/-- Uniform derivative lower bound at *every* primitive attachment,
including sequences approaching a ramified co-root. Normalized
derivative has at most the fixed m simple root-of-unity zeros. -/
theorem normalized_attachment_derivative_lower {m : ℕ} (hm : 0<m)
    {ε M : ℝ} (hε : 0<ε) (hM : 1≤M) :
    ∃ l : ℝ,0<l ∧
      ∀ g : ℂ→ℂ,AnalyticOnNhd ℂ g (ball (0:ℂ) (1+ε)) →
      ‖g 0‖=1 →
      (∀ w∈closedBall (0:ℂ) (1+ε/2),‖g w‖≤M) →
      (∀ w∈ball (0:ℂ) (1+ε),g w=0→w^m=1 ∧ deriv g w≠0) →
      ∀ (k : ℕ),2≤k→∀ ζ : ℂ,‖ζ‖=1→IsPrimitiveRoot (ζ^m) k →
      l/(k:ℝ)≤‖g ζ‖ := by
  classical
  let R := 1+ε/2
  let b := min 1 (ε/2)
  let B := M/b^m
  let D := ((R+1)/(R-1))*(1-Real.log B⁻¹)
  let l := Real.exp (-D)*(1/(2*(m:ℝ)))^m
  have hb : 0<b := lt_min one_pos (half_pos hε)
  have hb1 : b≤1 := min_le_left _ _
  have hB1 : 1≤B := by
    dsimp [B]
    have hbp := pow_le_one₀ hb.le hb1 (n:=m)
    exact (le_div_iff₀ (pow_pos hb m)).2 (by linarith)
  have hBp : 0<B := zero_lt_one.trans_le hB1
  have hR : 1<R := by dsimp [R];linarith
  have hD : 0<D := by
    dsimp [D]
    have hl := Real.log_nonpos (inv_pos.2 hBp).le (inv_le_one_of_one_le₀ hB1)
    exact mul_pos (div_pos (by linarith) (by linarith)) (by linarith)
  refine ⟨l,by dsimp [l];positivity,?_⟩
  intro g hg h0 hupper hzero k hk ζ hζ hξ
  let S₀ := Polynomial.nthRootsFinset m (1:ℂ)
  let S := S₀.filter (fun w=>g w=0)
  have hSroot : ∀ a∈S,a^m=1 := fun a ha=>
    (Polynomial.mem_nthRootsFinset hm 1).1 (Finset.mem_filter.1 ha).1
  have hSunit : ∀ a∈S,‖a‖=1 := fun a ha=>Complex.norm_eq_one_of_pow_eq_one (hSroot a ha) hm.ne'
  have hS : (↑S : Set ℂ)⊆ball (0:ℂ) (1+ε) := by
    intro a ha
    exact mem_ball_zero_iff.2 ((hSunit a ha).trans_lt (by linarith))
  have hSimp : ∀ a∈S,deriv g a≠0 := fun a ha=>(hzero a (hS ha) (Finset.mem_filter.1 ha).2).2
  have hZ : ∀ w∈ball (0:ℂ) (1+ε),g w=0↔w∈S := by
    intro w hw
    constructor
    · intro h
      exact Finset.mem_filter.2 ⟨(Polynomial.mem_nthRootsFinset hm 1).2 (hzero w hw h).1,h⟩
    · intro h
      exact (Finset.mem_filter.1 h).2
  have hcard : S.card≤m := (Finset.card_filter_le S₀ _).trans
    ((Multiset.toFinset_card_le (Polynomial.nthRoots m (1:ℂ))).trans (Polynomial.card_nthRoots m _))
  obtain ⟨h,hh,hne,hfac⟩ := factor_simple_zeros isOpen_ball S hS g hg hZ hSimp
  have h0U : (0:ℂ)∈ball (0:ℂ) (1+ε) := mem_ball_self (by linarith)
  have hanchor : ‖h 0‖=1 := by
    have hv := congrArg norm (hfac 0 h0U)
    rw [norm_mul,norm_prod] at hv
    have hP : (∏ a∈S,‖(0:ℂ)-a‖)=1 := by
      refine Finset.prod_eq_one fun a ha=>?_
      rw [zero_sub,norm_neg,hSunit a ha]
    rw [h0,hP,mul_one] at hv
    exact hv.symm
  have hRsub : closedBall (0:ℂ) R⊆ball (0:ℂ) (1+ε) := closedBall_subset_ball (by dsimp [R];linarith)
  have hfrontBound : ∀ w∈frontier (ball (0:ℂ) R),‖h w‖≤B := by
    intro w hw
    rw [frontier_ball _ (by linarith : 0<R).ne',mem_sphere,dist_zero_right] at hw
    have hwC : w∈closedBall (0:ℂ) R := mem_closedBall_zero_iff.2 hw.le
    have hv := congrArg norm (hfac w (hRsub hwC))
    rw [norm_mul,norm_prod] at hv
    have hprod : b^m≤∏ a∈S,‖w-a‖ := by
      have hP : b^S.card≤∏ a∈S,‖w-a‖ := by
        simpa using Finset.prod_le_prod₀ (s:=S) (f:=fun _=>b) (g:=fun a=>‖w-a‖)
          (fun _ _=>hb.le) (fun a ha=>by
            have hn := norm_sub_norm_le w a
            rw [hw,hSunit a ha] at hn
            exact (min_le_right _ _).trans (by dsimp [R] at hn;linarith))
      exact (pow_le_pow_of_le_one hb.le hb1 hcard).trans hP
    apply (le_div_iff₀ (pow_pos hb m)).2
    have hmul := mul_le_mul_of_nonneg_left hprod (norm_nonneg (h w))
    exact hmul.trans (hv ▸ hupper w hwC)
  have hBd : ∀ w∈ball (0:ℂ) R,‖h w‖≤B := by
    intro w hw
    have hcl : closure (ball (0:ℂ) R)⊆ball (0:ℂ) (1+ε) := by
      rw [closure_ball _ (by linarith : 0<R).ne']
      exact hRsub
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hh.differentiableOn.mono hcl).diffContOnCl hfrontBound (subset_closure hw)
  let f := fun w : ℂ=>(h w)⁻¹
  have hRsub' : ball (0:ℂ) R⊆ball (0:ℂ) (1+ε) := ball_subset_closedBall.trans hRsub
  have hf : AnalyticOnNhd ℂ f (ball (0:ℂ) R) := fun w hw=>(hh w (hRsub' hw)).fun_inv (hne w (hRsub' hw))
  have hfBound : ∀ w∈ball (0:ℂ) R,B⁻¹≤‖f w‖ := by
    intro w hw
    rw [show f w=(h w)⁻¹ from rfl,norm_inv]
    exact inv_anti₀ (norm_pos_iff.2 (hne w (hRsub' hw))) (hBd w hw)
  have hζR : ζ∈ball (0:ℂ) R := mem_ball_zero_iff.2 (hζ ▸ hR)
  have hH := (logNorm_harnack_lower (by linarith : 0<R) (inv_pos.2 hBp) hf hfBound hζR).1
  rw [sub_zero,hζ,show f 0=(h 0)⁻¹ from rfl,show f ζ=(h ζ)⁻¹ from rfl] at hH
  simp only [norm_inv,hanchor,inv_one,Real.log_one,add_zero] at hH
  have hlog : Real.log ‖f ζ‖≤D := by
    have he : 1+Real.log ‖h ζ‖⁻¹-Real.log B⁻¹≤((R+1)*(1-Real.log B⁻¹))/(R-1) :=
      (le_div_iff₀ (sub_pos.2 hR)).2 (by simpa only [mul_comm (R-1)] using hH)
    change Real.log ‖(h ζ)⁻¹‖≤D
    rw [norm_inv]
    have hh : 0≤1-Real.log B⁻¹ := by
      have hx := Real.log_nonpos (inv_pos.2 hBp).le (inv_le_one_of_one_le₀ hB1)
      linarith
    have he' : 1+Real.log ‖h ζ‖⁻¹-Real.log B⁻¹≤D := by
      rw [show D=((R+1)*(1-Real.log B⁻¹))/(R-1) by dsimp [D];ring]
      exact he
    linarith
  have hhp : 0<‖h ζ‖ := norm_pos_iff.2 (hne ζ (hRsub' hζR))
  have hlower : Real.exp (-D)≤‖h ζ‖ := by
    -- Use the strictly positive argument to take the real logarithm.
    change Real.log ‖(h ζ)⁻¹‖≤D at hlog
    rw [norm_inv,Real.log_inv] at hlog
    calc
      _≤Real.exp (Real.log ‖h ζ‖) := Real.exp_le_exp.2 (by linarith)
      _=_ := Real.exp_log hhp
  have hv := congrArg norm (hfac ζ (hRsub' hζR))
  rw [norm_mul,norm_prod] at hv
  have hP := root_product_lower hm hk hζ hξ S hSroot hcard
  have hK : 0<(k:ℝ) := Nat.cast_pos.2 (by omega)
  calc
    l/(k:ℝ)=Real.exp (-D)*((1/(2*(m:ℝ)))^m/(k:ℝ)) := by dsimp [l];ring
    _≤‖h ζ‖*(∏ a∈S,‖ζ-a‖) := mul_le_mul hlower hP (by positivity) (norm_nonneg _)
    _=‖g ζ‖ := hv.symm


/-- Common relative inverse disk. The inverse value is the same
component coordinate, not an arbitrary branch of a multiplier
equation. The physical radius is of order |f'(ζ)|/k, which also
handles attachments arbitrarily close to co-roots. -/
theorem uniform_attachment_local_inverse {m : ℕ} (hm : 0<m)
    {ε M : ℝ} (hε : 0<ε) (hM : 1≤M) :
    ∃ δ l : ℝ,0<δ ∧ 0<l ∧
      ∀ f : ℂ→ℂ,AnalyticOnNhd ℂ f (ball (0:ℂ) (1+ε)) →
      deriv f 0≠0 →
      (∀ w∈closedBall (0:ℂ) (1+ε/2),‖deriv f w‖≤M*‖deriv f 0‖) →
      (∀ w∈ball (0:ℂ) (1+ε),deriv f w=0→w^m=1 ∧ deriv (deriv f) w≠0) →
      ∀ (k : ℕ),2≤k→∀ ζ : ℂ,‖ζ‖=1→IsPrimitiveRoot (ζ^m) k →
      l/((k:ℕ):ℝ)*‖deriv f 0‖≤‖deriv f ζ‖ ∧
      ∃ I : ℂ→ℂ,
        AnalyticOnNhd ℂ I (ball (f ζ) (δ*‖deriv f ζ‖/(4*k))) ∧ I (f ζ)=ζ ∧
        (∀ a∈ball (f ζ) (δ*‖deriv f ζ‖/(4*k)),
          f (I a)=a ∧
          I a∈ball ζ (δ/k) ∧
          ‖I a-ζ‖≤2*‖a-f ζ‖/‖deriv f ζ‖) ∧
        (∀ᶠ w in 𝓝 ζ,I (f w)=w) := by
  obtain ⟨l,hl,hLower⟩ := normalized_attachment_derivative_lower hm hε hM
  let C := 8*M/ε
  have hC : 0<C := by dsimp [C];positivity
  let δ := min (ε/4) (min (1/4:ℝ) (l/(2*C)))
  have hδ : 0<δ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hδε : δ≤ε/4 := min_le_left _ _
  have hδC : C*δ≤l/2 := by
    have hh : δ≤l/(2*C) := (min_le_right (ε/4) _).trans (min_le_right (1/4:ℝ) _)
    exact (mul_le_mul_of_nonneg_left hh hC.le).trans_eq (by field_simp)
  refine ⟨δ,l,hδ,hl,?_⟩
  intro f hf h0 hUpper hZero k hk ζ hζ hξ
  let D := deriv f 0
  have hDn : 0<‖D‖ := norm_pos_iff.2 h0
  have hkR : 0<(k:ℝ) := Nat.cast_pos.2 (by omega)
  have hk1 : 1≤(k:ℝ) := by exact_mod_cast (show 1≤k by omega)
  let g := fun w=>deriv f w/D
  have hder := hf.deriv_of_isOpen isOpen_ball
  have hg : AnalyticOnNhd ℂ g (ball (0:ℂ) (1+ε)) := fun w hw=>(hder w hw).fun_div analyticAt_const h0
  have hg0 : ‖g 0‖=1 := by dsimp [g,D];rw [div_self h0,norm_one]
  have hgUpper : ∀ w∈closedBall (0:ℂ) (1+ε/2),‖g w‖≤M := by
    intro w hw
    dsimp [g]
    rw [norm_div]
    exact (div_le_iff₀ hDn).2 (hUpper w hw)
  have hgZero : ∀ w∈ball (0:ℂ) (1+ε),g w=0→w^m=1 ∧ deriv g w≠0 := by
    intro w hw hz
    have hz' : deriv f w=0 := (div_eq_zero_iff.1 hz).resolve_right h0
    have h := hZero w hw hz'
    have hdg := ((hder w hw).differentiableAt.hasDerivAt.div_const D).deriv
    exact ⟨h.1,by change deriv g w≠0;rw [hdg]; exact div_ne_zero h.2 h0⟩
  have hL := hLower g hg hg0 hgUpper hgZero k hk ζ hζ hξ
  change l/(k:ℝ)≤‖deriv f ζ/D‖ at hL
  rw [norm_div] at hL
  have hDLower := (le_div_iff₀ hDn).1 hL
  refine ⟨hDLower,?_⟩
  let E := deriv f ζ
  have hEn : 0<‖E‖ := lt_of_lt_of_le (by positivity : 0<l/(k:ℝ)*‖D‖) hDLower
  let r := δ/(k:ℝ)
  have hr : 0<r := div_pos hδ hkR
  have hrδ : r≤δ := div_le_self hδ.le hk1
  let U := ball ζ r
  have hsub : closedBall ζ r⊆closedBall (0:ℂ) (1+ε/4) := by
    intro w hw
    have Hw := norm_add_le (w-ζ) ζ
    rw [sub_add_cancel,hζ] at Hw
    exact mem_closedBall_zero_iff.2 (by linarith [mem_closedBall_iff_norm.1 hw])
  have hsub' : closedBall (0:ℂ) (1+ε/4)⊆ball (0:ℂ) (1+ε) := closedBall_subset_ball (by linarith)
  have hCauchy : ∀ w∈closedBall (0:ℂ) (1+ε/4),‖deriv (deriv f) w‖≤C*‖D‖ := by
    intro w hw
    have hB : ball w (ε/4)⊆closedBall (0:ℂ) (1+ε/2) := by
      intro v hv
      have H := norm_add_le (v-w) w
      rw [sub_add_cancel] at H
      exact mem_closedBall_zero_iff.2 (by linarith [mem_ball_iff_norm.1 hv,mem_closedBall_zero_iff.1 hw])
    have hB' : ball w (ε/4)⊆ball (0:ℂ) (1+ε) := hB.trans (closedBall_subset_ball (by linarith))
    have hMap : MapsTo (deriv f) (ball w (ε/4)) (closedBall (deriv f w) (2*M*‖D‖)) := by
      intro v hv
      have he := norm_sub_le (deriv f v) (deriv f w)
      have hw' : w∈closedBall (0:ℂ) (1+ε/2) := closedBall_subset_closedBall (by linarith) hw
      exact mem_closedBall_iff_norm.2 (by nlinarith [hUpper v (hB hv),hUpper w hw'])
    exact (Complex.norm_deriv_le_div_of_mapsTo_ball
      (hder.differentiableOn.mono hB') hMap (by positivity : 0<ε/4)).trans_eq (by dsimp [C];ring)
  have hClose : ∀ w∈closedBall ζ r,‖deriv f w-E‖≤‖E‖/2 := by
    intro w hw
    have hζC : ζ∈closedBall (0:ℂ) (1+ε/4) := mem_closedBall_zero_iff.2 (by rw [hζ];linarith)
    have hLip := (convex_closedBall (0:ℂ) (1+ε/4)).norm_image_sub_le_of_norm_deriv_le
      (fun v hv=>(hder v (hsub' hv)).differentiableAt) hCauchy hζC (hsub hw)
    have h1 := (mem_closedBall_iff_norm.1 hw)
    calc
      _≤C*‖D‖*‖w-ζ‖ := hLip
      _≤C*‖D‖*r := mul_le_mul_of_nonneg_left h1 (by positivity)
      _=(C*δ)/(k:ℝ)*‖D‖ := by dsimp [r];ring
      _≤(l/2)/(k:ℝ)*‖D‖ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hδC hkR.le) hDn.le
      _≤‖E‖/2 := by
        dsimp [E]
        convert div_le_div_of_nonneg_right hDLower (by norm_num : 0≤(2:ℝ)) using 1 <;> ring
  let L := fun w : ℂ=>f w-E*w
  have hLder : ∀ w∈closedBall ζ r,HasDerivAt L (deriv f w-E) w :=
    fun w hw=>(hf w (hsub' (hsub hw))).differentiableAt.hasDerivAt.sub
      (by simpa only [id_eq,mul_one] using (hasDerivAt_id w).const_mul E)
  have hLbound : ∀ w∈closedBall ζ r,‖deriv L w‖≤‖E‖/2 := by
    intro w hw
    rw [(hLder w hw).deriv]
    exact hClose w hw
  have hSecant : ∀ x∈closedBall ζ r,∀ y∈closedBall ζ r,
      ‖E‖/2*‖x-y‖≤‖f x-f y‖ := by
    intro x hx y hy
    have hEst := (convex_closedBall ζ r).norm_image_sub_le_of_norm_deriv_le
      (fun w hw=>(hLder w hw).differentiableAt) hLbound hy hx
    have hT : ‖E*(x-y)‖≤‖f x-f y‖+‖L x-L y‖ := by
      have ht := norm_sub_le (f x-f y) (L x-L y)
      convert ht using 2
      unfold L
      ring
    rw [norm_mul] at hT
    nlinarith
  have hInj : InjOn f U := by
    intro x hx y hy he
    have h := hSecant x (ball_subset_closedBall hx) y (ball_subset_closedBall hy)
    rw [he,sub_self,norm_zero] at h
    by_contra hn
    exact (not_le_of_gt (mul_pos (half_pos hEn) (norm_pos_iff.2 (sub_ne_zero.2 hn)))) h
  have hUA : AnalyticOnNhd ℂ f U := hf.mono (ball_subset_closedBall.trans (hsub.trans hsub'))
  let V := ball (f ζ) (δ*‖E‖/(4*k))
  have hVr : 0<δ*‖E‖/(4*(k:ℝ)) := by positivity
  have hVim : V⊆f '' U := by
    have hQuarter := KoebeQuarter.quarter' hr hUA.differentiableOn hInj
    convert hQuarter using 1
    unfold V r E
    congr 1
    ring
  let W := U∩f ⁻¹' V
  have hW : IsOpen W := hUA.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ball
  have hWIm : f '' W=V := by
    ext a
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact hw.2
    · intro ha
      obtain ⟨w,hw,he⟩ := hVim ha
      exact ⟨w,⟨hw,show f w∈V by rw [he];exact ha⟩,he⟩
  have hWsub : W⊆U := inter_subset_left
  have hWder : ∀ w∈W,deriv f w≠0 := fun w hw=>
    ProperExterior.deriv_ne_zero_of_injOn hW (hUA.differentiableOn.mono hWsub) (hInj.mono hWsub) hw
  obtain ⟨I,hI,hImap,hIleft,hIright⟩ := exists_global_analytic_inverse hW isOpen_ball
    (hUA.mono hWsub) hWder (hInj.mono hWsub) hWIm
  have hζW : ζ∈W := ⟨mem_ball_self hr,mem_ball_self hVr⟩
  have hIζ : I (f ζ)=ζ := hIleft hζW
  refine ⟨I,hI,hIζ,?_,(hW.eventually_mem hζW).mono hIleft⟩
  intro a ha
  have hIa := hImap ha
  have hRight := hIright ha
  have hS := hSecant (I a) (ball_subset_closedBall hIa.1) ζ (mem_closedBall_self hr.le)
  rw [hRight] at hS
  refine ⟨hRight,hIa.1,?_⟩
  exact (le_div_iff₀ hEn).2 (by nlinarith)

end GeneralMultibrot.UnboundedParentLocalInverse

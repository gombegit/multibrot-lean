/- Copyright (c) 2026 Kaarel Kurik and contributors. Apache-2.0.
Actual center arm length in degree d, via the all-degree d-fold inverse
return and the degree-free hyperbolic derivative sum. Source CenterArc,
with half-plane lifting and an arbitrary d-adic scale. -/
module
public import GeneralMultibrot.UnboundedActualBaseWireNet
public import GeneralMultibrot.UnboundedActualBasedReturn
public import GeneralMultibrot.UnboundedArcDerivativeSum

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ComplexConjugate ENNReal
open GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedArcDerivativeSum
open GeneralMultibrot.CenterPhaseDynamics
namespace GeneralMultibrot.UnboundedActualCenterArmLength
set_option maxHeartbeats 3000000

def arm (A:ℂ→ℂ) (s:ℝ):ℂ:=A (s:ℂ)

def vel (A:ℂ→ℂ) (s:ℝ):ℝ:=2*‖deriv (arm A) s‖/(1-‖arm A s‖^2)

lemma arm_deriv {A:ℂ→ℂ} (hA:DifferentiableOn ℂ A {z:ℂ|0<z.re}) {s:ℝ} (hs:0<s):
    HasDerivAt (arm A) (deriv A (s:ℂ)) s:=by
  exact (hA.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds
    (show (s:ℂ)∈{z:ℂ|0<z.re} by simpa))).hasDerivAt.comp_ofReal

lemma arm_lt {A:ℂ→ℂ} (hm:∀ y∈H,‖A y‖<1) {s:ℝ} (hs:0≤s):‖arm A s‖<1:=
  hm (s:ℂ) (by simpa [H])

lemma vel_cont {A:ℂ→ℂ} (hA:DifferentiableOn ℂ A {z:ℂ|0<z.re})
    (hm:∀ y∈H,‖A y‖<1):ContinuousOn (vel A) (Ioi 0):=by
  have hc:ContinuousOn (fun s:ℝ=>A (s:ℂ)) (Ioi 0):=hA.continuousOn.comp (by fun_prop)
    (fun s hs=>show 0<(s:ℂ).re by simpa using hs)
  have hder:ContinuousOn (fun s:ℝ=>deriv A (s:ℂ)) (Ioi 0):=
    (hA.deriv (isOpen_lt continuous_const continuous_re)).continuousOn.comp (by fun_prop)
      (fun s hs=>show 0<(s:ℂ).re by simpa using hs)
  have hd:ContinuousOn (deriv (arm A)) (Ioi 0):=hder.congr fun s hs=>(arm_deriv hA hs).deriv
  exact (hd.norm.const_mul 2).div (continuousOn_const.sub (hc.norm.pow 2))
    (fun s hs=>(Pick.pos (arm_lt hm (le_of_lt hs))).ne')

lemma vel_nonneg {A:ℂ→ℂ} (hm:∀ y∈H,‖A y‖<1) {s:ℝ} (hs:0≤s):0≤vel A s:=
  div_nonneg (by positivity) (Pick.pos (arm_lt hm hs)).le

/-- Schwarz–Pick in the actual entire right half-plane. -/
lemma vel_le {A:ℂ→ℂ} (hA:DifferentiableOn ℂ A {z:ℂ|0<z.re})
    (hm:∀ y∈H,‖A y‖<1) {s:ℝ} (hs:0<s):vel A s≤1/s:=by
  have hs':0<(s:ℂ).re:=by simpa
  have hpd:∀ z∈ball (0:ℂ) 1,0<(hp (s:ℂ) z).re:=fun z hz=>hp_re hs' (mem_ball1.mp hz)
  have hF:DifferentiableOn ℂ (fun z=>A (hp (s:ℂ) z)) (ball 0 1):=
    hA.comp (fun z hz=>(hasDerivAt_hp _ (mem_ball1.mp hz)).differentiableAt.differentiableWithinAt) hpd
  have hFm:∀ z:ℂ,‖z‖<1→‖A (hp (s:ℂ) z)‖≤1:=fun z hz=>(hm _ (hpd z (mem_ball1.mpr hz)).le).le
  have h := pick_deriv hF hFm (u:=0) (by simp)
  have hD:HasDerivAt (fun z=>A (hp (s:ℂ) z)) (deriv A (s:ℂ) * ((2*s:ℝ):ℂ)) 0:=by
    have ht:HasDerivAt (hp (s:ℂ)) ((2*s:ℝ):ℂ) 0:=by
      simpa using (hasDerivAt_hp (s:ℂ) (z:=0) (by simp))
    exact HasDerivAt.comp_of_eq (h₂:=A) (h:=hp (s:ℂ)) 0
      (hA.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds hs')).hasDerivAt
      ht (hp_zero _).symm
  rw [hD.deriv,hp_zero,norm_zero,zero_pow (by decide : (2:ℕ)≠0),sub_zero,mul_one,
    norm_mul,norm_real,Real.norm_of_nonneg (by positivity)] at h
  rw [vel,(arm_deriv hA hs).deriv,div_le_div_iff₀ (Pick.pos (arm_lt hm hs.le)) hs,one_mul]
  change _≤1-‖A (s:ℂ)‖^2
  nlinarith

lemma R_iter_arm {A R:ℂ→ℂ} {d:ℕ} (hd:0<d)
    (hR:∀ y∈H,R (A y)=A (y/(d:ℂ))) {s:ℝ} (hs:0<s) (j:ℕ):
    R^[j] (arm A s)=arm A (s/(d:ℝ)^j):=by
  induction j with
  | zero => simp [arm]
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,arm,arm,hR]
    · push_cast;rw [pow_succ];field_simp
    · simp only [H,Set.mem_setOf_eq,ofReal_re];positivity

lemma deriv_rel {g : ℂ → ℂ} {a b : ℝ → ℂ} {s c : ℝ} {a' b' : ℂ}
    (ha : HasDerivAt a a' s) (hg : DifferentiableAt ℂ g (a s))
    (hb : HasDerivAt b b' (s / c)) (h : ∀ᶠ t in 𝓝 s, g (a t) = b (t / c)) :
    deriv g (a s) * a' = (1 / c : ℝ) • b' := by
  have h1 : HasDerivAt (fun t : ℝ => b (t / c)) ((1 / c : ℝ) • b') s :=
    HasDerivAt.scomp s hb ((hasDerivAt_id s).div_const _)
  have h2 : HasDerivAt (fun t : ℝ => g (a t)) (deriv g (a s) * a') s :=
    HasDerivAt.comp (h₂ := g) (h := a) s hg.hasDerivAt ha
  exact h2.unique (h1.congr_of_eventuallyEq h)

lemma vel_iter {A R:ℂ→ℂ} {d:ℕ} (hd:0<d)
    (hA:DifferentiableOn ℂ A {z:ℂ|0<z.re}) (hm:∀ y∈H,‖A y‖<1)
    (hR:∀ y∈H,R (A y)=A (y/(d:ℂ))) {C₅ c k:ℝ} (hM:Map C₅ c k R)
    {s:ℝ} (hs:0<s) (j:ℕ):
    vel A (s/(d:ℝ)^j)*(1/(d:ℝ)^j)=HD R^[j] (arm A s)*vel A s:=by
  have hsj:0<s/(d:ℝ)^j:=by positivity
  have hu:=arm_lt hm hs.le
  have h3:=deriv_rel (arm_deriv hA hs).differentiableAt.hasDerivAt
    ((hM.iter_diff j).differentiableAt (isOpen_ball.mem_nhds (by simpa using hu))) (c:=(d:ℝ)^j)
    (arm_deriv hA hsj).differentiableAt.hasDerivAt (by
      filter_upwards [lt_mem_nhds hs] with t ht using R_iter_arm hd hR ht j)
  have h4:=congrArg norm h3
  rw [norm_smul,norm_mul,Real.norm_of_nonneg (by positivity)] at h4
  have h5:=(Pick.pos hu).ne'
  have h6:=(Pick.pos (arm_lt hm hsj.le)).ne'
  rw [vel,vel,HD,R_iter_arm hd hR hs]
  field_simp
  field_simp at h4
  linear_combination -h4

/-- Uniform d-adic radial length bound. All constants are fixed independently
of the number J of return-rescalings and of the satellite denominator k. -/
theorem arm_length {d:ℕ} (hd:2≤d) {C₅ c B:ℝ} (hc:0<c) (hc1:c≤1)
    (hC₅:1≤C₅) (hB:1≤B) (N:ℕ):
    ∃ K:ℝ,1≤K∧∀ (k:ℝ) (A R:ℂ→ℂ),
    DifferentiableOn ℂ A {z:ℂ|0<z.re} → (∀ y∈H,‖A y‖<1) →
    (∀ y∈H,R (A y)=A (y/(d:ℂ))) → Map C₅ c k R →
    (∀ s∈Icc (Real.log 2/(d:ℝ)) (Real.log 2),
      1/k≤1-‖R^[N] (arm A s)‖ ∧ 1-‖R^[N] (arm A s)‖≤B/k) →
    ∀ J:ℕ,∫ s in (Real.log 2/(d:ℝ)^J)..(Real.log 2),vel A s≤K*Real.log (10*k):=by
  obtain ⟨M,hM,h3⟩:=Map.sum_HD hc hc1 hC₅ hB
  have hd1:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
  have hd0:0<(d:ℝ):=by linarith
  have hdn:0<d:=by omega
  have hN0:(0:ℝ)≤N:=Nat.cast_nonneg _
  refine ⟨(M+N)*d,by nlinarith,?_⟩
  intro k A R hA hm hR hH hEntry J
  set s₀:=Real.log 2 with hs₀
  have hs0:0<s₀:=Real.log_pos (by norm_num)
  have hk0:=hH.k_pos
  have hk2:=hH.two_le
  have hlog:1≤Real.log (10*k):=by
    rw [Real.le_log_iff_exp_le (by positivity)];linarith [Real.exp_one_lt_d9]
  have hSL:s₀/(d:ℝ)≤s₀:=by apply div_le_self hs0.le hd1
  have hsum:∀ s∈Icc (s₀/(d:ℝ)) s₀, ∑ j ∈ Finset.range J, HD R^[j] (arm A s)≤(M+N)*Real.log (10*k):=by
    intro s hs
    have hs':0<s:=(div_pos hs0 hd0).trans_le hs.1
    have hu:=arm_lt hm hs'.le
    obtain ⟨h7,h8⟩:=hEntry s hs
    have h9:=h3 k R hH _ h7 h8 J
    have h10:∑ j ∈ Finset.range J,HD R^[j] (arm A s)≤
        N+∑ j ∈ Finset.range J,HD R^[j] (R^[N] (arm A s)):=by
      have h11:∑ j ∈ Finset.range J,HD R^[j] (arm A s)≤∑ j ∈ Finset.range (N+J),HD R^[j] (arm A s):=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j _ _=>hH.HD_nonneg j hu
      rw [Finset.sum_range_add] at h11
      have h12:∑ j ∈ Finset.range N,HD R^[j] (arm A s)≤N:=by
        calc _≤∑ _j∈Finset.range N,(1:ℝ):=Finset.sum_le_sum fun j _=>hH.HD_le_one j hu
             _=N:=by simp
      have h13:∑ j∈Finset.range J, HD R^[N+j] (arm A s)≤
          ∑ j∈Finset.range J,HD R^[j] (R^[N] (arm A s)):=Finset.sum_le_sum fun j _=>by
        rw [add_comm,hH.HD_add j N hu]
        exact mul_le_of_le_one_right (hH.HD_nonneg j (hH.iter_maps N hu)) (hH.HD_le_one N hu)
      linarith
    nlinarith
  have hint:∀ a b:ℝ,0<a→0<b→IntervalIntegrable (vel A) volume a b:=fun a b ha hb=>by
    have h4:uIcc a b⊆Ioi 0:=fun x hx=>mem_Ioi.2 ((lt_min ha hb).trans_le hx.1)
    exact ((vel_cont hA hm).mono h4).intervalIntegrable
  have hpieces:∀ J:ℕ,∫ s in (s₀/(d:ℝ)^J)..s₀,vel A s=
      ∑ j∈Finset.range J,∫ s in (s₀/(d:ℝ))..s₀, HD R^[j] (arm A s)*vel A s:=by
    intro J
    induction J with
    | zero=>simp
    | succ J ih=>
      rw [Finset.sum_range_succ,←ih,add_comm (∫ s in (s₀/(d:ℝ)^J)..s₀,vel A s),
        ←intervalIntegral.integral_add_adjacent_intervals
          (hint (s₀/(d:ℝ)^(J+1)) (s₀/(d:ℝ)^J) (by positivity) (by positivity))
          (hint _ _ (by positivity) hs0)]
      congr 1
      have h4:=intervalIntegral.integral_comp_div (f:=vel A) (a:=s₀/(d:ℝ)) (b:=s₀) (c:=(d:ℝ)^J) (by positivity)
      have e:s₀/(d:ℝ)/(d:ℝ)^J=s₀/(d:ℝ)^(J+1):=by rw [pow_succ'];field_simp
      rw [e,smul_eq_mul] at h4
      have h5:∫ s in (s₀/(d:ℝ))..s₀,HD R^[J] (arm A s)*vel A s=
          ∫ s in (s₀/(d:ℝ))..s₀,vel A (s/(d:ℝ)^J)*(1/(d:ℝ)^J):=by
        refine intervalIntegral.integral_congr fun s hs=>?_
        rw [uIcc_of_le hSL] at hs
        exact (vel_iter hdn hA hm hR hH ((div_pos hs0 hd0).trans_le hs.1) J).symm
      rw [h5,intervalIntegral.integral_mul_const,h4]
      field_simp
  rw [hpieces]
  have hHD:∀ j:ℕ,ContinuousOn (fun s=>HD R^[j] (arm A s)*vel A s) (Ioi 0):=fun j=>by
    have h4:ContinuousOn (fun s:ℝ=>vel A (s/(d:ℝ)^j)*(1/(d:ℝ)^j)) (Ioi 0):=
      ((vel_cont hA hm).comp (by fun_prop) fun s hs=>by
        have :(0:ℝ)<s:=hs
        exact mem_Ioi.2 (by positivity)).mul continuousOn_const
    exact h4.congr fun s hs=>(vel_iter hdn hA hm hR hH hs j).symm
  have hsubs:uIcc (s₀/(d:ℝ)) s₀⊆Ioi 0:=fun s hs=>by
    rw [uIcc_of_le hSL] at hs; exact mem_Ioi.2 ((div_pos hs0 hd0).trans_le hs.1)
  rw [←intervalIntegral.integral_finsetSum fun j _=>((hHD j).mono hsubs).intervalIntegrable]
  have hbound:∀ s∈Icc (s₀/(d:ℝ)) s₀,∑ j∈Finset.range J,HD R^[j] (arm A s)*vel A s≤
      (M+N)*Real.log (10*k)*(d/s₀):=fun s hs=>by
    have hs':0<s:=(div_pos hs0 hd0).trans_le hs.1
    rw [←Finset.sum_mul]
    refine mul_le_mul (hsum s hs) ((vel_le hA hm hs').trans ?_) (vel_nonneg hm hs'.le) (by positivity)
    rw [div_le_div_iff₀ hs' hs0,one_mul]
    have hSL := (div_le_iff₀ hd0).mp hs.1
    nlinarith
  have h4:=intervalIntegral.integral_mono_on (μ:=volume) hSL
    ((continuousOn_finsetSum _ fun j _=>(hHD j).mono hsubs).intervalIntegrable)
    (intervalIntegrable_const (c:=(M+N)*Real.log (10*k)*(d/s₀))) hbound
  refine h4.trans ?_
  rw [intervalIntegral.integral_const,smul_eq_mul]
  have hΔ:s₀-s₀/(d:ℝ)≤s₀:=sub_le_self _ (by positivity)
  calc (s₀-s₀/(d:ℝ))*((M+N)*Real.log (10*k)*(d/s₀))
      ≤s₀*((M+N)*Real.log (10*k)*(d/s₀)):=mul_le_mul_of_nonneg_right hΔ (by positivity)
    _=(M+N)*d*Real.log (10*k):=by field_simp

/-- Actual center arm estimate, with actual physical charts and universal
cover. Only quantitative entry and return controls remain hypotheses. -/
theorem actual_center_arm_length {d:ℕ} (hd:2≤d) {C₅ c B:ℝ} (hc:0<c) (hc1:c≤1)
    (hC₅:1≤C₅) (hB:1≤B) (N:ℕ):
    ∃ K:ℝ,1≤K∧∀ {p:ℕ} {a:ℂ} (G:MarkedPhaseFamily d p a) {j:ℕ} (hj:j<p)
      {Q A R:ℂ→ℂ} (hQ:Univ (centerMarks d a)ᶜ Q)
      (hAc:ContinuousOn A H) (hAm:∀ y∈H,‖A y‖<1)
      (hAe:∀ y∈H,Q (A y)=G.H j (exp (-y))) {k:ℝ},
      (∀ y∈H,R (A y)=A (y/(d:ℂ))) → Map C₅ c k R →
      (∀ s∈Icc (Real.log 2/(d:ℝ)) (Real.log 2),
        1/k≤1-‖R^[N] (arm A s)‖ ∧ 1-‖R^[N] (arm A s)‖≤B/k) →
      ∀ J:ℕ,∫ s in (Real.log 2/(d:ℝ)^J)..(Real.log 2),vel A s≤K*Real.log (10*k):=by
  obtain ⟨K,hK,hL⟩:=arm_length hd hc hc1 hC₅ hB N
  refine ⟨K,hK,?_⟩
  intro p a G j hj Q A R hQ hAc hAm hAe k hR hM hEntry
  exact hL _ _ _ (UnboundedActualBaseWireNet.base_wire_lift_holo G hj hQ hAc hAm hAe)
    hAm hR hM hEntry

end GeneralMultibrot.UnboundedActualCenterArmLength

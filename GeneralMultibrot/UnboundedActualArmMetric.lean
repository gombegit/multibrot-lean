/- Copyright (c) 2026 Kaarel Kurik and contributors. Apache-2.0.
Actual d-adic radial length to geometric distance and finite wire net. -/
module
public import GeneralMultibrot.UnboundedActualCenterArmLength

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ComplexConjugate ENNReal
open GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedActualCenterArmLength
open GeneralMultibrot.UnboundedActualBaseWireNet
open GeneralMultibrot.CenterPhaseDynamics
namespace GeneralMultibrot.UnboundedActualArmMetric
set_option maxHeartbeats 2000000

lemma arm_lt_pos {A:ℂ→ℂ} (hm:∀ y∈H,‖A y‖<1) {s:ℝ} (hs:0<s):‖arm A s‖<1:=arm_lt hm hs.le

lemma vel_int {A:ℂ→ℂ} (hA:DifferentiableOn ℂ A {z:ℂ|0<z.re})
    (hm:∀ y∈H,‖A y‖<1) {a b:ℝ} (ha:0<a) (hab:a≤b):
    IntervalIntegrable (vel A) volume a b:=by
  have h4:uIcc a b⊆Ioi 0:=by rw [uIcc_of_le hab];exact fun x hx=>ha.trans_le hx.1
  exact ((vel_cont hA hm).mono h4).intervalIntegrable

lemma along_arm {A:ℂ→ℂ} (hA:DifferentiableOn ℂ A {z:ℂ|0<z.re})
    (hm:∀ y∈H,‖A y‖<1) {Φ Φ' : ℂ → ℂ} {c a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hΦ : ∀ t ∈ Icc a b, HasDerivAt Φ (Φ' (arm A t)) (arm A t))
    (hb : ∀ t ∈ Icc a b, ‖Φ' (arm A t)‖ ≤ c * (2 / (1 - ‖arm A t‖ ^ 2))) :
    ‖Φ (arm A b) - Φ (arm A a)‖ ≤ c * ∫ t in a..b, vel A t := by
  have hd : ∀ t ∈ Icc a b, HasDerivAt (fun t => Φ (arm A t) - Φ (arm A a)) (Φ' (arm A t) * deriv (arm A) t) t := fun t ht =>
    ((hΦ t ht).comp t (arm_deriv hA (ha.trans_le ht.1)).differentiableAt.hasDerivAt).sub_const _
  have hI : ∀ t ∈ Icc a b, HasDerivAt (fun x => c * ∫ t in a..x, vel A t) (c * vel A t) t := fun t ht => by
    have ht0 : 0 < t := ha.trans_le ht.1
    refine (intervalIntegral.integral_hasDerivAt_right (vel_int hA hm ha ht.1) ?_ ((vel_cont hA hm).continuousAt (Ioi_mem_nhds ht0))).const_mul c
    exact ((vel_cont hA hm).stronglyMeasurableAtFilter isOpen_Ioi t ht0)
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun t => Φ (arm A t) - Φ (arm A a)) (a := a) (b := b)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp) (fun t ht => (hI t ht).continuousAt.continuousWithinAt) (fun t ht => (hI t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => by
      have h1 := hb t (Ico_subset_Icc_self ht)
      rw [norm_mul]
      calc _ ≤ c * (2 / (1 - ‖arm A t‖ ^ 2)) * ‖deriv (arm A) t‖ := by gcongr
        _ = _ := by rw [vel]; ring) (right_mem_Icc.2 hab)

/-- Schwarz–Pick for the derivative, at any point -/
lemma norm_deriv_pick {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) (hm : MapsTo F (ball 0 1) (ball 0 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖deriv F z‖ / (1 - ‖F z‖ ^ 2) ≤ 1 / (1 - ‖z‖ ^ 2) := by
  have h1 := norm_deriv_le_pick (F := fun x => F (mob z x)) (hF.comp (differentiableOn_mob hz) (mapsTo_mob hz)) (hm.comp (mapsTo_mob hz))
  have h2 : HasDerivAt (fun x => F (mob z x)) (deriv F z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) 0 :=
    HasDerivAt.comp_of_eq (h₂ := F) (h := mob z) 0 (hF.differentiableAt (isOpen_ball.mem_nhds (mem_ball1.2 hz))).hasDerivAt (hasDerivAt_mob z)
      (mob_zero z).symm
  have hp := Pick.pos hz
  rw [h2.deriv, norm_mul, norm_real, Real.norm_of_nonneg hp.le, mob_zero] at h1
  have hp' := Pick.pos (mem_ball1.1 (hm (mem_ball1.2 hz)))
  rw [div_le_div_iff₀ hp' hp, one_mul]; exact h1

/-- the distance is at most the length of the arm -/
lemma dd_arm {A:ℂ→ℂ} (hA:DifferentiableOn ℂ A {z:ℂ|0<z.re})
    (hm:∀ y∈H,‖A y‖<1) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : dd (arm A a) (arm A b) ≤ ∫ t in a..b, vel A t := by
  set p := arm A a with hp
  have hp1 : ‖p‖ < 1 := arm_lt_pos hm ha
  have hnp : ‖-p‖ < 1 := by simpa using hp1
  set q := mob (-p) (arm A b) with hq
  have hq1 : ‖q‖ < 1 := mob_neg_lt hp1 (arm_lt_pos hm (ha.trans_le hab))
  obtain ⟨ζ, hζ, hζq⟩ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ζ * q = ‖q‖ := by
    by_cases h0 : q = 0
    · exact ⟨1, by simp, by simp [h0]⟩
    · refine ⟨conj q / ‖q‖, ?_, ?_⟩
      · rw [norm_div, RCLike.norm_conj, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
      · have hn : (‖q‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
        rw [div_mul_eq_mul_div, conj_mul', div_eq_iff hn]; ring
  -- the hyperbolic coordinate along the diameter
  set m : ℂ → ℂ := fun z => ζ * mob (-p) z with hmdef
  have hmn : ∀ z : ℂ, ‖z‖ < 1 → ‖m z‖ < 1 := fun z hz => by rw [hmdef]; simp only; rw [norm_mul, hζ, one_mul]; exact norm_mob_lt hnp hz
  have hmd : DifferentiableOn ℂ m (ball 0 1) := (differentiableOn_mob hnp).const_mul ζ
  have hs : ∀ z : ℂ, ‖z‖ < 1 → 1 + z ∈ slitPlane ∧ 1 - z ∈ slitPlane := fun z hz => by
    have h1 := (abs_le.1 (abs_re_le_norm z))
    exact ⟨Or.inl (by rw [add_re, one_re]; linarith), Or.inl (by rw [sub_re, one_re]; linarith)⟩
  set ψ : ℂ → ℂ := fun z => log (1 + z) - log (1 - z) with hψ
  have hψd : ∀ z : ℂ, ‖z‖ < 1 → HasDerivAt ψ (2 / (1 - z ^ 2)) z := fun z hz => by
    obtain ⟨h1, h2⟩ := hs z hz
    have h3 := ((hasDerivAt_id' z).const_add 1).clog h1
    have h4 := ((hasDerivAt_id' z).const_sub 1).clog h2
    refine (h3.sub h4).congr_deriv ?_
    have k1 := slitPlane_ne_zero h1
    have k2 := slitPlane_ne_zero h2
    have k3 : 1 - z ^ 2 ≠ 0 := by rw [show 1 - z ^ 2 = (1 + z) * (1 - z) by ring]; exact mul_ne_zero k1 k2
    field_simp; ring
  have hmain := along_arm hA hm (Φ := fun z => ψ (m z)) (Φ' := fun z => 2 / (1 - m z ^ 2) * deriv m z) (c := 1) ha hab
    (fun t ht => by
      have hz := arm_lt_pos hm (ha.trans_le ht.1)
      exact HasDerivAt.comp (h₂ := ψ) _ (hψd _ (hmn _ hz)) (hmd.differentiableAt (isOpen_ball.mem_nhds (mem_ball1.2 hz))).hasDerivAt)
    (fun t ht => by
      set z := arm A t
      have hz : ‖z‖ < 1 := arm_lt_pos hm (ha.trans_le ht.1)
      have h1 := norm_deriv_pick hmd (fun x hx => mem_ball1.2 (hmn x (mem_ball1.1 hx))) hz
      have h2 := Pick.pos (hmn z hz)
      have h3 : 1 - ‖m z‖ ^ 2 ≤ ‖1 - m z ^ 2‖ := by
        have := norm_sub_norm_le 1 (m z ^ 2); rwa [norm_one, norm_pow] at this
      rw [norm_mul, norm_div, Complex.norm_two, one_mul]
      calc 2 / ‖1 - m z ^ 2‖ * ‖deriv m z‖ ≤ 2 / (1 - ‖m z‖ ^ 2) * ‖deriv m z‖ := by gcongr
        _ = 2 * (‖deriv m z‖ / (1 - ‖m z‖ ^ 2)) := by ring
        _ ≤ 2 * (1 / (1 - ‖z‖ ^ 2)) := by gcongr
        _ = _ := by ring)
  have e1 : m (arm A b) = ‖q‖ := hζq
  have e2 : m p = 0 := by simp [hmdef, mob]
  have hq0 := norm_nonneg q
  have e3 : ψ (‖q‖ : ℂ) - ψ 0 = ((dd p (arm A b) : ℝ) : ℂ) := by
    rw [dd, pd_eq, ← hq, Real.log_div (by linarith) (by linarith)]
    simp only [hψ, add_zero, sub_zero, log_one]
    push_cast
    rw [← ofReal_one, ← ofReal_add, ← ofReal_sub, ofReal_log (by linarith), ofReal_log (by linarith)]
  simp only [e1, ← hp, e2, e3, one_mul, norm_real] at hmain
  exact (le_abs_self _).trans hmain


/-- A uniform finite dyadic length bound controls the total initial
wire segment, including the basepoint. No singular integral at 0 is assumed. -/
theorem actual_cumulative_arm_metric {d:ℕ} (hd:2≤d) {A:ℂ→ℂ}
    (hA:DifferentiableOn ℂ A {z:ℂ|0<z.re})
    (hAc:ContinuousOn A H) (hm:∀ y∈H,‖A y‖<1) {L:ℝ} (hL:0≤L)
    (hLength:∀ J:ℕ,∫ s in (Real.log 2/(d:ℝ)^J)..Real.log 2,vel A s≤L):
    ∃ V:ℝ→ℝ,(∀ t∈Icc (0:ℝ) (Real.log 2),0≤V t∧V t≤L) ∧
      ∀ s∈Icc (0:ℝ) (Real.log 2),∀ t∈Icc (0:ℝ) (Real.log 2),
        dd (arm A s) (arm A t)≤|V s-V t|:=by
  set T:=Real.log 2
  have hT:0<T:=Real.log_pos (by norm_num)
  have hd1:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  let W:ℝ→ℝ:=fun t=>L-(∫ s in t..T,vel A s)
  have hW:∀ t∈Ioc (0:ℝ) T,0≤W t∧W t≤L:=by
    intro t ht
    have ht0:0<t:=ht.1
    have hN: ∃ J:ℕ,T/t≤(d:ℝ)^J:=
      ((tendsto_pow_atTop_atTop_of_one_lt hd1).eventually_ge_atTop (T/t)).exists
    obtain ⟨J,hJ⟩:=hN
    have hD:0<(d:ℝ)^J:=by positivity
    have hb:T/(d:ℝ)^J≤t:=by
      rw [div_le_iff₀ hD];rw [div_le_iff₀ ht0] at hJ;nlinarith
    have ha:0<T/(d:ℝ)^J:=by positivity
    have h1:=intervalIntegral.integral_nonneg (μ:=volume) ht.2 (fun x hx=>vel_nonneg hm (ht0.le.trans hx.1))
    have h2:=intervalIntegral.integral_nonneg (μ:=volume) hb (fun x hx=>vel_nonneg hm (ha.le.trans hx.1))
    have he:=intervalIntegral.integral_add_adjacent_intervals
      (vel_int hA hm ha hb) (vel_int hA hm ht0 ht.2)
    have h3:=hLength J
    exact ⟨by dsimp [W];linarith,by dsimp [W];linarith⟩
  have hWe:∀ s∈Ioc (0:ℝ) T,∀ t∈Ioc (0:ℝ) T,s≤t→
      W t-W s=∫ x in s..t,vel A x:=by
    intro s hs t ht hst
    have he:=intervalIntegral.integral_add_adjacent_intervals
      (vel_int hA hm hs.1 hst) (vel_int hA hm ht.1 ht.2)
    dsimp [W];linarith
  let B:=W '' Ioc (0:ℝ) T
  have hBne:B.Nonempty:=⟨W T,T,⟨hT,le_rfl⟩,rfl⟩
  have hB0:BddBelow B:=⟨0,by rintro _ ⟨t,ht,rfl⟩; exact (hW t ht).1⟩
  have hb0:0≤sInf B:=le_csInf hBne (by rintro _ ⟨t,ht,rfl⟩; exact (hW t ht).1)
  have hbL:sInf B≤L:=(csInf_le hB0 (show W T∈B from ⟨T,⟨hT,le_rfl⟩,rfl⟩)).trans (hW T ⟨hT,le_rfl⟩).2
  let V:ℝ→ℝ:=fun t=>if 0<t then W t else sInf B
  have hV:∀ t∈Icc (0:ℝ) T,0≤V t∧V t≤L:=by
    intro t ht;by_cases h:0<t
    · simpa [V,h] using hW t ⟨h,ht.2⟩
    · simp [V,h,hb0,hbL]
  have hDist:∀ s∈Icc (0:ℝ) T,∀ t∈Icc (0:ℝ) T,s≤t→dd (arm A s) (arm A t)≤V t-V s:=by
    intro s hs t ht hst
    by_cases hs0:0<s
    · have ht0:=hs0.trans_le hst
      simp only [V,if_pos hs0,if_pos ht0]
      rw [hWe s ⟨hs0,hs.2⟩ t ⟨ht0,ht.2⟩ hst]
      exact dd_arm hA hm hs0 hst
    · have hse:s=0:=le_antisymm (le_of_not_gt hs0) hs.1
      subst s
      by_cases ht0:0<t
      · have alm:∀ᶠ u:ℝ in 𝓝[>]0,u∈Ioc 0 t:=Ioc_mem_nhdsGT ht0
        have hA0:Tendsto (arm A) (𝓝[>]0) (𝓝 (arm A 0)):=by
          have hcc:ContinuousOn (arm A) (Ici 0):=hAc.comp (by fun_prop)
            (fun x hx=>show 0≤(x:ℂ).re by simpa using hx)
          exact (hcc 0 (by simp)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
        have hdd:ContinuousOn (fun x:ℂ=>dd x (arm A t)) (ball 0 1):=
          dd_continuousOn.comp (f:=fun x:ℂ=>(x,arm A t)) (continuous_id.prodMk continuous_const).continuousOn (fun x hx=>⟨hx,mem_ball1.mpr (arm_lt hm ht.1)⟩)
        have hlim: Tendsto (fun u:ℝ=>dd (arm A u) (arm A t)) (𝓝[>]0)
            (𝓝 (dd (arm A 0) (arm A t))):=
          (hdd.continuousAt (isOpen_ball.mem_nhds (mem_ball1.mpr (arm_lt hm le_rfl)))).tendsto.comp hA0
        apply le_of_tendsto hlim
        filter_upwards [alm] with u hu
        have huT:u∈Ioc (0:ℝ) T:=⟨hu.1,hu.2.trans ht.2⟩
        have hBu:sInf B≤W u:=csInf_le hB0 ⟨u,huT,rfl⟩
        simp only [V,if_pos ht0,lt_self_iff_false,if_false]
        have hE:=hWe u huT t ⟨ht0,ht.2⟩ hu.2
        exact (dd_arm hA hm hu.1 hu.2).trans (by linarith)
      · have ht':t=0:=le_antisymm (le_of_not_gt ht0) ht.1
        subst t;simp [dd_self]
  refine ⟨V,hV,?_⟩
  intro s hs t ht
  rcases le_total s t with h|h
  · exact (hDist s hs t ht h).trans (by rw [abs_sub_comm];exact le_abs_self _)
  · rw [dd_comm]
    exact (hDist t ht s hs h).trans (le_abs_self _)

/-- The true center wire has a net with logarithmically many points
once the actual uniform radial differential estimate is given. -/
theorem actual_center_wire_net_of_dyadic_length {d p:ℕ} (hd:2≤d) {a:ℂ}
    (G:MarkedPhaseFamily d p a) {j:ℕ} (hj:j<p) {Q A:ℂ→ℂ}
    (hQ:Univ (centerMarks d a)ᶜ Q) (hAc:ContinuousOn A H)
    (hm:∀ y∈H,‖A y‖<1) (hAe:∀ y∈H,Q (A y)=G.H j (exp (-y)))
    {L:ℝ} (hL:0≤L)
    (hLength:∀ J:ℕ,∫ s in (Real.log 2/(d:ℝ)^J)..Real.log 2,vel A s≤L):
    ∃ Ns:Finset ℂ,(Ns:Set ℂ)⊆wire ∧ (Ns.card:ℝ)≤L+15 ∧
      ∀ y∈wire,∃ y'∈Ns,dd (A y) (A y')≤1:=by
  obtain ⟨V,hV,hVar⟩:=actual_cumulative_arm_metric hd
    (base_wire_lift_holo G hj hQ hAc hm hAe) hAc hm hL hLength
  exact actual_base_wire_net G hj hQ hAc hm hAe hL hV hVar

end GeneralMultibrot.UnboundedActualArmMetric

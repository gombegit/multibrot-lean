module

public import GeneralMultibrot.ActualDynamicalBoettcher
public import GeneralMultibrot.ParameterRaysCore

noncomputable section

@[expose] public section

/-! # Actual exterior parameter chart, normalized at infinity

The canonical actual global dynamical chart agrees with the concrete
near-infinity series along a sufficiently large exterior radial ray.
This discharges the normalization and exterior injectivity hypotheses of
the already proved proper parameter chart theorem, giving the actual
parameter-ray interface and connectedness of M_d.
-/

open Set Filter Topology Metric Function
open GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.BoettcherNearInfinity
open GeneralMultibrot.BoettcherLocalExtension
open GeneralMultibrot.BoettcherUniformFamily
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.PowerCovering

namespace GeneralMultibrot.ActualParameterBoettcher

/-- At each fixed parameter, the actual global chart agrees with the
concrete germ on every sufficiently high Green-potential point. -/
theorem exists_high_agreement (d : ℕ) (hd : 2 ≤ d) (c : ℂ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ z : ℂ, S < greenPotential d c z →
      globalPhi d hd c z = boettcherPhi d c z := by
  obtain ⟨P,hP,hc,S₀,hS₀,houter⟩ := uniformOuterCharts_actual d hd c
  let S := max S₀ (greenPotential d c 0 + 1)
  have hs0 : S₀ ≤ S := le_max_left _ _
  have hs : 0 ≤ S := hS₀.trans hs0
  have hcs : greenPotential d c 0 < S :=
    (lt_add_of_pos_right _ one_pos).trans_le (le_max_right _ _)
  obtain ⟨χ,C⟩ := houter S hs0
  have hp0 : Continuous (fun a : ℂ => (a,(0:ℂ))) := continuous_id.prodMk continuous_const
  have hG0 : Continuous (fun a : ℂ => greenPotential d a 0) := by
    change Continuous ((fun p : ℂ × ℂ => greenPotential d p.1 p.2) ∘ (fun a : ℂ => (a,(0:ℂ))))
    exact (continuous_greenPotential d hd).comp hp0
  let Q := P ∩ {p : ℂ | greenPotential d p 0 < S}
  have hQ : IsOpen Q := hP.inter (isOpen_lt hG0 continuous_const)
  have hcQ : c ∈ Q := ⟨hc,hcs⟩
  let L : LocalChart d (fun p => boettcherPhi d p.1 p.2) :=
    ⟨Q,hQ,S,hs,fun c hc => hc.2,S,(fun p=>boettcherPhi d p.1 p.2),χ,
      C.restrict (fun c hc => hc.1), fun _ _ => rfl⟩
  exact ⟨S,hs,fun z hz => globalPhi_agrees_localChart d hd L (show (c,z) ∈ greenDomain d Q S from
    ⟨hcQ,hz⟩)⟩

/-- The actual global Böttcher coordinate intertwines every iterate. -/
theorem globalPhi_iterate (d : ℕ) (hd : 2 ≤ d) {c z : ℂ}
    (hz : greenPotential d c 0 < greenPotential d c z) (n : ℕ) :
    globalPhi d hd c ((criticalIter d c)^[n] z) = globalPhi d hd c z ^ (d ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hGn : greenPotential d c 0 < greenPotential d c ((criticalIter d c)^[n] z) := by
      rw [greenPotential_iterate d hd]
      exact hz.trans_le (le_mul_of_one_le_left
        ((greenPotential_nonneg d hd c 0).trans hz.le)
        (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ d))))
    rw [Function.iterate_succ_apply']
    have h := (globalChart d hd).conjugacy (c,(criticalIter d c)^[n] z) hGn
    change globalPhi d hd c (criticalIter d c ((criticalIter d c)^[n] z)) = _
    rw [h, ih, pow_succ, pow_mul]

/-- The concrete near-infinity series also intertwines every actual
iterate on the outer region. -/
theorem germPhi_iterate (d : ℕ) (hd : 2 ≤ d) {c z : ℂ}
    (hz : outerRegion c z) (n : ℕ) :
    boettcherPhi d c ((criticalIter d c)^[n] z) = boettcherPhi d c z ^ (d ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',boettcherPhi_step d hd (outerRegion_iterate d hd hz n),
      ih,pow_succ,pow_mul]

/-- For a large parameter, every point at least as far from 0 as c
already lies strictly above the critical-point potential.
The quantitative near-infinity log correction is essential here. -/
theorem outerDomain_of_large_norm {d : ℕ} (hd : 2 ≤ d) {c z : ℂ}
    (hc : max 10 (Real.exp 1) < ‖c‖) (hz : ‖c‖ ≤ ‖z‖) :
    greenPotential d c 0 < greenPotential d c z := by
  have hc10 := (le_max_left (10 : ℝ) (Real.exp 1)).trans_lt hc
  have hcpos : 0 < ‖c‖ := by linarith
  have hzpos := hcpos.trans_le hz
  have hclog : 1 < Real.log ‖c‖ :=
    (Real.lt_log_iff_exp_lt hcpos).mpr ((le_max_right 10 (Real.exp 1)).trans_lt hc)
  have houterc : outerRegion c c := ⟨by linarith,le_rfl⟩
  have houterz : outerRegion c z := ⟨by linarith, hz⟩
  let ε : ℝ := (3/2 : ℝ) / ‖c‖
  have hε : ε < (3/20 : ℝ) := (div_lt_iff₀ hcpos).mpr (by linarith)
  have hczlog : Real.log ‖c‖ ≤ Real.log ‖z‖ := Real.log_le_log hcpos hz
  have hzc : ‖boettcherLog d c z‖ ≤ ε :=
    (norm_boettcherLog_le_radius d hd houterz).trans
      (div_le_div_of_nonneg_left (by norm_num) hcpos hz)
  have hreZ : -ε ≤ (boettcherLog d c z).re :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans hzc)).1
  have hreC : (boettcherLog d c c).re ≤ ε :=
    (Complex.re_le_norm _).trans (norm_boettcherLog_le_radius d hd houterc)
  have hlow : Real.log ‖c‖ - ε ≤ greenPotential d c z := by
    rw [greenPotential_eq_boettcherLog d hd houterz,logPlus,max_eq_right (by linarith)]
    linarith
  have hhigh : (d : ℝ) * greenPotential d c 0 ≤ Real.log ‖c‖ + ε := by
    have h := greenPotential_step d hd c 0
    rw [PolynomialCovering.criticalIter_zero (by omega : 0 < d),
      greenPotential_eq_boettcherLog d hd houterc,logPlus,max_eq_right (by linarith)] at h
    linarith
  have htwo : 2 * greenPotential d c 0 ≤ (d : ℝ) * greenPotential d c 0 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (greenPotential_nonneg d hd c 0)
  linarith

/-- The actual global chart agrees with the concrete germ on sufficiently
large exterior rays, including at z=c. The comparison is via a common
iterate power identity and uniqueness of roots along the whole radial
ray, not an arbitrary choice of a root at the endpoint. -/
theorem globalPhi_eq_germ_of_large {d : ℕ} (hd : 2 ≤ d) {c z : ℂ}
    (hc : max 10 (Real.exp 1) < ‖c‖) (hz : ‖c‖ ≤ ‖z‖) :
    globalPhi d hd c z = boettcherPhi d c z := by
  let A : Set ℝ := Ici 1
  let w : ℝ → ℂ := fun t => (t : ℂ) * z
  have hc10 : 10 < ‖c‖ := (le_max_left _ _).trans_lt hc
  have hzn : 0 < ‖z‖ := by linarith
  have hcM : c ∉ multibrotSet d := fun h =>
    (not_lt_of_ge (mem_closedBall_zero_iff.mp (multibrotSet_subset_closedBall hd h))) (by linarith)
  have hG0 := greenPotential_pos_of_not_mem hd hcM
  have hw_norm : ∀ t ∈ A, ‖w t‖ = t * ‖z‖ := by
    intro t ht
    change ‖(t : ℂ) * z‖ = t * ‖z‖
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans ht)]
  have hw_large : ∀ t ∈ A, ‖c‖ ≤ ‖w t‖ := fun t ht => by
    rw [hw_norm t ht]
    exact hz.trans (le_mul_of_one_le_left (norm_nonneg _) ht)
  have houter : ∀ t ∈ A, outerRegion c (w t) := fun t ht =>
    ⟨(by linarith [hw_large t ht]),hw_large t ht⟩
  have hDom : ∀ t ∈ A, (c,w t) ∈ dynamicalDomain d :=
    fun t ht => outerDomain_of_large_norm hd hc (hw_large t ht)
  obtain ⟨S,hS,hagree⟩ := exists_high_agreement d hd c
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  obtain ⟨n,hn⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hd1).eventually_gt_atTop
      (S / greenPotential d c 0)).exists
  have hn' := (div_lt_iff₀ hG0).mp hn
  have hHigh : ∀ t ∈ A, S < greenPotential d c ((criticalIter d c)^[n] (w t)) := by
    intro t ht
    rw [greenPotential_iterate d hd]
    exact hn'.trans_le (mul_le_mul_of_nonneg_left (hDom t ht).le (pow_nonneg (by positivity) _))
  have hpow : ∀ t ∈ A, globalPhi d hd c (w t) ^ (d ^ n) =
      boettcherPhi d c (w t) ^ (d ^ n) := by
    intro t ht
    rw [← globalPhi_iterate d hd (hDom t ht), ← germPhi_iterate d hd (houter t ht)]
    exact hagree _ (hHigh t ht)
  -- Choose one point sufficiently far out on the same ray to fix the
  -- normalized root. Its potential is above the high chart's cutoff.
  let C := Real.log (1 + ‖c‖)
  let T := max 1 (Real.exp (S+C+1) / ‖z‖) + 1
  have hT : T ∈ A := by
    change 1 ≤ max 1 (Real.exp (S+C+1) / ‖z‖) + 1
    linarith [le_max_left (1:ℝ) (Real.exp (S+C+1)/‖z‖)]
  have hTnorm : Real.exp (S+C+1) < ‖w T‖ := by
    rw [hw_norm T hT]
    have h : Real.exp (S+C+1) / ‖z‖ < T := by dsimp [T]; linarith [le_max_right (1:ℝ) (Real.exp (S+C+1)/‖z‖)]
    exact (div_lt_iff₀ hzn).mp h
  have hTpos : 0 < ‖w T‖ := lt_trans (Real.exp_pos _) hTnorm
  have hlogT : S+C+1 < Real.log ‖w T‖ := (Real.lt_log_iff_exp_lt hTpos).mpr hTnorm
  have hlogPlus : Real.log ‖w T‖ ≤ logPlus (w T) :=
    Real.log_le_log hTpos (le_max_right _ _)
  have herr := greenPotential_error d hd c (w T)
  have hTgreen : S < greenPotential d c (w T) := by
    change |logPlus (w T) - greenPotential d c (w T)| ≤ C at herr
    linarith [le_abs_self (logPlus (w T) - greenPotential d c (w T))]
  have hpair : Continuous (fun t : ℝ => (c,w t)) :=
    continuous_const.prodMk (Complex.continuous_ofReal.mul continuous_const)
  have hF : ContinuousOn (fun t => globalPhi d hd c (w t)) A :=
    (globalChart d hd).phi_cont.comp hpair.continuousOn hDom
  have hG : ContinuousOn (fun t => boettcherPhi d c (w t)) A :=
    (continuousOn_boettcherPhi_pair d hd).comp hpair.continuousOn houter
  have hne : ∀ t ∈ A, boettcherPhi d c (w t) ≠ 0 :=
    fun t ht => boettcherPhi_ne_zero d (houter t ht)
  have he := eq_of_npow_eq (pow_pos (by omega : 0 < d) n) isPreconnected_Ici
    hF hG hpow hne hT (hagree _ hTgreen) (show (1:ℝ) ∈ A by exact le_rfl)
  change globalPhi d hd c (w 1) = boettcherPhi d c (w 1) at he
  simpa [w] using he

/-- In particular the diagonal exterior parameter coordinate agrees with
the concrete normalized parameter germ near infinity. -/
theorem parameterPhi_eq_germ_of_large {d : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (hc : max 10 (Real.exp 1) < ‖c‖) :
    parameterPhi d hd c = boettcherPhi d c c :=
  globalPhi_eq_germ_of_large hd hc le_rfl

theorem tendsto_parameterPhi_at_infty (d : ℕ) (hd : 2 ≤ d) :
    Tendsto (fun c : ℂ => parameterPhi d hd c / c)
      (Bornology.cobounded ℂ) (𝓝 1) := by
  refine (tendsto_parameter_boettcher_at_infty d hd).congr' ?_
  have h := (tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop (max 10 (Real.exp 1))
  filter_upwards [h] with c hc
  rw [parameterPhi_eq_germ_of_large hd hc]

/-- The normalized exterior parameter map is injective outside some
finite disk by the actual reciprocal derivative at infinity. -/
theorem parameterPhi_injOn_exterior (d : ℕ) (hd : 2 ≤ d) :
    ∃ R : ℝ, InjOn (parameterPhi d hd) {c : ℂ | R < ‖c‖} := by
  have hsub : {c : ℂ | 2 < ‖c‖} ⊆ (multibrotSet d)ᶜ := fun c hc hm =>
    (not_lt_of_ge (mem_closedBall_zero_iff.mp (multibrotSet_subset_closedBall hd hm))) hc
  have hF := (differentiableOn_parameterPhi d hd).mono hsub
  have hzero : ∀ c : ℂ, 2 < ‖c‖ → parameterPhi d hd c ≠ 0 := fun c hc =>
    norm_ne_zero_iff.mp (by rw [norm_parameterPhi d hd (hsub hc)]; positivity)
  obtain ⟨R,_,_,hR⟩ := exists_injOn_exterior_of_normalized hF hzero
    (tendsto_parameterPhi_at_infty d hd)
  exact ⟨R,hR⟩

/-- Actual exterior parameter Böttcher map and connectedness of M_d. -/
theorem actual_parameter_chart_bij_and_connected (d : ℕ) (hd : 2 ≤ d) :
    BijOn (parameterPhi d hd) (multibrotSet d)ᶜ {w : ℂ | 1 < ‖w‖} ∧
      IsConnected (multibrotSet d) :=
  ProperExterior.parameter_chart_bij_and_connected hd (parameterPhi d hd)
    (differentiableOn_parameterPhi d hd) (fun _ hc => norm_parameterPhi d hd hc)
    (parameterPhi_injOn_exterior d hd)

/-- The actual normalized exterior coordinate supplies the previously
proved actual parameter-ray interface, for every degree at least two.
No assertion that every rational ray lands, or that all fibers are
trivial, is made here. -/
theorem actual_exteriorData (d : ℕ) (hd : 2 ≤ d) :
    ∃ E : ParameterRaysCore.ExteriorData d,
      (∀ c : ℂ, E.chart c = parameterPhi d hd c) ∧ IsConnected (multibrotSet d) :=
  ParameterRaysCore.exteriorData_of_chart hd (parameterPhi d hd)
    (differentiableOn_parameterPhi d hd) (fun _ hc => norm_parameterPhi d hd hc)
    (parameterPhi_injOn_exterior d hd)

end GeneralMultibrot.ActualParameterBoettcher

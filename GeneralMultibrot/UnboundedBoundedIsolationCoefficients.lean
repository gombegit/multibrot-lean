/-
Private GeneralMultibrot research development.
Bounded-isolation stationary coefficient transport in actual
closest-pair units. Source geometry is the real transport of
Jaswal Proposition 2.5, stated explicitly. Coefficient estimates
are derived from actual orbit recurrence and analytic transport.
-/
module
public import GeneralMultibrot.UnboundedLargeIsolationComplete

@[expose] public section
noncomputable section
open Set Filter Function Topology Metric Complex
namespace GeneralMultibrot.UnboundedBoundedIsolationCoefficients
open GeneralMultibrot.Levin UnboundedNearNeutralCoefficients UnboundedChartDistortion

/-- The genuine transport along a closest-pair-marked exact orbit.
The scale function records its actual nearest-neighbor spacings:
positivity, global closest spacing at phase zero, periodicity,
and the distance comparisons are explicit. Proper iteration maps
are genuinely univalent and quantitatively transport these
physical units, as in Proposition 2.5. -/
structure BoundedPhaseTransport (d p : ℕ) (c z : ℂ) (s : ℕ→ℝ) (ρ C : ℝ) : Prop where
  pos : ∀ i≤p,0 < s i
  minimum : ∀ i≤p,s 0 ≤ s i
  last : s p=s 0
  spacing : ∀ i<p,∀ j<p,i≠j → s i≤‖orbitPoint d c z i-orbitPoint d c z j‖
  inj : ∀ i≤p,InjOn (fun w : ℂ=>orbitPoint d c w i) (ball z (ρ*s 0))
  near : ∀ i≤p,MapsTo (fun w : ℂ=>orbitPoint d c w i) (ball z (ρ*s 0))
    (ball (orbitPoint d c z i) (s i/3))
  control : ∀ i≤p,∀ w∈ball z (ρ*s 0),
    C⁻¹*(‖w-z‖/s 0)≤‖orbitPoint d c w i-orbitPoint d c z i‖/s i ∧
    ‖orbitPoint d c w i-orbitPoint d c z i‖/s i≤C*(‖w-z‖/s 0)

def normalizedPartial (d : ℕ) (c z : ℂ) (s : ℕ→ℝ) (i : ℕ) (x : ℂ) : ℂ :=
  (orbitPoint d c (z+(s 0:ℂ)*x) i-orbitPoint d c z i)/(s i:ℂ)

theorem normalizedPartial_analytic {d i : ℕ} {c z : ℂ} {s : ℕ→ℝ}
    (hs : s i≠0) (x : ℂ) : AnalyticAt ℂ (normalizedPartial d c z s i) x := by
  unfold normalizedPartial
  exact (((analyticAt_orbitPoint_joint d i (c,z+(s 0:ℂ)*x)).comp_of_eq
    (analyticAt_const.prod (analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_id))) rfl).fun_sub
    analyticAt_const).fun_div analyticAt_const (Complex.ofReal_ne_zero.2 hs)

theorem normalizedPartial_zero {d i : ℕ} {c z : ℂ} {s : ℕ→ℝ} :
    normalizedPartial d c z s i 0=0 := by simp [normalizedPartial]

theorem normalizedPartial_deriv {d i : ℕ} {c z : ℂ} {s : ℕ→ℝ}
    (x : ℂ) : deriv (normalizedPartial d c z s i) x =
      cycleMultiplier d c (z+(s 0:ℂ)*x) i*(s 0:ℂ)/(s i:ℂ) := by
  have hh := (((hasDerivAt_orbitPoint d c (z+(s 0:ℂ)*x) i).comp x
    (((hasDerivAt_id x).const_mul (s 0:ℂ)).const_add z)).sub_const
    (orbitPoint d c z i)).div_const (s i:ℂ)
  have he : deriv (fun w : ℂ=>(orbitPoint d c (z+(s 0:ℂ)*w) i-orbitPoint d c z i)/(s i:ℂ)) x =
      cycleMultiplier d c (z+(s 0:ℂ)*x) i*(s 0:ℂ)/(s i:ℂ) := by
    simpa only [Function.comp_def,id_eq,mul_one] using hh.deriv
  exact he

theorem normalizedPartial_second {d i : ℕ} (hd : 2≤d) {c z : ℂ} {s : ℕ→ℝ}
    (hm : cycleMultiplier d c z i≠0) :
    deriv (deriv (normalizedPartial d c z s i)) 0 =
      (deriv (fun w=>cycleMultiplier d c w i) z)*(s 0:ℂ)^2/(s i:ℂ) := by
  have he := funext (normalizedPartial_deriv (d:=d) (i:=i) (c:=c) (z:=z) (s:=s))
  rw [he]
  have hM : DifferentiableAt ℂ (fun w=>cycleMultiplier d c w i) z := (multiplier_initial_derivative_logsum hd hm).differentiableAt
  have hh := (((hM.hasDerivAt.comp_of_eq 0
    (((hasDerivAt_id 0).const_mul (s 0:ℂ)).const_add z) (by simp)).mul_const (s 0:ℂ))).div_const (s i:ℂ)
  rw [mul_one] at hh
  have hEq := hh.deriv
  simpa only [Function.comp_def,id_eq,pow_two,mul_assoc] using hEq

/-- Source coefficient transport A.12, at the actual degree-d
orbit using its true initial-coordinate derivative. -/
theorem actual_partial_coefficient_transport {d i : ℕ} (hd : 2≤d) {c z a : ℂ}
    (hm : cycleMultiplier d c z i≠0) :
    cycleMultiplier d c z i*poleCoeff d c z a i+
      deriv (fun w=>cycleMultiplier d c w i) z/cycleMultiplier d c z i=a := by
  rw [(multiplier_initial_derivative_logsum hd hm).deriv,mul_div_cancel_left₀ _ hm,mul_comm]
  exact poleCoeff_times_multiplier_telescopes hd hm

theorem lower_norm_deriv_of_expand {F : ℂ→ℂ} {a x : ℂ} (h : HasDerivAt F a x)
    {k : ℝ} (hE : ∀ᶠ w in 𝓝 x,k*‖w-x‖≤‖F w-F x‖) : k≤‖a‖ := by
  refine ge_of_tendsto h.tendsto_slope.norm ?_
  filter_upwards [hE.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw hne
  have hpos : 0<‖w-x‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  rw [slope_def_field,norm_div,le_div_iff₀ hpos]
  simpa only [mul_comm] using hw

theorem normalizedPartial_control {d p : ℕ} {c z : ℂ} {s : ℕ→ℝ} {ρ C : ℝ}
    (hG : BoundedPhaseTransport d p c z s ρ C) {i : ℕ} (hi : i≤p)
    {x : ℂ} (hx : x∈ball (0:ℂ) ρ) :
    C⁻¹*‖x‖≤‖normalizedPartial d c z s i x‖ ∧
      ‖normalizedPartial d c z s i x‖≤C*‖x‖ := by
  have hs := hG.pos 0 (Nat.zero_le _)
  have hsi := hG.pos i hi
  have hx1 : z+(s 0:ℂ)*x∈ball z (ρ*s 0) := by
    rw [mem_ball_iff_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,mul_comm ρ]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hx) hs
  have hh := hG.control i hi _ hx1
  rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,mul_div_cancel_left₀ _ hs.ne'] at hh
  unfold normalizedPartial
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hsi]
  exact hh

/-- The true simple coefficients at any orbit phase are uniformly
controlled by the original coefficient, in a global closest-pair
coordinate. The proof uses true analytic derivative bounds and
the actual exact recurrence instead of equal coefficient weights. -/
theorem actual_bounded_phase_coefficients {d p : ℕ} (hd : 2≤d) {c z a : ℂ}
    {s : ℕ→ℝ} {ρ C : ℝ} (hρ : 0<ρ) (hC : 1≤C)
    (hG : BoundedPhaseTransport d p c z s ρ C)
    (hm : cycleMultiplier d c z p≠0) :
    ∀ i≤p,‖(s 0:ℂ)*poleCoeff d c z a i‖≤C*(‖(s 0:ℂ)*a‖+32*C^2/ρ) := by
  intro i hi
  have hs := hG.pos 0 (Nat.zero_le _)
  have hsi := hG.pos i hi
  have hCpos : 0<C := by linarith
  have hmi : cycleMultiplier d c z i≠0 := by
    have h := cycleMultiplier_add d c z (p-i) i
    rw [Nat.sub_add_cancel hi] at h
    exact (mul_ne_zero_iff.1 (h ▸ hm)).2
  let F := normalizedPartial d c z s i
  have hFa : ∀ x,AnalyticAt ℂ F x := normalizedPartial_analytic hsi.ne'
  have hF0 : F 0=0 := normalizedPartial_zero
  have hFd : deriv F 0=cycleMultiplier d c z i*(s 0:ℂ)/(s i:ℂ) := by
    rw [show deriv F 0=deriv (normalizedPartial d c z s i) 0 from rfl,normalizedPartial_deriv,mul_zero,add_zero]
  have hL : C⁻¹≤‖deriv F 0‖ := by
    apply lower_norm_deriv_of_expand (hFa 0).differentiableAt.hasDerivAt
    filter_upwards [ball_mem_nhds (0:ℂ) hρ] with x hx
    rw [sub_zero,hF0,sub_zero]
    exact (normalizedPartial_control hG hi hx).1
  have hDpos : 0<‖cycleMultiplier d c z i‖ := norm_pos_iff.2 hmi
  have hDn : C⁻¹≤‖cycleMultiplier d c z i‖ := by
    rw [hFd,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hsi] at hL
    have hh : ‖cycleMultiplier d c z i‖*s 0/s i≤‖cycleMultiplier d c z i‖ := by
      apply (div_le_iff₀ hsi).2
      exact mul_le_mul_of_nonneg_left (hG.minimum i hi) hDpos.le
    exact hL.trans hh
  have hB : ∀ x∈ball (0:ℂ) ρ,‖F x-0‖≤C*ρ := by
    intro x hx
    rw [sub_zero]
    exact ((normalizedPartial_control hG hi hx).2).trans
      (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hx).le hCpos.le)
  have hA : AnalyticOnNhd ℂ F (ball (0:ℂ) ρ) := fun x _=>hFa x
  have hD : ∀ x∈ball (0:ℂ) (ρ/2),‖deriv F x-0‖≤4*C*1 := by
    intro x hx
    rw [sub_zero]
    have hh := analytic_derivative_bound_on_subdisk hρ hρ.le hCpos.le hA hB (w:=x) (by
      rw [sub_zero];exact (mem_ball_zero_iff.1 hx).le)
    calc
      _≤4*C/ρ*ρ := hh
      _=_ := by field_simp
  have hDa := (hA.deriv_of_isOpen isOpen_ball).mono (ball_subset_ball (by linarith : ρ/2≤ρ))
  have hSecond := analytic_derivative_bound_on_subdisk (half_pos hρ) (show 0≤(1:ℝ) by norm_num)
    (by positivity : 0≤4*C) hDa hD (w:=(0:ℂ)) (by norm_num;positivity)
  have hS : ‖deriv (deriv F) 0‖≤32*C/ρ := by
    refine hSecond.trans_eq ?_
    ring
  have hQuot : ‖(deriv (deriv F) 0)/(deriv F 0)‖≤32*C^2/ρ := by
    rw [norm_div]
    apply (div_le_iff₀ ((inv_pos.2 hCpos).trans_le hL)).2
    have hh := mul_le_mul_of_nonneg_left hL (show 0≤32*C^2/ρ by positivity)
    have he : 32*C^2/ρ*C⁻¹=32*C/ρ := by field_simp
    rw [he] at hh
    exact hS.trans hh
  have hEq : deriv (deriv F) 0/deriv F 0 =
      (s 0:ℂ)*(deriv (fun w=>cycleMultiplier d c w i) z/cycleMultiplier d c z i) := by
    change deriv (deriv (normalizedPartial d c z s i)) 0/deriv F 0=_
    rw [normalizedPartial_second hd hmi,hFd]
    have hsC : (s 0:ℂ)≠0 := Complex.ofReal_ne_zero.2 hs.ne'
    have hsiC : (s i:ℂ)≠0 := Complex.ofReal_ne_zero.2 hsi.ne'
    field_simp
  have hCoef := actual_partial_coefficient_transport hd (a:=a) hmi
  have hFinal : (s 0:ℂ)*poleCoeff d c z a i =
    ((s 0:ℂ)*a-deriv (deriv F) 0/deriv F 0)/cycleMultiplier d c z i := by
    rw [hEq]
    apply (eq_div_iff hmi).2
    linear_combination (s 0:ℂ)*hCoef
  rw [hFinal,norm_div]
  apply (div_le_iff₀ hDpos).2
  have hAq := (norm_sub_le ((s 0:ℂ)*a) (deriv (deriv F) 0/deriv F 0)).trans (add_le_add le_rfl hQuot)
  have hh := mul_le_mul_of_nonneg_left hDn (show 0≤C*(‖(s 0:ℂ)*a‖+32*C^2/ρ) by positivity)
  have hId : C*(‖(s 0:ℂ)*a‖+32*C^2/ρ)*C⁻¹=‖(s 0:ℂ)*a‖+32*C^2/ρ := by field_simp
  rw [hId] at hh
  exact hAq.trans hh

end GeneralMultibrot.UnboundedBoundedIsolationCoefficients

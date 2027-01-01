/-
Private GeneralMultibrot research development.
Actual nonzero normalization anchor in the large-isolation case.
The genuine phase return models control their second derivatives,
which are exactly the rescaled Levin simple residues.
-/
module
public import GeneralMultibrot.UnboundedLargeIsolationModel
public import GeneralMultibrot.UnboundedNearNeutralCoefficients

@[expose] public section
noncomputable section
open Filter Topology Set Function Metric Complex
namespace GeneralMultibrot.UnboundedLargeIsolationResidues
open UnboundedLargeIsolationReturn UnboundedLargeIsolationModel
open UnboundedChartDistortion UnboundedNearNeutralCoefficients GeneralMultibrot.Levin

/-- The second derivative of the scaled degree-d power return,
computed in the actual normalized phase coordinate. -/
theorem powerReturnModel_second_derivative {d : ℕ} (hd : 2≤d) {β ω θ : ℂ} :
    deriv (deriv (powerReturnModel d β ω θ)) 0 =
      θ*((d:ℂ)*((d-1:ℕ):ℂ)*β^(d-2)*(ω/θ)^2) := by
  have hD : deriv (powerReturnModel d β ω θ)=
      (fun w=>θ*((d:ℂ)*(β+ω*(w/θ))^(d-1)*(ω/θ))) := by
    funext w
    have h1 : HasDerivAt (fun w : ℂ=>β+ω*(w/θ)) (ω/θ) w := by
      simpa only [id_eq,one_mul,one_div,div_eq_mul_inv] using
        ((((hasDerivAt_id w).div_const θ).const_mul ω).const_add β)
    have hh := (((h1.pow d).sub_const (β^d)).const_mul θ).deriv
    exact hh
  rw [hD]
  have h1 : HasDerivAt (fun w : ℂ=>β+ω*(w/θ)) (ω/θ) 0 := by
    simpa only [id_eq,one_mul,one_div,div_eq_mul_inv] using
      ((((hasDerivAt_id (0:ℂ)).div_const θ).const_mul ω).const_add β)
  have hh := (((h1.pow (d-1)).const_mul (d:ℂ)).mul_const (ω/θ)).const_mul θ
  have he := hh.deriv
  simp only [zero_div,mul_zero,add_zero] at he
  change deriv (fun w=>θ*((d:ℂ)*((fun w=>β+ω*(w/θ))^(d-1)) w*(ω/θ))) 0 = _
  rw [he,show d-1-1=d-2 by omega]
  ring

theorem powerReturnModel_second_derivative_norm {d : ℕ} (hd : 2≤d) {β ω θ : ℂ}
    (hβ : ‖β‖=1) (hθ : ‖θ‖=1) :
    ‖deriv (deriv (powerReturnModel d β ω θ)) 0‖=
      (d:ℝ)*((d-1:ℕ):ℝ)*‖ω‖^2 := by
  rw [powerReturnModel_second_derivative hd]
  simp only [norm_mul,Complex.norm_natCast,norm_pow,norm_div,hβ,hθ,one_pow,mul_one,one_mul,div_one]

/-- In the actual large-isolation model regime every genuine
normalized phase return has uniformly bounded second derivative,
bounded away from zero. Constants depend on d alone; no stationary
coefficient assumptions are used in this dynamical estimate. -/
theorem actual_isolation_return_second_bounds {d : ℕ} (hd : 2≤d) :
    ∃ T₀ k C : ℝ,0<T₀ ∧ 0<k ∧ 0<C ∧
      ∀ (p : ℕ) (c z : ℂ),ExactPeriodicPoint d c z p→z≠0→
      (1/2:ℝ)≤‖cycleMultiplier d c z p‖→‖cycleMultiplier d c z p‖≤2→
      ∀ T : ℝ,T₀≤T→
      InjOn (fun w : ℂ=>orbitPoint d c w (p-1))
        (ball (orbitPoint d c z 1) (T*‖z‖^d)) →
      ∀ i≤p-1,isolationSlope d c z i≠0 ∧
        k≤‖deriv (deriv (isoReturn d c z p i)) 0‖ ∧
        ‖deriv (deriv (isoReturn d c z p i)) 0‖≤C := by
  obtain ⟨A,T₁,hA,hT₁,hModel⟩ := actual_isolation_return_model hd (show 0<(1:ℝ) from one_pos)
  let b : ℝ := ((d-1:ℕ):ℝ)/(4*d)
  have hb : 0<b := by unfold b;have h : 0<((d-1:ℕ):ℝ) := Nat.cast_pos.2 (by omega);have hd' : 0<(d:ℝ) := Nat.cast_pos.2 (by omega);positivity
  let T₀ := max T₁ (64*A/b)
  have hT₀ : 0<T₀ := hT₁.trans_le (le_max_left _ _)
  refine ⟨T₀,b/2,5,hT₀,half_pos hb,by norm_num,?_⟩
  intro p c z hp hz hlo hup T hT hInj i hi
  obtain ⟨hD,hApprox⟩ := hModel p c z hp hz hup T ((le_max_left _ _).trans hT) hInj i hi
  have hTp : 0<T := hT₀.trans_le hT
  let β := criticalPhase z
  let θ := isoPhase d c z i
  let ω := isoOmega d c z p
  have hβ : ‖β‖=1 := criticalPhase_norm hz
  have hθ : ‖θ‖=1 := isoPhase_norm hD
  have hω := isoOmega_norm hd hz (p:=p) (c:=c)
  let P := isoReturn d c z p i
  let Q := powerReturnModel d β ω θ
  let g := fun w : ℂ=>P w-Q w
  have hs : (isoUnit d c z i:ℂ)≠0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hD)
  have hPa : ∀ w,AnalyticAt ℂ P w := by
    intro w
    unfold P isoReturn
    exact (((analyticAt_orbitPoint_joint d p (c,orbitPoint d c z (i+1)+(isoUnit d c z i:ℂ)*w)).comp_of_eq
      (analyticAt_const.prod (analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_id))) rfl).fun_sub
        analyticAt_const).fun_div analyticAt_const hs
  have hQa : ∀ w,AnalyticAt ℂ Q w := by
    intro w
    unfold Q powerReturnModel
    exact analyticAt_const.fun_mul (((analyticAt_const.fun_add
      (analyticAt_const.fun_mul (analyticAt_id.fun_div analyticAt_const (norm_ne_zero_iff.1 (by rw [hθ];norm_num))))).fun_pow d).fun_sub analyticAt_const)
  have hg : AnalyticOnNhd ℂ g (ball (0:ℂ) 1) := fun w _=>(hPa w).fun_sub (hQa w)
  have hBound : ∀ w∈ball (0:ℂ) 1,‖g w-0‖≤(A/T)*1 := by
    intro w hw
    rw [sub_zero,mul_one]
    exact hApprox w (mem_ball_zero_iff.1 hw).le
  have hFirst : ∀ w∈ball (0:ℂ) (1/2),‖deriv g w-0‖≤(4*A/T)*1 := by
    intro w hw
    have hh := analytic_derivative_bound_on_subdisk one_pos (by norm_num : (0:ℝ)≤1)
      (by positivity : 0≤A/T) hg hBound
      (w:=w) (by rw [sub_zero];exact (mem_ball_zero_iff.1 hw).le.trans (by norm_num))
    rw [sub_zero]
    calc
      _≤(4*(A/T)/1)*1 := hh
      _=_ := by ring
  have hga := (hg.deriv_of_isOpen isOpen_ball).mono (ball_subset_ball (by norm_num : (1/2:ℝ)≤1))
  have ht : ‖deriv (deriv g) 0‖≤32*A/T := by
    have hh := analytic_derivative_bound_on_subdisk (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)≤1)
      (by positivity : 0≤4*A/T) hga hFirst (w:=(0:ℂ)) (by norm_num)
    calc
      _≤(4*(4*A/T)/(1/2))*1 := hh
      _=_ := by ring
  have hdg : deriv g=fun w=>deriv P w-deriv Q w := by
    funext w
    exact ((hPa w).differentiableAt.hasDerivAt.sub (hQa w).differentiableAt.hasDerivAt).deriv
  have ht' : ‖deriv (deriv P) 0-deriv (deriv Q) 0‖≤32*A/T := by
    rw [hdg] at ht
    change ‖deriv (deriv P-deriv Q) 0‖≤_ at ht
    rw [((hPa 0).deriv.differentiableAt.hasDerivAt.sub (hQa 0).deriv.differentiableAt.hasDerivAt).deriv] at ht
    exact ht
  have hMQ : ‖deriv (deriv Q) 0‖=(d:ℝ)*((d-1:ℕ):ℝ)*‖ω‖^2 :=
    powerReturnModel_second_derivative_norm hd hβ hθ
  have hdR : 0<(d:ℝ) := Nat.cast_pos.2 (by omega)
  have hd1R : 0<((d-1:ℕ):ℝ) := Nat.cast_pos.2 (by omega)
  have hloω : (1/2:ℝ)/(d:ℝ)≤‖ω‖ := by unfold ω;rw [hω];gcongr
  have hupω : ‖ω‖≤2/(d:ℝ) := by unfold ω;rw [hω];gcongr
  have hloQ : b≤‖deriv (deriv Q) 0‖ := by
    rw [hMQ]
    calc
      b=(d:ℝ)*((d-1:ℕ):ℝ)*((1/2:ℝ)/(d:ℝ))^2 := by unfold b;field_simp;ring
      _≤_ := by gcongr
  have hupQ : ‖deriv (deriv Q) 0‖≤4 := by
    rw [hMQ]
    calc
      _≤(d:ℝ)*((d-1:ℕ):ℝ)*(2/(d:ℝ))^2 := by gcongr
      _=4*((d-1:ℕ):ℝ)/(d:ℝ) := by field_simp;ring
      _≤4 := (div_le_iff₀ hdR).2 (by
        have h : ((d-1:ℕ):ℝ)≤d := by exact_mod_cast Nat.sub_le d 1
        linarith)
  have hSmall : 32*A/T≤b/2 := by
    have hh := (le_max_right T₁ (64*A/b)).trans hT
    have hh' := (div_le_iff₀ hb).1 hh
    exact (div_le_iff₀ hTp).2 (by nlinarith)
  have hn1 := norm_sub_norm_le (deriv (deriv Q) 0) (deriv (deriv P) 0)
  rw [norm_sub_rev] at hn1
  have hn2 := norm_sub_norm_le (deriv (deriv P) 0) (deriv (deriv Q) 0)
  have hb1 : b≤1 := by
    unfold b
    apply (div_le_iff₀ (by positivity : 0<4*(d:ℝ))).2
    have hh : ((d-1:ℕ):ℝ)≤d := by exact_mod_cast Nat.sub_le d 1
    linarith
  exact ⟨hD,by linarith,by linarith⟩

/-- Actual large-isolation weighted residue estimate. The common
scale s₀ is any positive value no larger than the true unit of a
given phase. If it is that true unit, the rescaled simple residue
also has a uniform strictly positive lower bound. This supplies
exactly the normalization upper/anchor hypotheses of the
meromorphic extraction for the minimum-unit phase. -/
theorem actual_large_isolation_residue_bounds {d : ℕ} (hd : 2≤d) :
    ∃ T₀ k C : ℝ,0<T₀ ∧ 0<k ∧ 0<C ∧
      ∀ (p : ℕ) (c z a : ℂ) (hp : ExactPeriodicPoint d c z p),z≠0→
      cycleMultiplier d c z p≠1→(1/2:ℝ)≤‖cycleMultiplier d c z p‖→‖cycleMultiplier d c z p‖≤2→
      poleCoeff d c z a p=a→
      ∀ T : ℝ,T₀≤T→
      InjOn (fun w : ℂ=>orbitPoint d c w (p-1))
        (ball (orbitPoint d c z 1) (T*‖z‖^d)) →
      ∀ i≤p-1,∀ s₀ : ℝ,0<s₀→s₀ ≤ isoUnit d c z i→
        ‖(1-cycleMultiplier d c z p)*((s₀:ℂ)*poleCoeff d c z a (i+1))‖≤C ∧
        (s₀=isoUnit d c z i→k≤‖(1-cycleMultiplier d c z p)*((s₀:ℂ)*poleCoeff d c z a (i+1))‖) := by
  obtain ⟨T₀,k,C,hT₀,hk,hC,hSecond⟩ := actual_isolation_return_second_bounds hd
  refine ⟨T₀,k/2,2*C,hT₀,half_pos hk,by positivity,?_⟩
  intro p c z a hp hz hm1 hlo hup hper T hT hInj i hi s₀ hs₀ hle
  obtain ⟨hD,hLow,hHigh⟩ := hSecond p c z hp hz hlo hup T hT hInj i hi
  have hs : 0 < isoUnit d c z i := norm_pos_iff.2 hD
  have hsc : (isoUnit d c z i:ℂ)≠0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hm0 : cycleMultiplier d c z p≠0 := norm_ne_zero_iff.1 (by linarith)
  let μ := cycleMultiplier d c z p
  let R := isoReturn d c z p i
  have hcoef : (1-μ)*((isoUnit d c z i:ℂ)*poleCoeff d c z a (i+1))=
      deriv (deriv R) 0/μ :=
    scaled_actual_poleCoeff_return_second_derivative hd hp.periodic hm0 hm1 hper hsc (i+1)
  have hscale : (1-μ)*((s₀:ℂ)*poleCoeff d c z a (i+1)) =
      ((s₀/isoUnit d c z i:ℝ):ℂ)*((1-μ)*((isoUnit d c z i:ℂ)*poleCoeff d c z a (i+1))) := by
    push_cast
    field_simp
  have hUpper : ‖deriv (deriv R) 0/μ‖≤2*C := by
    rw [norm_div]
    apply (div_le_iff₀ (norm_pos_iff.2 hm0)).2
    change ‖deriv (deriv R) 0‖≤2*C*‖μ‖
    have hh := mul_le_mul_of_nonneg_left hlo (show 0≤2*C by positivity)
    linarith
  refine ⟨?_,?_⟩
  · rw [hscale,hcoef,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hs₀ hs)]
    exact (mul_le_mul_of_nonneg_right ((div_le_one hs).2 hle) (norm_nonneg _)).trans (by simpa using hUpper)
  · intro hEq
    rw [hEq,hcoef,norm_div]
    apply (le_div_iff₀ (norm_pos_iff.2 hm0)).2
    have hh := mul_le_mul_of_nonneg_left hup (show 0≤k/2 by positivity)
    linarith

end GeneralMultibrot.UnboundedLargeIsolationResidues

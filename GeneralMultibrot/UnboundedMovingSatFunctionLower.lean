/- Uniform positive real lower across all closed conformal phases.
The source Dirichlet proof treats extra µ=1 co-roots separately by
actual derivative-zero and Harnack; no successor at those marks. -/
module
public import GeneralMultibrot.UnboundedMovingSatFunction
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot.UnboundedMovingSatFunctionAux GeneralMultibrot.UnboundedMovingSatFunction
namespace GeneralMultibrot.UnboundedMovingSatFunctionLower
set_option maxHeartbeats 2500000
theorem re_lower {m:ℕ}(hm:0<m) {c C A x₀ : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hA : 0 ≤ A) (hx₀ : 0 < x₀) :
    ∃ cV : ℝ, 0 < cV ∧ ∀ Z, SatFun m c C A x₀ Z → ∀ μ : ℂ, ‖μ‖ ≤ 1 → cV * (1 - μ.re) ≤ (Z μ).re := by
  obtain ⟨ρ, K, hρ, hρ1, hK, HE⟩ := SatFun.expand (m:=m) (A := A) (x₀ := x₀) hc hC
  obtain ⟨p₀, hp₀, HI⟩ := SatFun.inner (m:=m) (A := A) (x₀ := x₀) hc hC
  have hK0 : 0 < K := by linarith
  -- `x`
  obtain ⟨x, hx, hx0, hxA, hxρ, hxp⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ x₀ ∧ A * x ≤ 1 / 2 ∧ x ≤ ρ / 4 ∧ 512 * K * x ≤ p₀ := by
    refine ⟨min (min x₀ (1 / (2 * (1 + A)))) (min (ρ / 4) (p₀ / (512 * K))), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), ?_, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    · calc _ ≤ A * (1 / (2 * (1 + A))) := by gcongr; exact (min_le_left _ _).trans (min_le_right _ _)
        _ ≤ 1 / 2 := by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    · calc _ ≤ 512 * K * (p₀ / (512 * K)) := by gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
        _ = p₀ := by field_simp
  have hx1 : x ≤ 1 := by linarith
  -- `v`
  set v := p₀ * ρ / (16 * K * (1 + p₀))
  have hv : 0 < v := by positivity
  have hvK : K * v ≤ p₀ / 16 := by
    have : K * v = p₀ / 16 * (ρ / (1 + p₀)) := by simp only [v]; field_simp
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have hvρ : v < ρ := by
    simp only [v]; rw [div_lt_iff₀ (by positivity)]
    have : 1 + p₀ ≤ 16 * K * (1 + p₀) := le_mul_of_one_le_left (by positivity) (by linarith)
    nlinarith

  -- `N`
  obtain ⟨N, hN⟩ := exists_nat_ge (4000 * K / x + 6400 * K / (p₀ * x) + 29 / ρ + 2 + m + 1000*K/(p₀*v))
  have b1 : 0 < 4000 * K / x := by positivity
  have b2 : 0 < 6400 * K / (p₀ * x) := by positivity
  have b3 : 0 < 29 / ρ := by positivity
  have b4 : 0<1000*K/(p₀*v):=by positivity
  have hmN:m<N:=by exact_mod_cast (show (m:ℝ)<N by linarith)
  have hN2 : 2 ≤ N := by exact_mod_cast (by linarith : (2 : ℝ) ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hNρ : 28 / (N : ℝ) < ρ := by
    rw [div_lt_iff₀ hN0]
    have : 29 / ρ ≤ N := by linarith
    rw [div_le_iff₀ hρ] at this; linarith
  have hNρ' : 9 / (N : ℝ) < ρ := lt_of_le_of_lt (by gcongr; norm_num) hNρ
  have hpx : 0 < p₀ * x := by positivity
  set τ' := min (ρ / 2) (p₀ * x / (2304 * K))
  have hτ' : 0 < τ' := by positivity
  have hτK : K * τ' ≤ p₀ * x / 2304 := by
    calc _ ≤ K * (p₀ * x / (2304 * K)) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  set p₁ := min (p₀ * v / 16) (min (p₀ * x / 128 / N ^ 2) (τ' * (p₀ * x / 2304)))
  have hp₁ : 0 < p₁ := by positivity
  refine ⟨min (p₁ / 2) (x / 160), by positivity, fun Z hZ => ?_⟩
  have hcl : closedBall (0 : ℂ) 1 ⊆ ball 0 (1 + c) := closedBall_subset_ball (by linarith)
  have hcirc0 : ∀ ζ : ℂ, ‖ζ‖ = 1 → 0 ≤ (Z ζ).re := fun ζ hζ => by
    have h1 : ζ ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]; simp [hζ]
    have h2 : ContinuousOn Z (closure (ball 0 1)) := by
      rw [closure_ball _ one_ne_zero]; exact hZ.diff.continuousOn.mono hcl
    exact le_on_closure (f := fun _ => (0 : ℝ)) (fun w hw => (hZ.pos w hw).le) continuousOn_const
      (continuous_re.comp_continuousOn h2) h1
  -- the circle
  have hcirc : ∀ ζ : ℂ, ‖ζ‖ = 1 → min (p₁ / 2) (x / 160) * (1 - ζ.re) ≤ (Z ζ).re := by
    intro ζ hζ
    have hre := abs_le.1 ((abs_re_le_norm ζ).trans hζ.le)
    obtain ⟨r, η, τ, hr1, hrN, hη, he, hτ⟩ := dirichlet hζ (by omega : 0 < N)
    obtain ⟨D, b, -, -, -, _, h2, -⟩ := HE Z hZ ζ hζ
    by_cases hr : r = 1
    · subst hr
      obtain ⟨D', b', -, hb', hD', _, -, h3⟩ := HE Z hZ 1 (by simp)
      have hη1 : η = 1 := by simpa using hη
      have hζ' : ζ = exp (((-τ : ℝ) : ℂ) * I) := by
        rw [hη1] at he
        push_cast
        rw [neg_mul, exp_neg]
        exact eq_inv_of_mul_eq_one_left he.symm
      have h4 := hZ.near_one hx hx0 hxA hx1 hK hb' (fun t ht => by
        have := h3 t ht
        rwa [hD' rfl, hZ.one, one_mul, zero_add, neg_one_mul] at this) hN2 hmN hm (by linarith) hNρ' (τ := -τ)
        (by rw [abs_neg]; simpa using hτ)
      rw [← hζ'] at h4
      have h5 : ζ.re = Real.cos τ := by rw [hζ', exp_ofReal_mul_I_re, Real.cos_neg]
      have h6 := Real.one_sub_sq_div_two_le_cos (x := τ)
      calc _ ≤ x / 160 * (1 - ζ.re) := by
            gcongr
            · linarith
            · exact min_le_right _ _
        _ ≤ x / 160 * (τ ^ 2 / 2) := by gcongr; rw [h5]; linarith
        _ ≤ _ := by rw [neg_sq] at h4; linarith
    · by_cases hInactive:η^m=1
      · have hηne:η≠1:=by
          intro h
          exact hr (Nat.le_antisymm (Nat.le_of_dvd one_pos (hη.dvd_of_pow_eq_one 1 (by rw [h,one_pow]))) hr1)
        have hηN:‖η‖=1:=hη.norm'_eq_one (by omega)
        obtain ⟨Dη,bη,_,_,_,hZero,hEη,_⟩:=HE Z hZ η hηN
        have hDη:Dη=0:=hZero hInactive hηne
        have hv1:v≤1:=hvρ.le.trans hρ1
        have hηinner: p₀*v/4≤(Z (η*exp (-v:ℝ))).re:=(HI Z hZ).2 η hηN v hv hv1
        have hηError:=hEη ((-v:ℝ):ℂ) (by rwa [norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos hv])
        rw [hDη,zero_mul,add_zero,norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos hv] at hηError
        have hηRe:3*p₀*v/16≤(Z η).re:=by
          have hh:K*v^2≤p₀*v/16:=by nlinarith
          have hErr: (Z (η*exp (-v:ℝ))).re-(Z η).re≤K*v^2:=by
            exact (le_abs_self _).trans ((abs_re_le_norm _).trans hηError)
          linarith
        have hrR:1≤(r:ℝ):=by exact_mod_cast hr1
        have hτN:|τ|≤7/N:=hτ.trans (by gcongr;exact le_mul_of_one_le_right hN0.le hrR)
        have hτBound:|τ|<ρ:=hτN.trans_lt ((show 7/(N:ℝ)≤28/N by gcongr;norm_num).trans_lt hNρ)
        have hζEq:ζ=η*exp ((-τ:ℝ)*I):=by
          rw [he,mul_assoc,←exp_add,show (τ:ℂ)*I+((-τ:ℝ):ℂ)*I=0 by push_cast;ring,exp_zero,mul_one]
        have hErr:=hEη ((-τ:ℝ)*I) (by simpa [abs_neg] using hτBound)
        rw [hDη,zero_mul,add_zero,←hζEq] at hErr
        have hNlarge:1000*K/(p₀*v)≤N:=by linarith
        have hErrSmall:K*τ^2≤p₀*v/16:=by
          rw [←sq_abs τ]
          have h1:=mul_le_mul_of_nonneg_left hτN (by linarith:0≤K)
          have h2:K*(7/(N:ℝ))≤p₀*v/128:=by
            rw [←mul_div_assoc,div_le_iff₀ hN0]
            rw [div_le_iff₀ (by positivity:p₀*v>0)] at hNlarge
            nlinarith
          have h3:|τ|≤1:=hτBound.le.trans hρ1
          calc _=(K*|τ|)*|τ|:=by ring
               _≤(p₀*v/128)*1:=mul_le_mul (h1.trans h2) h3 (abs_nonneg _) (by positivity)
               _≤p₀*v/16:=by linarith [mul_nonneg hp₀.le hv.le]
        have hζRe:p₀*v/8≤(Z ζ).re:=by
          have h4:= (abs_le.1 ((abs_re_le_norm _).trans hErr)).1
          have h5:‖(((-τ:ℝ):ℂ)*I)‖=|τ|:=by simp
          rw [h5,sq_abs] at h4
          simp only [sub_re] at h4
          linarith
        calc _≤p₁/2*2:=mul_le_mul (min_le_left _ _) (by linarith) (by linarith) (by positivity)
             _=p₁:=by ring
             _≤p₀*v/8:=(min_le_left _ _).trans (by linarith [mul_nonneg hp₀.le hv.le])
             _≤_:=hζRe
      · by_contra hlt
        push Not at hlt
        have hp : (Z ζ).re ≤ p₁ := by
          refine hlt.le.trans ?_
          calc _ ≤ p₁ / 2 * 2 := mul_le_mul (min_le_left _ _) (by linarith) (by linarith) (by positivity)
            _ = _ := by ring
        refine hZ.far hx hx0 hxA hx1 hK hp₀ hxρ hxp ((HI Z hZ).2 ζ hζ) h2 (fun σ => hcirc0 _ (by
          rw [norm_mul, hζ, one_mul, norm_exp_ofReal_mul_I])) (by linarith) hNρ hv (by linarith) hvρ hvK hτ'
          ((min_le_left _ _).trans_lt (by linarith)) hτK (hp.trans (min_le_left _ _)) ?_
          (hp.trans ((min_le_right _ _).trans (min_le_right _ _))) (by omega) hrN hη he hτ hInactive
        have := hp.trans ((min_le_right _ _).trans (min_le_left _ _))
        rwa [le_div_iff₀ (by positivity), mul_comm] at this
  -- harmonic comparison
  intro μ hμ
  set a := min (p₁ / 2) (x / 160)
  have hd : Differentiable ℂ fun w : ℂ => (a : ℂ) * (1 - w) := by fun_prop
  have hdc : DiffContOnCl ℂ (fun w => exp (a * (1 - w) - Z w)) (ball 0 1) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ one_ne_zero]
    exact (hd.differentiableOn.sub (hZ.diff.mono hcl)).cexp
  have hre : ∀ w : ℂ, ‖exp (a * (1 - w) - Z w)‖ = Real.exp (a * (1 - w.re) - (Z w).re) := fun w => by
    rw [Complex.norm_exp, sub_re, re_ofReal_mul, sub_re, one_re]
  have := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc (C := 1) (fun w hw => by
    rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hw
    rw [hre, Real.exp_le_one_iff]; linarith [hcirc w hw]) (z := μ) (by
      rw [closure_ball _ one_ne_zero]; simpa using hμ)
  rw [hre, Real.exp_le_one_iff] at this
  linarith


end GeneralMultibrot.UnboundedMovingSatFunctionLower

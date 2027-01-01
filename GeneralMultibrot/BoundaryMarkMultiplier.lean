/- A real normalized inverse orbit and the checked coarse Koebe
bound compare the actual physical repelling multiplier with the
internal boundary derivative. The exponent need not be optimal. -/
module
public import GeneralMultibrot.BoundaryMarkKoebe

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.BoundaryMarkKoebe

namespace GeneralMultibrot.BoundaryMarkMultiplier
set_option maxHeartbeats 1200000

theorem real_inverse_mark_sequence {B : ℝ→ℝ} {L R : ℝ}
    (hB : ContinuousOn B (Icc (-1) 0)) (hB0 : B (-1)= -1)
    (hDer : HasDerivAt B L (-1)) (hL : 1<L) (hR : L<R) :
    ∃ (x : ℕ→ℝ) (C : ℝ),0<C ∧
      (∀ j,-1<x j ∧ x j<0) ∧
      (∀ j,B (x (j+1))=x j) ∧
      (∀ j,C/R^j≤1+x j) ∧ Tendsto x atTop (𝓝 (-1)) := by
  let κ := (1+L)/2
  have hκ : 1<κ := by dsimp [κ]; linarith
  have hκL : κ<L := by dsimp [κ]; linarith
  have hR0 : 0<R := by linarith
  have hκ0 : 0<κ := by linarith
  have hNear : ∀ᶠ y : ℝ in 𝓝[>] (-1),κ<slope B (-1) y ∧ slope B (-1) y<R :=
    ((hDer.tendsto_slope.mono_left (nhdsWithin_mono _ ((fun y hy=>ne_of_gt hy)))).eventually
      (Ioo_mem_nhds hκL hR))
  obtain ⟨ε,hε,hεs⟩ := Metric.mem_nhdsWithin_iff.mp hNear
  let z := -1+min ε 1/2
  have hzL : -1<z := by dsimp [z]; linarith [lt_min hε one_pos]
  have hzU : z<0 := by dsimp [z]; linarith [min_le_right ε (1:ℝ)]
  let D : Set ℝ := Ioc (-1) z
  have hSlope (y : ℝ) (hy : y∈D) : κ*(1+y)≤1+B y ∧ 1+B y≤R*(1+y) := by
    have hBall : y∈ball (-1:ℝ) ε := by
      rw [mem_ball,Real.dist_eq,abs_of_nonneg (by linarith [hy.1])]
      have hyU : y≤z := hy.2
      dsimp [z] at hyU
      have hMin := (half_lt_self (lt_min hε one_pos)).trans_le (min_le_left ε (1:ℝ))
      linarith
    have he := hεs ⟨hBall,hy.1⟩
    have hy0 : 0<y+1 := by linarith [hy.1]
    simp only [slope,smul_eq_mul,vsub_eq_sub,hB0,sub_neg_eq_add] at he
    have hκ' : κ<(B y+1)/(y+1) := by
      rw [div_eq_inv_mul]; exact he.1
    have hR' : (B y+1)/(y+1)<R := by
      rw [div_eq_inv_mul]; exact he.2
    have h₁ := (lt_div_iff₀ hy0).mp hκ'
    have h₂ := (div_lt_iff₀ hy0).mp hR'
    constructor <;> linarith
  have hInv (y : D) : ∃ x : D, B x=y ∧ (x:ℝ)<(y:ℝ) := by
    have hy := y.2
    have hBgt : (y:ℝ)<B y := by
      have hh := (hSlope _ hy).1
      nlinarith [mul_pos (sub_pos.mpr hκ) (show 0<1+(y:ℝ) by linarith [hy.1])]
    have hDsub : Icc (-1:ℝ) (y:ℝ)⊆Icc (-1) 0 := Icc_subset_Icc le_rfl (hy.2.trans hzU.le)
    have hMem : (y:ℝ)∈Icc (B (-1)) (B y) := ⟨hB0.symm ▸ hy.1.le,hBgt.le⟩
    obtain ⟨a,ha,he⟩ := intermediate_value_Icc hy.1.le (hB.mono hDsub) hMem
    have ha0 : -1<a := lt_of_le_of_ne ha.1 (fun h=>by rw [← h,hB0] at he; exact hy.1.ne he)
    have hay : a<(y:ℝ) := lt_of_le_of_ne ha.2 (fun h=>by rw [h] at he; exact hBgt.ne he.symm)
    exact ⟨⟨a,ha0,ha.2.trans hy.2⟩,he,hay⟩
  choose Q hQ hQlt using hInv
  let b : D := ⟨z,hzL,le_rfl⟩
  let x : ℕ→ℝ := fun j=>↑(Q^[j] b)
  have hxD (j : ℕ) : x j∈D := (Q^[j] b).2
  have hx0 : x 0=z := rfl
  have hStep (j : ℕ) : B (x (j+1))=x j := by
    change B (↑(Q^[j+1] b))=↑(Q^[j] b)
    rw [Function.iterate_succ_apply',hQ]
  have hLow (j : ℕ) : (1+z)/R^j≤1+x j := by
    induction j with
    | zero=>simp [hx0]
    | succ j ih=>
      have he := (hSlope _ (hxD (j+1))).2
      rw [hStep] at he
      rw [pow_succ,← div_div]
      exact (div_le_iff₀ hR0).2 (by linarith)
  have hUp (j : ℕ) : 1+x j≤(1+z)/κ^j := by
    induction j with
    | zero=>simp [hx0]
    | succ j ih=>
      have he := (hSlope _ (hxD (j+1))).1
      rw [hStep] at he
      rw [pow_succ,← div_div]
      exact (le_div_iff₀ hκ0).2 (by linarith)
  have hLim0 : Tendsto (fun j=>1+x j) atTop (𝓝 0) := by
    have hlim : Tendsto (fun j : ℕ=>(1+z)/κ^j) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv,← inv_pow] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0≤κ⁻¹) (inv_lt_one_of_one_lt₀ hκ)).const_mul (1+z)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun j=>by linarith [(hxD j).1]) hUp
  have hLim : Tendsto x atTop (𝓝 (-1)) := by
    simpa using hLim0.const_add (-1:ℝ)
  exact ⟨x,1+z,by linarith,fun j=>⟨(hxD j).1,(hxD j).2.trans_lt hzU⟩,hStep,hLow,hLim⟩

/-- Genuine semiconjugacy to the real backward orbit forces a
coarse upper multiplier bound. Tested for every R>L so letting
R decrease to L gives the desired degree-free exponent-five bound. -/
theorem boundary_physical_multiplier_le {f F : ℂ→ℂ} {B : ℝ→ℝ} {z μ : ℂ} {L : ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hi : InjOn f (ball 0 1))
    (hOut : z∉f '' ball 0 1)
    (hLand : Tendsto (fun x : ℝ=>f (x:ℂ)) (𝓝[>] (-1)) (𝓝 z))
    (hFix : F z=z) (hDerF : HasDerivAt F μ z)
    (hB : ContinuousOn B (Icc (-1) 0)) (hB0 : B (-1)= -1)
    (hDerB : HasDerivAt B L (-1)) (hL : 1<L)
    (hConj : ∀ x∈Ioo (-1:ℝ) 0,F (f (x:ℂ))=f (B x:ℂ)) :
    ‖μ‖≤L^5 := by
  have hExp : ∀ R : ℝ,L<R→‖μ‖≤R^5 := by
    intro R hR
    by_contra! hBad
    let K := (R^5+‖μ‖)/2
    have hKR : R^5<K := by dsimp [K]; linarith
    have hKμ : K<‖μ‖ := by dsimp [K]; linarith
    have hR0 : 0<R := by linarith
    have hK0 : 0<K := (pow_pos hR0 _).trans hKR
    obtain ⟨x,C,hC,hx,hBack,hLow,hLim⟩ := real_inverse_mark_sequence hB hB0 hDerB hL hR
    have hLim' : Tendsto x atTop (𝓝[>] (-1)) :=
      tendsto_nhdsWithin_iff.2 ⟨hLim,Eventually.of_forall fun j=>(hx j).1⟩
    let a := fun j : ℕ=>f (x j:ℂ)
    have haLim : Tendsto a atTop (𝓝 z) := hLand.comp hLim'
    have hxBall (j : ℕ) : (x j:ℂ)∈ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonpos (hx j).2.le]
      linarith [(hx j).1]
    have haNe (j : ℕ) : a j≠z := fun he=>hOut ⟨(x j:ℂ),hxBall j,he⟩
    have haLim' : Tendsto a atTop (𝓝[≠] z) :=
      tendsto_nhdsWithin_iff.2 ⟨haLim,Eventually.of_forall haNe⟩
    have hEq (j : ℕ) : F (a (j+1))=a j := by
      dsimp [a]
      rw [hConj _ (hx (j+1)),hBack]
    have hE := (hDerF.tendsto_slope.comp haLim').norm.eventually (Ioi_mem_nhds hKμ)
    obtain ⟨N,hN⟩ := eventually_atTop.1 hE
    have hRec (j : ℕ) (hj : N≤j) : K*‖a (j+1)-z‖≤‖a j-z‖ := by
      have hh := hN (j+1) (by omega)
      change K<‖slope F z (a (j+1))‖ at hh
      rw [slope,smul_eq_mul,norm_mul,norm_inv,hEq,hFix] at hh
      have hpos : 0<‖a (j+1)-z‖ := norm_pos_iff.2 (sub_ne_zero.2 (haNe _))
      have he := (lt_div_iff₀ hpos).mp (by rwa [← div_eq_inv_mul] at hh)
      exact he.le
    let D := ‖deriv f 0‖/4*C^5
    have hD0 : 0<D := mul_pos (div_pos (norm_pos_iff.2
      (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hf hi (mem_ball_self one_pos))) (by norm_num))
      (pow_pos hC _)
    have hAlo (j : ℕ) : D/(R^5)^j≤‖a j-z‖ := by
      have hK := omitted_boundary_radial_lower hf hi hOut (hx j).1 (hx j).2.le
      apply le_trans _ hK
      have he : D/(R^5)^j=(‖deriv f 0‖/4)*(C/R^j)^5 := by
        dsimp [D]; rw [div_pow,← pow_mul,← pow_mul,mul_comm 5 j]; ring
      rw [he]
      gcongr
      exact hLow j
    have hAhi (j : ℕ) : ‖a (N+j)-z‖≤‖a N-z‖/K^j := by
      induction j with
      | zero=>simp
      | succ j ih=>
        have hh := hRec (N+j) (by omega)
        rw [pow_succ,← div_div]
        change ‖a (N+(j+1))-z‖≤_
        rw [← Nat.add_assoc]
        exact (le_div_iff₀ hK0).2 (by linarith)
    let S := ‖a N-z‖*(R^5)^N/D
    have hS (j : ℕ) : (K/(R^5))^j≤S := by
      have hlo := (hAlo (N+j)).trans (hAhi j)
      rw [pow_add,div_le_div_iff₀ (by positivity) (pow_pos hK0 _)] at hlo
      rw [div_pow]
      dsimp [S]
      rw [div_le_div_iff₀ (pow_pos (pow_pos hR0 _) _) hD0]
      simpa [mul_comm (K^j) D,mul_assoc] using hlo
    have hR5 : 0<R^5 := pow_pos hR0 _
    have hgt : 1<K/(R^5) := (lt_div_iff₀ hR5).2 (by simpa using hKR)
    obtain ⟨j,hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hgt).eventually_gt_atTop S).exists
    exact (not_lt_of_ge (hS j)) hj
  by_contra! hbad
  have hC : Continuous (fun R : ℝ=>R^5) := by fun_prop
  obtain ⟨ε,hε,hεall⟩ := Metric.eventually_nhds_iff_ball.1
    (hC.continuousAt.tendsto.eventually (Iio_mem_nhds hbad))
  let R := L+ε/2
  have hR : L<R := by dsimp [R];linarith
  have hRin : R∈ball L ε := by
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (by dsimp [R];linarith)]
    dsimp [R];linarith
  exact (not_lt_of_ge (hExp R hR)) (hεall R hRin)

end GeneralMultibrot.BoundaryMarkMultiplier

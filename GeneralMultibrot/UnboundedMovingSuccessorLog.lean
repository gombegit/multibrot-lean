/- Uniform exact logarithmic successor transfer, with exponent identity
retained from the already checked normalized inverse. -/
module
public import GeneralMultibrot.UnboundedParentChildStrip
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedMovingSuccessorLog
set_option maxHeartbeats 1400000
theorem uniform_parent_log_transfer_exp {m : ℕ} (hm : 0<m)
    {δ l M t : ℝ} (hδ : 0<δ) (hl : 0<l) (hM : 0<M) (ht : 0<t) :
    ∃ η C : ℝ,0<η ∧ 0<C ∧ η≤t ∧
      ∀ (k : ℕ),2≤k→∀ (ζ : ℂ),‖ζ‖=1→
      ∀ Ψ P I : ℂ→ℂ,∀ S : ℝ,0<S →
      AnalyticAt ℂ Ψ ζ → deriv Ψ ζ≠0 → P 1=Ψ ζ →
      AnalyticOnNhd ℂ P (ball (1:ℂ) t) →
      (∀ μ∈closedBall (1:ℂ) t,‖P μ-P 1‖≤M*S*‖μ-1‖) →
      l*S≤‖deriv P 1‖ →
      (k:ℂ)^2*(m:ℂ)*deriv P 1= -ζ*deriv Ψ ζ →
      AnalyticOnNhd ℂ I (ball (Ψ ζ) (δ*‖deriv Ψ ζ‖/(4*k))) →
      I (Ψ ζ)=ζ →
      (∀ a∈ball (Ψ ζ) (δ*‖deriv Ψ ζ‖/(4*k)),
        Ψ (I a)=a ∧ ‖I a-ζ‖≤2*‖a-Ψ ζ‖/‖deriv Ψ ζ‖) →
      (∀ᶠ w in 𝓝 ζ,I (Ψ w)=w) →
      ∃ Z : ℂ→ℂ,AnalyticOnNhd ℂ Z (ball 1 η) ∧ Z 1=0 ∧ deriv Z 1= -1 ∧
        (∀ μ∈ball (1:ℂ) η,
          Ψ (I (P μ))=P μ ∧
          Z μ=(m:ℂ)*(k:ℂ)^2*Complex.log (I (P μ)/ζ) ∧
          ‖Z μ‖≤C*‖μ-1‖ ∧
          (Z μ).re=(m:ℝ)*(k:ℝ)^2*Real.log ‖I (P μ)‖ ∧
          Complex.exp (Z μ/((m:ℂ)*(k:ℂ)^2))=I (P μ)/ζ) := by
  let A := M/l
  have hA : 0<A := div_pos hM hl
  let η := min t (min (δ/(8*A)) (1/(4*A)))
  have hη : 0<η := lt_min ht (lt_min (by positivity) (by positivity))
  have hηt : η≤t := min_le_left _ _
  have hη1 : η≤δ/(8*A) := (min_le_right t _).trans (min_le_left _ _)
  have hη2 : η≤1/(4*A) := (min_le_right t _).trans (min_le_right _ _)
  let C := 3*(m:ℝ)*A
  have hC : 0<C := by dsimp [C];have hm' : 0<(m:ℝ) := Nat.cast_pos.2 hm;positivity
  refine ⟨η,C,hη,hC,hηt,?_⟩
  intro k hk ζ hζ Ψ P I S hS hΨ hΨne hP0 hP hLip hL hSat hI hI0 hInv hIL
  let E := ‖deriv Ψ ζ‖
  have hE : 0<E := norm_pos_iff.2 hΨne
  have hkR : 0<(k:ℝ) := Nat.cast_pos.2 (by omega)
  have hk1 : 1≤(k:ℝ) := by exact_mod_cast (show 1≤k by omega)
  have hmR : 1≤(m:ℝ) := by exact_mod_cast hm
  have hmRpos : 0<(m:ℝ) := zero_lt_one.trans_le hmR
  have hζne : ζ≠0 := norm_ne_zero_iff.1 (hζ ▸ one_ne_zero)
  have hSatN := congrArg norm hSat
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_natCast,norm_mul,norm_neg,hζ,one_mul] at hSatN
  change (k:ℝ)^2*(m:ℝ)*‖deriv P 1‖=E at hSatN
  have hscale : (k:ℝ)^2*(l*S)≤E := by
    have hh : ‖deriv P 1‖≤(m:ℝ)*‖deriv P 1‖ := by nlinarith [mul_nonneg (sub_nonneg.2 hmR) (norm_nonneg (deriv P 1))]
    calc
      _≤(k:ℝ)^2*((m:ℝ)*‖deriv P 1‖) := mul_le_mul_of_nonneg_left (hL.trans hh) (sq_nonneg _)
      _=E := by rw [← hSatN];ring
  have hratio : M*S≤A*E/(k:ℝ)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hkR)).2
    dsimp [A]
    -- Normalize by the positive l.
    have hh := mul_le_mul_of_nonneg_left hscale hM.le
    calc
      M*S*(k:ℝ)^2=(M*((k:ℝ)^2*(l*S)))/l := by field_simp <;> ring
      _≤(M*E)/l := div_le_div_of_nonneg_right hh hl.le
      _=M/l*E := by ring
  let V := ball (Ψ ζ) (δ*E/(4*k))
  have hVr : 0<δ*E/(4*(k:ℝ)) := by positivity
  have hV : ∀ μ∈ball (1:ℂ) η,P μ∈V := by
    intro μ hμ
    have hμn := mem_ball_iff_norm.1 hμ
    have hμt : μ∈closedBall (1:ℂ) t := ball_subset_closedBall (ball_subset_ball hηt hμ)
    have hh := hLip μ hμt
    rw [hP0] at hh
    apply mem_ball_iff_norm.2
    calc
      _≤M*S*‖μ-1‖ := hh
      _≤(A*E/(k:ℝ)^2)*‖μ-1‖ := mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
      _<(A*E/(k:ℝ)^2)*(δ/(8*A)) :=
        mul_lt_mul_of_pos_left (hμn.trans_le hη1) (by positivity)
      _=δ*E/(8*(k:ℝ)^2) := by field_simp <;> ring
      _≤δ*E/(4*(k:ℝ)) := by
        exact div_le_div_of_nonneg_left (by positivity)
          (by positivity : 0<4*(k:ℝ)) (by nlinarith [mul_nonneg hkR.le (sub_nonneg.2 hk1)])
  let Q := fun μ=>I (P μ)/ζ
  have hQ : AnalyticOnNhd ℂ Q (ball (1:ℂ) η) := fun μ hμ=>
    ((hI (P μ) (hV μ hμ)).comp (hP μ (ball_subset_ball hηt hμ))).fun_div analyticAt_const hζne
  have hQ0 : Q 1=1 := by dsimp [Q];rw [hP0,hI0,div_self hζne]
  have hQbound : ∀ μ∈ball (1:ℂ) η,‖Q μ-1‖≤2*A*‖μ-1‖/(k:ℝ)^2 := by
    intro μ hμ
    have hμt : μ∈closedBall (1:ℂ) t := ball_subset_closedBall (ball_subset_ball hηt hμ)
    have hB := (hInv (P μ) (hV μ hμ)).2
    have hh := hLip μ hμt
    rw [hP0] at hh
    dsimp [Q]
    rw [show I (P μ)/ζ-1=(I (P μ)-ζ)/ζ by field_simp,norm_div,hζ,div_one]
    calc
      _≤2*‖P μ-Ψ ζ‖/E := hB
      _≤2*(M*S*‖μ-1‖)/E := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) hE.le
      _≤2*((A*E/(k:ℝ)^2)*‖μ-1‖)/E :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hratio (norm_nonneg _)) (by norm_num)) hE.le
      _=2*A*‖μ-1‖/(k:ℝ)^2 := by field_simp
  have hQhalf : ∀ μ∈ball (1:ℂ) η,‖Q μ-1‖≤1/2 := by
    intro μ hμ
    have hh := (mem_ball_iff_norm.1 hμ).le.trans hη2
    have hK2 : 1≤(k:ℝ)^2 := by nlinarith
    calc
      _≤2*A*‖μ-1‖/(k:ℝ)^2 := hQbound μ hμ
      _≤2*A*‖μ-1‖ := div_le_self (by positivity) hK2
      _≤2*A*(1/(4*A)) := mul_le_mul_of_nonneg_left hh (by positivity)
      _=1/2 := by field_simp <;> ring
  have hQslit : ∀ μ∈ball (1:ℂ) η,Q μ∈Complex.slitPlane := by
    intro μ hμ
    have hre := Complex.abs_re_le_norm (Q μ-1)
    rw [Complex.sub_re,Complex.one_re] at hre
    exact Or.inl (by linarith [neg_le_abs ((Q μ).re-1),hQhalf μ hμ])
  let Z := fun μ=>(m:ℂ)*(k:ℂ)^2*Complex.log (Q μ)
  have hZ : AnalyticOnNhd ℂ Z (ball (1:ℂ) η) := fun μ hμ=>
    analyticAt_const.fun_mul ((hQ μ hμ).clog (hQslit μ hμ))
  have hZ0 : Z 1=0 := by dsimp [Z];rw [hQ0,Complex.log_one,mul_zero]
  have hIa : AnalyticAt ℂ I (Ψ ζ) := hI _ (mem_ball_self hVr)
  have hId : deriv I (Ψ ζ)*deriv Ψ ζ=1 := by
    have he : I ∘ Ψ =ᶠ[𝓝 ζ] (id:ℂ→ℂ) := hIL
    have h := ((hIa.differentiableAt.hasDerivAt.comp ζ hΨ.differentiableAt.hasDerivAt).congr_of_eventuallyEq he.symm).deriv
    simpa using h.symm
  have hQd' : HasDerivAt Q (deriv I (Ψ ζ)*deriv P 1/ζ) 1 := by
    have hI' : HasDerivAt I (deriv I (Ψ ζ)) (P 1) := hP0.symm ▸ hIa.differentiableAt.hasDerivAt
    exact (hI'.comp 1 (hP 1 (mem_ball_self ht)).differentiableAt.hasDerivAt).div_const ζ
  have hlog : HasDerivAt Complex.log 1 (Q 1) := by
    rw [hQ0]
    simpa using Complex.hasDerivAt_log (show (1:ℂ)∈Complex.slitPlane from Or.inl (by norm_num))
  have hZd := ((hlog.comp 1 hQd').const_mul ((m:ℂ)*(k:ℂ)^2)).deriv
  have hZd' : deriv Z 1= -1 := by
    change deriv Z 1=((m:ℂ)*(k:ℂ)^2)*(1*(deriv I (Ψ ζ)*deriv P 1/ζ)) at hZd
    rw [hZd,one_mul,← mul_div_assoc]
    apply (div_eq_iff hζne).2
    have h := congrArg (fun x : ℂ=>deriv I (Ψ ζ)*x) hSat
    linear_combination h - ζ*hId
  refine ⟨Z,hZ,hZ0,hZd',?_⟩
  intro μ hμ
  have hInv' := (hInv (P μ) (hV μ hμ)).1
  refine ⟨hInv',rfl,?_,?_,?_⟩
  · have hlogBound : ‖Complex.log (Q μ)‖≤(3/2:ℝ)*‖Q μ-1‖ := by
      have h := Complex.norm_log_one_add_half_le_self (hQhalf μ hμ)
      rw [show 1+(Q μ-1)=Q μ by ring] at h
      exact h
    dsimp [Z]
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
    calc
      _≤((m:ℝ)*(k:ℝ)^2)*((3/2:ℝ)*‖Q μ-1‖) :=
        mul_le_mul_of_nonneg_left hlogBound (by positivity)
      _≤((m:ℝ)*(k:ℝ)^2)*((3/2:ℝ)*(2*A*‖μ-1‖/(k:ℝ)^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hQbound μ hμ) (by norm_num)) (by positivity)
      _=C*‖μ-1‖ := by dsimp [C];field_simp <;> ring
  · dsimp [Z,Q]
    have hre : (((m:ℂ)*(k:ℂ)^2):ℂ).re=(m:ℝ)*(k:ℝ)^2 := by
      rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
    have him : (((m:ℂ)*(k:ℂ)^2):ℂ).im=0 := by
      rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_im]
    rw [Complex.mul_re,hre,him,zero_mul,sub_zero,Complex.log_re,norm_div,hζ,div_one]


  · have hQne : Q μ≠0 := Complex.slitPlane_ne_zero (hQslit μ hμ)
    have hScale : ((m:ℂ)*(k:ℂ)^2)≠0 := mul_ne_zero (Nat.cast_ne_zero.2 hm.ne') (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega)))
    unfold Z
    rw [mul_div_cancel_left₀ _ hScale,Complex.exp_log hQne]

end GeneralMultibrot.UnboundedMovingSuccessorLog

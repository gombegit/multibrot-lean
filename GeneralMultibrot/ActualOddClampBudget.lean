/- Explicit degree-independent subpower budget for actual odd-frame
capture: the fixed Q^{-1/4}/2 multiplier clamp stays inside the genuine
captured affine cap, and the true exponential-square-root length is
subpower for all sufficiently large Q. -/
module
public import GeneralMultibrot.UnboundedCanonicalClampedCopy
public import GeneralMultibrot.ActualOddSatelliteSeparation
public import GeneralMultibrot.ActualContainOddFrameLoop
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualOddClampBudget
set_option maxHeartbeats 2000000

lemma eventual_sqrtlog_subpower {A β:ℝ}(hA:0≤A)(hβ:0<β):
    ∃Q₀:ℕ,10≤Q₀∧∀Q:ℕ,Q₀≤Q→Real.exp (A*Real.sqrt (Real.log (10*(Q:ℝ))))≤(Q:ℝ)^β:=by
  obtain ⟨N,hN⟩:=exists_nat_ge (Real.exp (2*(A/β)^2))
  let Q₀:=max 10 N
  refine ⟨Q₀,le_max_left _ _,?_⟩
  intro Q hQ
  have hQR:10≤(Q:ℝ):=by exact_mod_cast ((le_max_left 10 N).trans hQ)
  have hQ0:0<(Q:ℝ):=by linarith
  have hLog:2*(A/β)^2≤Real.log (Q:ℝ):=by
    calc _=Real.log (Real.exp (2*(A/β)^2)):= (Real.log_exp _).symm
      _≤_:=Real.log_le_log (Real.exp_pos _) (hN.trans (by exact_mod_cast ((le_max_right 10 N).trans hQ)))
  let L:=Real.log (Q:ℝ)
  have hL:0≤L:=Real.log_nonneg (by linarith)
  have hL₂:0≤Real.log (10*(Q:ℝ)):=Real.log_nonneg (by nlinarith)
  have hLg:Real.log (10*(Q:ℝ))≤2*L:=by
    rw [Real.log_mul (by norm_num: (10:ℝ)≠0) hQ0.ne']
    dsimp [L]
    linarith [Real.log_le_log (by norm_num:0<(10:ℝ)) hQR]
  have hLL:2*A^2≤β^2*L:=by
    have :=mul_le_mul_of_nonneg_left hLog (sq_nonneg β)
    dsimp [L]
    field_simp [hβ.ne'] at this
    nlinarith
  have hSquare:(A*Real.sqrt (Real.log (10*(Q:ℝ))))^2≤(β*L)^2:=by
    rw [mul_pow,Real.sq_sqrt hL₂,mul_pow]
    have h1:=mul_le_mul_of_nonneg_left hLg (sq_nonneg A)
    have h2:=mul_le_mul_of_nonneg_right hLL hL
    nlinarith
  have hRoot:A*Real.sqrt (Real.log (10*(Q:ℝ)))≤β*L:=le_of_sq_le_sq hSquare (by positivity)
  rw [Real.rpow_def_of_pos hQ0]
  apply Real.exp_le_exp.2
  simpa only [L,mul_comm β _] using hRoot

lemma actual_odd_clamp_budget {D A T t:ℝ}(hD:0<D)(hA:0<A)(hT:0<T)(ht:0<t):
    ∃Q₀:ℕ,1≤Q₀∧∀Q:ℕ,Q₀≤Q→∀ε:ℝ,0<ε→
      Real.log (16/ε)≤T*Real.sqrt (Real.log (10*(Q:ℝ)))→
      (Q:ℝ)^(-(1/4:ℝ))/2<t ∧
      D*((Q:ℝ)^(-(1/4:ℝ))/2)≤ε/16 ∧
      Real.exp (A*Real.sqrt (Real.log (10*(Q:ℝ))))≤(Q:ℝ)^(1/10:ℝ):=by
  obtain ⟨N₁,hN₁,h₁⟩:=eventual_sqrtlog_subpower hA.le (by norm_num:0<(1/10:ℝ))
  obtain ⟨N₂,hN₂,h₂⟩:=eventual_sqrtlog_subpower hT.le (by norm_num:0<(1/8:ℝ))
  obtain ⟨N₃,h₃⟩:=UnboundedQuantitative.eventual_rpow_strict_comparison (K:=D/2) (α:=1/8) (β:=1/4) (by norm_num)
  obtain ⟨N₄,h₄⟩:=UnboundedQuantitative.eventual_rpow_strict_comparison (K:=1/(2*t)) (α:=0) (β:=1/4) (by norm_num)
  let N:=max 1 (max N₁ (max N₂ (max N₃ N₄)))
  refine ⟨N,le_max_left _ _,?_⟩
  intro Q hQ ε hε hE
  have hQ1:1≤Q:=(le_max_left 1 _).trans hQ
  have hQR:1≤(Q:ℝ):=by exact_mod_cast hQ1
  have hQ0:0<(Q:ℝ):=by linarith
  have hQN:max N₁ (max N₂ (max N₃ N₄))≤Q:=(le_max_right 1 _).trans hQ
  have hQ1':N₁≤Q:=(le_max_left _ _).trans hQN
  have hQ2':N₂≤Q:=(le_max_left _ _).trans ((le_max_right _ _).trans hQN)
  have hQ3':N₃≤Q:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQN))
  have hQ4':N₄≤Q:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQN))
  refine ⟨?_,?_,h₁ Q hQ1'⟩
  · have h:=h₄ Q hQ4'
    simp only [neg_zero,Real.rpow_zero] at h
    have h':((Q:ℝ)^(-(1/4:ℝ)))/(2*t)<1:=by rw [div_eq_mul_inv,mul_comm];simpa only [one_div] using h
    have hh:((Q:ℝ)^(-(1/4:ℝ)))<2*t:=by simpa only [one_mul] using (div_lt_iff₀ (show 0<2*t by positivity)).1 h'
    linarith
  · have hE' := (Real.exp_le_exp.2 hE).trans (h₂ Q hQ2')
    rw [Real.exp_log (by positivity:0<16/ε)] at hE'
    have hεQ:1/(Q:ℝ)^(1/8:ℝ)≤ε/16:=by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hQ0 _) (by norm_num)]
      have h:= (div_le_iff₀ hε).1 hE'
      nlinarith
    apply le_trans _ hεQ
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hQ0 _),show D*((Q:ℝ)^(-(1/4:ℝ))/2)*(Q:ℝ)^(1/8:ℝ)=(D/2)*((Q:ℝ)^(-(1/8:ℝ))) by rw [show -(1/8:ℝ)= -(1/4:ℝ)+1/8 by ring,Real.rpow_add hQ0];ring]
    have h:=h₃ Q hQ3'
    have hh:=mul_le_mul_of_nonneg_right h.le (Real.rpow_nonneg hQ0.le (1/8:ℝ))
    rw [mul_assoc,←Real.rpow_add hQ0,show -(1/4:ℝ)+1/8= -(1/8:ℝ) by ring,←Real.rpow_add hQ0,show -(1/8:ℝ)+1/8=0 by ring,Real.rpow_zero] at hh
    exact hh
end GeneralMultibrot.ActualOddClampBudget

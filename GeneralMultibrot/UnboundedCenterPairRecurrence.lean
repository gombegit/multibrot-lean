/- Copyright (c) 2026 Kaarel Kurik and contributors. Apache-2.0.
Numerical shortening recurrence and uniform chain induction from
Centers.lean, Section 10.7. Physical passage and shortening lemmas
are still explicit inputs, not replaced by this scalar argument. -/
module
public import GeneralMultibrot.UnboundedArcDerivativeSum

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace GeneralMultibrot.UnboundedCenterPairRecurrence
set_option maxHeartbeats 2000000

/-- `τ = ⌈B₀ (log (2K) + log L)⌉` of Proposition 9.5 -/
noncomputable def tau (B₀ L K : ℝ) : ℕ := ⌈B₀ * (Real.log (2 * K) + Real.log L)⌉₊

lemma tau_le {B₀ L K : ℝ} (hB : 0 ≤ B₀) (hL : 1 ≤ L) (hK : 2 ≤ K) (hLK : L ≤ K) :
    2 * (tau B₀ L K : ℝ) + 1 ≤ (6 * B₀ + 5) * Real.log K := by
  have hK0 : 0 < K := by linarith
  have h1 : Real.log 2 ≤ Real.log K := Real.log_le_log two_pos hK
  have h2 : Real.log L ≤ Real.log K := Real.log_le_log (by linarith) hLK
  have h3 : 0 ≤ Real.log L := Real.log_nonneg hL
  have h4 := Real.log_two_gt_d9
  have h5 : Real.log (2 * K) = Real.log 2 + Real.log K := Real.log_mul two_ne_zero hK0.ne'
  have h6 : (tau B₀ L K : ℝ) < B₀ * (Real.log (2 * K) + Real.log L) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hB (by rw [h5]; linarith))
  have h7 : B₀ * (Real.log (2 * K) + Real.log L) ≤ B₀ * (3 * Real.log K) := mul_le_mul_of_nonneg_left (by linarith) hB
  nlinarith

/-- The choice of `D_⋆`: for `K > D_⋆ L` the bound (9.5) is at most `max (D_⋆ L) (K^{3/4})`. -/
lemma shorten_le {C L K : ℝ} (hC : 1 ≤ C) (hL : 1 ≤ L) (hK : (2 * C) ^ 4 * L < K) :
    C * (L + Real.sqrt K) ≤ max ((2 * C) ^ 4 * L) (Real.exp (3 / 4 * Real.log K)) := by
  set q := Real.exp (1 / 4 * Real.log K) with hq
  have h1 : (1 : ℝ) ≤ (2 * C) ^ 4 := one_le_pow₀ (by linarith)
  have hK0 : 0 < K := by nlinarith
  have hq0 : 0 < q := Real.exp_pos _
  have h4 : q ^ 4 = K := by rw [hq, ← Real.exp_nat_mul]; push_cast; ring_nf; rw [Real.exp_log hK0]
  have h3 : Real.exp (3 / 4 * Real.log K) = q ^ 3 := by rw [hq, ← Real.exp_nat_mul]; push_cast; ring_nf
  have h2 : Real.sqrt K = q ^ 2 := by rw [← h4, show q ^ 4 = (q ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h5 : 2 * C ≤ q := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hq0.le ?_
    rw [h4]; nlinarith
  rw [h3, h2]
  have h6 : C * q ^ 2 ≤ q ^ 3 / 2 := by nlinarith [sq_nonneg q, mul_le_mul_of_nonneg_right h5 (sq_nonneg q)]
  have h8 : 2 * C ≤ (2 * C) ^ 4 := by nlinarith [one_le_pow₀ (n := 3) (by linarith : (1 : ℝ) ≤ 2 * C)]
  have h7 : C * L ≤ (2 * C) ^ 4 * L / 2 := by nlinarith
  have := le_max_left ((2 * C) ^ 4 * L) (q ^ 3)
  have := le_max_right ((2 * C) ^ 4 * L) (q ^ 3)
  nlinarith

/-- **The iteration in the proof of Proposition 10.7.** `Bd K x₁` stands for "every pair has length at most `K` at every depth
between `n x₁` and `n x`". The turns discarded are at most `4 (6 B₀ + 5)` times the logarithm of the first bound. -/
lemma iterate {C B₀ L x : ℝ} (hC : 1 ≤ C) (hB : 0 ≤ B₀) (hL : 1 ≤ L) {Bd : ℝ → ℝ → Prop}
    (hstep : ∀ K x₁ : ℝ, 2 ≤ K → 0 ≤ x₁ → x₁ < x → Bd K x₁ → Bd (C * (L + Real.sqrt K)) (x₁ + 2 * tau B₀ L K + 1))
    (hmono : ∀ K K' x₁ : ℝ, K ≤ K' → Bd K x₁ → Bd K' x₁) (m : ℕ) :
    ∀ K x₁ : ℝ, 0 < K → 0 ≤ x₁ → Bd K x₁ → Real.log K ≤ (4 / 3) ^ m * Real.log 2 →
      x₁ + 4 * (6 * B₀ + 5) * max 0 (Real.log K) < x →
      ∃ x₂, x₁ ≤ x₂ ∧ x₂ ≤ x₁ + 4 * (6 * B₀ + 5) * max 0 (Real.log K) ∧ Bd ((2 * C) ^ 4 * L) x₂ := by
  have hD : (16 : ℝ) ≤ (2 * C) ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ (2 * C) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have hDL : 16 ≤ (2 * C) ^ 4 * L := by nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  induction m with
  | zero =>
    intro K x₁ hK hx hB1 hm hs
    refine ⟨x₁, le_rfl, by have := le_max_left 0 (Real.log K); nlinarith, hmono _ _ _ ?_ hB1⟩
    have : K ≤ 2 := (Real.log_le_log_iff hK two_pos).1 (by simpa using hm)
    linarith
  | succ m ih =>
    intro K x₁ hK hx hB1 hm hs
    rcases le_or_gt K ((2 * C) ^ 4 * L) with h | h
    · exact ⟨x₁, le_rfl, by have := le_max_left 0 (Real.log K); nlinarith, hmono _ _ _ h hB1⟩
    have hK2 : 2 ≤ K := by linarith
    have hLK : L ≤ K := by nlinarith
    have hT : 0 < Real.log K := Real.log_pos (by linarith)
    rw [max_eq_right hT.le] at hs ⊢
    have ht := tau_le hB hL hK2 hLK
    have hx1 : x₁ < x := by nlinarith
    have h2 := hstep K x₁ hK2 hx hx1 hB1
    have hτ0 : (0 : ℝ) ≤ tau B₀ L K := Nat.cast_nonneg _
    rcases le_total (Real.exp (3 / 4 * Real.log K)) ((2 * C) ^ 4 * L) with h3 | h3
    · refine ⟨_, by linarith, ?_, hmono _ _ _ ((shorten_le hC hL h).trans (max_le le_rfl h3)) h2⟩
      nlinarith
    · obtain ⟨x₂, h4, h5, h6⟩ := ih (Real.exp (3 / 4 * Real.log K)) _ (Real.exp_pos _) (by linarith)
        (hmono _ _ _ ((shorten_le hC hL h).trans (max_le h3 le_rfl)) h2) (by
          rw [Real.log_exp]; rw [pow_succ] at hm; linarith) (by
          rw [Real.log_exp, max_eq_right (by positivity)]; nlinarith)
      rw [Real.log_exp, max_eq_right (by positivity)] at h5
      exact ⟨x₂, by linarith, by nlinarith, h6⟩

/-- `x` survives: `1 + L²/2 + A (L + log (2 + x)) < x` for all `x ≥ L²` if `L` is large. -/
lemma survives (A : ℝ) (hA : 0 ≤ A) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L x : ℝ, L₀ ≤ L → L ^ 2 ≤ x →
    1 + L ^ 2 / 2 + A * (L + Real.log (2 + x)) < x := by
  refine ⟨100 * (A + 1), by linarith, fun L x hL hx => ?_⟩
  have hL0 : 100 ≤ L := by linarith
  have hx0 : 0 < 2 + x := by nlinarith
  -- `log (2 + x) ≤ 2 sqrt (2 + x)`
  set s := Real.sqrt (2 + x) with hs
  have hs2 : s ^ 2 = 2 + x := Real.sq_sqrt hx0.le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hLs : L ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  have hlog : Real.log (2 + x) ≤ 2 * s := by
    rw [← hs2, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show 0 < s by linarith)
    push_cast; linarith
  have h1 : A * (L + Real.log (2 + x)) ≤ A * (3 * s) := mul_le_mul_of_nonneg_left (by linarith) hA
  have h2 : A * (3 * s) ≤ s ^ 2 / 25 := by nlinarith
  nlinarith

/-- the first bound of the proof: `C₁₅ (2 + k + kx)^{C₁₅} e^{C₁₅ D L} ≤ (10p(2+x))^{E₁}` with `E₁ = C₁₅ (D + 2)` -/
lemma first_bound {C D : ℝ} (hC : 2 ≤ C) (hD : 0 ≤ D) {p k : ℕ} (hk : 2 ≤ k) (hkp : k ≤ p) {x u : ℝ} (hx : 0 ≤ x) (hu0 : 0 ≤ u)
    (hu : u ≤ k * x) : C * (2 + k + u) ^ C * Real.exp (C * (D * Real.log (10*(p:ℝ)))) ≤ Real.exp (C * (D + 2) * (Real.log (10*(p:ℝ)) + Real.log (2 + x))) := by
  have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hp0 : (k : ℝ) ≤ p := by exact_mod_cast hkp
  have hlx : 0 ≤ Real.log (2 + x) := Real.log_nonneg (by linarith)
  have h1 : Real.log (2 + k + u) ≤ Real.log (10*(p:ℝ)) + Real.log (2 + x) := by
    rw [ ← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have h2 : C ≤ Real.exp (C * (Real.log (10*(p:ℝ)) + Real.log (2 + x))) := by
    have h3 : 1 ≤ Real.log (10*(p:ℝ)) := by
      have := Real.exp_one_lt_d9
      rw [ Real.le_log_iff_exp_le (by linarith)]; linarith
    have h4 := Real.add_one_le_exp (C * (Real.log (10*(p:ℝ)) + Real.log (2 + x)))
    nlinarith
  have h5 : (2 + k + u) ^ C = Real.exp (C * Real.log (2 + k + u)) := by
    rw [Real.rpow_def_of_pos (by linarith), mul_comm]
  rw [h5]
  calc _ ≤ Real.exp (C * (Real.log (10*(p:ℝ)) + Real.log (2 + x))) * Real.exp (C * (Real.log (10*(p:ℝ)) + Real.log (2 + x))) * Real.exp (C * (D * Real.log (10*(p:ℝ)))) := by
        gcongr
    _ = Real.exp (C * (2 * (Real.log (10*(p:ℝ)) + Real.log (2 + x)) + D * Real.log (10*(p:ℝ)))) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [mul_nonneg hD hlx])


/-- Genuine uniform induction mechanism for pair-length estimates
along arbitrary satellite words, in normalized depth.  The physical
passage hypothesis is exactly the single-step exponential loss in
Proposition 10.7. The shortening operation restores O(log p) before
any further extension. No bound accumulates with word length. -/
theorem uniform_chain_bound {C C₁₅ B₀:ℝ} (hC:1≤C) (hC₁₅:2≤C₁₅)
    (hB₀:0≤B₀):
    ∃ L₀:ℝ,1≤L₀∧∀ (L:ℝ),L₀≤L→
      ∀ (Bound:List ℕ→ℝ→ℝ→Prop),
      (∀ w x K K',K≤K'→Bound w x K→Bound w x K')→
      (∀ x:ℝ,L^2≤x→Bound [] x ((2*C)^4*L))→
      (∀ w (k:ℕ),2≤k→(∀ j∈w,2≤j)→
        (∀ x:ℝ,L^2≤x→Bound w x ((2*C)^4*L))→
        ∀ x x':ℝ,L^2≤x→1+L^2/k≤x'→x'≤x→
        Bound (k::w) x' (Real.exp (C₁₅*((2*C)^4+2)*(L+Real.log (2+x)))))→
      (∀ w (k:ℕ),2≤k→(∀ j∈w,2≤j)→
        ∀ K x₁ x₂:ℝ,2≤K→0≤x₁→x₁<x₂→
        (∀ x':ℝ,x₁≤x'→x'≤x₂→Bound (k::w) x' K)→
        ∀ x':ℝ,x₁+2*tau B₀ L K+1≤x'→x'≤x₂→
        Bound (k::w) x' (C*(L+Real.sqrt K)))→
      ∀ w:List ℕ,(∀ j∈w,2≤j)→∀ x:ℝ,L^2≤x→Bound w x ((2*C)^4*L):=by
  set D:=(2*C)^4 with hD
  set A:=4*(6*B₀+5)*(C₁₅*(D+2)) with hA
  have hA0:0≤A:=by positivity
  obtain ⟨L₀,hL₀,hsurv⟩:=survives A hA0
  refine ⟨L₀,hL₀,?_⟩
  intro L hL Bound hmono hbase hpass hshort w
  have hL1:=hL₀.trans hL
  induction w with
  | nil=>exact fun _ x hx=>hbase x hx
  | cons k w ih=>
    intro hw x hx
    have hk:2≤k:=hw k (List.mem_cons_self)
    have hw':∀ j∈w,2≤j:=fun j hj=>hw j (List.mem_cons_of_mem _ hj)
    have hk0:(2:ℝ)≤k:=by exact_mod_cast hk
    set E:=C₁₅*(D+2)*(L+Real.log (2+x)) with hE
    have hx0:0≤x:=(sq_nonneg _).trans hx
    have hlog:0≤Real.log (2+x):=Real.log_nonneg (by linarith)
    have hE0:0≤E:=by positivity
    have hfirst:∀ x':ℝ,1+L^2/k≤x'→x'≤x→Bound (k::w) x' (Real.exp E):=
      fun x' h1 h2=>hpass w k hk hw' (ih hw') x x' hx h1 h2
    set Bd:ℝ→ℝ→Prop:=fun K x₁=>∀ x':ℝ,x₁≤x'→x'≤x→Bound (k::w) x' K
    have hx1:0≤1+L^2/k:=by positivity
    have hx1':1+L^2/k≤1+L^2/2:=by gcongr
    have hsx:=hsurv L x hL hx
    obtain ⟨m,hm⟩:∃ m:ℕ,E≤(4/3)^m*Real.log 2:=by
      obtain ⟨m,hm⟩:=pow_unbounded_of_one_lt (E/Real.log 2) (show (1:ℝ)<4/3 by norm_num)
      exact ⟨m,by rw [←div_le_iff₀ (Real.log_pos one_lt_two)];exact hm.le⟩
    have hdis:4*(6*B₀+5)*E=A*(L+Real.log (2+x)):=by rw [hA,hE];ring
    obtain ⟨x₂,_,h2,h3⟩:=iterate hC hB₀ hL1 (Bd:=Bd)
      (fun K x₁ hK h0 hlt h=>hshort w k hk hw' K x₁ x hK h0 hlt h)
      (fun K K' x₁ hK h=>fun x' h1 h2=>hmono _ _ _ _ hK (h x' h1 h2)) m
      (Real.exp E) (1+L^2/k) (Real.exp_pos _) hx1 hfirst
      (by rw [Real.log_exp];exact hm)
      (by rw [Real.log_exp,max_eq_right hE0,hdis];linarith)
    rw [Real.log_exp,max_eq_right hE0,hdis] at h2
    exact h3 x (by linarith) le_rfl

end GeneralMultibrot.UnboundedCenterPairRecurrence

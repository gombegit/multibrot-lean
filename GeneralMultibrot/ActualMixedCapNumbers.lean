/- The actual parent-transfer cap loss for the mixed branch: a target
within Q^-a of the designated child root fits the older physical cap
whose width is at least Q^(-a/2). The tested multiplier clamp also fits
by the same mixed m*(1+ell)/Q budget. -/
module
public import GeneralMultibrot.UnboundedQuantitative
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedQuantitative
namespace GeneralMultibrot.ActualMixedCapNumbers
set_option maxHeartbeats 1300000

theorem actual_mixed_cap_numbers {A L K r e a t:ℝ}
    (hA:0<A)(hL:0<L)(hK:0<K)(hr:0<r)(he:0<e)(ha:0<a)(ht:0<t):
    ∃ D₀ t₀:ℝ,0<D₀∧0<t₀∧∃Q₀:ℕ,∀Q:ℕ,Q₀≤Q→0<Q→
      ∀m:ℝ,1≤m→∀ℓ ε:ℝ,0≤ℓ→0<ε→
      (Q:ℝ)^(-a/2)≤ε/16→D₀*m*(1+ℓ)/Q<ε/16→D₀*m*(1+ℓ)/Q<t₀→
      let ρ:=A*m*(1+ℓ)/Q
      ρ<t∧ L*ρ+(Q:ℝ)^(-a)<r∧K*(L*ρ+(Q:ℝ)^(-a))≤ε/16∧K*(L*ρ+(Q:ℝ)^(-a))<e/2:=by
  let D₀:=1+A*(1+L)*(1+K)*4
  let t₀:=min t (min (r/2) (e/4))
  have hD₀:0<D₀:=by dsimp[D₀];positivity
  have ht₀:0<t₀:=by dsimp[t₀];positivity
  obtain ⟨N₁,hN₁⟩:=eventual_rpow_strict_comparison (K:=2/r) (α:=0) (β:=a) ha
  obtain ⟨N₂,hN₂⟩:=eventual_rpow_strict_comparison (K:=2*K) (α:=a/2) (β:=a) (by linarith)
  obtain ⟨N₃,hN₃⟩:=eventual_rpow_strict_comparison (K:=4*K/e) (α:=0) (β:=a) ha
  refine ⟨D₀,t₀,hD₀,ht₀,max N₁ (max N₂ N₃),?_⟩
  intro Q hQ hQ0 m hm ℓ ε hℓ hε hCap hMargin hCut ρ
  have hQR:0<(Q:ℝ):=by exact_mod_cast hQ0
  have hB:0<m*(1+ℓ)/(Q:ℝ):=by positivity
  have hA0:A≤D₀:=by dsimp[D₀];nlinarith [mul_nonneg hA.le hL.le,mul_nonneg hA.le hK.le,mul_nonneg (mul_nonneg hA.le hL.le) hK.le]
  have hAL:A*L≤D₀:=by dsimp[D₀];nlinarith [mul_nonneg hA.le hL.le,mul_nonneg hA.le hK.le,mul_nonneg (mul_nonneg hA.le hL.le) hK.le]
  have hAK:2*A*L*K≤D₀:=by dsimp[D₀];nlinarith [mul_nonneg hA.le hL.le,mul_nonneg hA.le hK.le,mul_nonneg (mul_nonneg hA.le hL.le) hK.le]
  have hρ:ρ≤D₀*m*(1+ℓ)/Q:=by
    calc ρ=A*(m*(1+ℓ)/Q):=by dsimp[ρ];ring
      _≤D₀*(m*(1+ℓ)/Q):=mul_le_mul_of_nonneg_right hA0 hB.le
      _=_:=by ring
  have hLρ:L*ρ≤D₀*m*(1+ℓ)/Q:=by
    calc _=(A*L)*(m*(1+ℓ)/Q):=by dsimp[ρ];ring
      _≤D₀*(m*(1+ℓ)/Q):=mul_le_mul_of_nonneg_right hAL hB.le
      _=_:=by ring
  have hKLρ:2*K*(L*ρ)≤D₀*m*(1+ℓ)/Q:=by
    calc _=(2*A*L*K)*(m*(1+ℓ)/Q):=by dsimp[ρ];ring
      _≤D₀*(m*(1+ℓ)/Q):=mul_le_mul_of_nonneg_right hAK hB.le
      _=_:=by ring
  have h₁:=hN₁ Q ((le_max_left _ _).trans hQ)
  simp only [neg_zero,Real.rpow_zero] at h₁
  have hNear:(Q:ℝ)^(-a)<r/2:=by
    have h:(2*(Q:ℝ)^(-a))/r<1:=by simpa [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using h₁
    have h':2*(Q:ℝ)^(-a)<r:=by simpa using (div_lt_iff₀ hr).1 h
    linarith
  have h₂:=hN₂ Q (((le_max_left _ _).trans (le_max_right _ _)).trans hQ)
  have hNearC:2*K*(Q:ℝ)^(-a)<ε/16:=h₂.trans_le (by convert hCap using 1 <;> ring)
  have h₃:=hN₃ Q (((le_max_right _ _).trans (le_max_right _ _)).trans hQ)
  simp only [neg_zero,Real.rpow_zero] at h₃
  have hE:K*(Q:ℝ)^(-a)<e/4:=by
    have h:(4*K*(Q:ℝ)^(-a))/e<1:=by simpa [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using h₃
    have h':4*K*(Q:ℝ)^(-a)<e:=by simpa using (div_lt_iff₀ he).1 h
    linarith
  have htC:ρ<t:=(hρ.trans_lt hCut).trans_le (min_le_left _ _)
  have hR:L*ρ<r/2:=(hLρ.trans_lt hCut).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hCapL:2*K*(L*ρ)<ε/16:=hKLρ.trans_lt hMargin
  have hCapE:2*K*(L*ρ)<e/4:=(hKLρ.trans_lt hCut).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨htC,by linarith,by nlinarith,by nlinarith⟩
/-- The true primitive prior normalized attachment has separation
1/((d−1)k). A sufficiently small prior power k≤Q^θ therefore
satisfies the common physical cap log budget, uniformly in all
absolute periods. -/
theorem actual_mixed_prior_separation_budget {d:ℕ}(hd:2≤d){b:ℝ}(hb:0<b):
    ∃ θ:ℝ,0<θ∧θ≤1/100∧∃Q₀:ℕ,∀Q:ℕ,Q₀≤Q→0<Q→
      ∀k:ℕ,2≤k→(k:ℝ)≤(Q:ℝ)^θ→
      Real.log (1/(1/(((d-1:ℕ):ℝ)*(k:ℝ))))≤b*Real.log (10*(Q:ℝ)):=by
  let m:ℝ:=((d-1:ℕ):ℝ)
  have hm:1≤m:=by dsimp[m];exact_mod_cast (show 1≤d-1 by omega)
  let θ:=min (1/100:ℝ) (b/2)
  have hθ:0<θ:=lt_min (by norm_num) (by positivity)
  have hθb:θ≤b/2:=min_le_right _ _
  obtain ⟨N,hN⟩:=exists_nat_ge (Real.exp (2*Real.log m/b))
  refine ⟨θ,hθ,min_le_left _ _,max 1 N,?_⟩
  intro Q hQ hQ0 k hk hkQ
  have hQR:0<(Q:ℝ):=by exact_mod_cast hQ0
  have hkR:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hQ1:1≤(Q:ℝ):=by exact_mod_cast ((le_max_left 1 N).trans hQ)
  have hL:0≤Real.log (Q:ℝ):=Real.log_nonneg hQ1
  have hQlog:2*Real.log m/b≤Real.log (Q:ℝ):=by
    calc _=Real.log (Real.exp (2*Real.log m/b)):= (Real.log_exp _).symm
      _≤_:=Real.log_le_log (Real.exp_pos _) (hN.trans (by exact_mod_cast ((le_max_right 1 N).trans hQ)))
  have hlogk:Real.log (k:ℝ)≤θ*Real.log (Q:ℝ):=by
    have h:=Real.log_le_log hkR hkQ
    rw [Real.log_rpow hQR] at h
    exact h
  have hmL:Real.log m≤b/2*Real.log (Q:ℝ):=by
    have h:= (div_le_iff₀ hb).1 hQlog
    nlinarith
  change Real.log (1/(1/(m*(k:ℝ))))≤_
  rw [one_div_div,div_one,Real.log_mul (by positivity:m≠0) hkR.ne']
  have hL10:Real.log (Q:ℝ)≤Real.log (10*(Q:ℝ)):=Real.log_le_log hQR (by nlinarith)
  linarith [mul_le_mul_of_nonneg_right hθb hL,mul_le_mul_of_nonneg_left hL10 hb.le]
end GeneralMultibrot.ActualMixedCapNumbers

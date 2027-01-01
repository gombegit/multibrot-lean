/- Actual Eq(7.4) and Lemma7.3(b) radial inclusions. The comparison
constants come from true holomorphic motion QI, true inverse based lift,
and the already verified physical circle estimate. -/
module
public import GeneralMultibrot.UnboundedMovingLiftInclusions
public import GeneralMultibrot.ActualMotionCoarseQI
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedMovingLiftInclusions GeneralMultibrot.UnboundedMotionDisplaceAux
open GeneralMultibrot.UnboundedMotionLiftCompare GeneralMultibrot.UnboundedMovingActualStep
open GeneralMultibrot.ActualMotionCircularStrip GeneralMultibrot.Slod
namespace GeneralMultibrot.UnboundedMovingPhysicalLiftInclusions
set_option maxHeartbeats 2100000

/-- Genuine forward and reverse based-disk radial comparisons. The
quantity P may be any larger explicit loss, which permits absorption
into the source exponential-geometric scale. -/
theorem actual_uniform_physical_lift_inclusions {B:ℝ}(hB:1≤B):
    ∃ K:ℝ,∃ q:ℕ,1≤K∧1≤q∧
      ∀ (M:Motion)(W:Finset ℂ)(s α α':ℂ)(P₀ P₁ h:ℂ→ℂ),
      ‖s‖≤1/2→Based (W:Set ℂ)ᶜ α P₀→Based (M.H s '' (W:Set ℂ))ᶜ α' P₁→
      M.H s α=α'→Lift P₀ P₁ (M.H s) h→
      ∀k Q₀ L A₀ a P:ℝ,0<k→1≤Q₀*L*A₀→1≤a→a≤P→
      K*(Q₀*L*A₀)^(q+1)*a^q≤P→
      let b:=Q₀*L*A₀/k
      b≤1/2→
      (∀u:ℂ,‖u‖=1-b→|dD (h u) 0-Real.log (1/b)|≤B)→
      MapsTo h (ball 0 (1-P/k)) (ball 0 (1-a/k))∧
      ∀u∈ball (0:ℂ) 1,h u∈ball (0:ℂ) (1-P/k)→u∈ball (0:ℂ) (1-a/k):=by
  obtain ⟨Cq,hCq,hQI⟩:=actual_motion_QI
  let q:=⌈Cq⌉₊
  have hqR:Cq≤(q:ℝ):=Nat.le_ceil _
  have hq1:1≤q:=by exact_mod_cast (hCq.trans hqR)
  obtain ⟨K,hK,hCircle⟩:=circle_compare q hB
  refine ⟨K,q,hK,hq1,?_⟩
  intro M W s α α' P₀ P₁ h hs hP₀ hP₁ hMα hLift k Q₀ L A₀ a P hk hβ ha haP hP b hb2 hCirc
  have hCompl:∀z,M.H s z∈(M.H s '' (W:Set ℂ))ᶜ↔z∈(W:Set ℂ)ᶜ:=by
    intro z;constructor
    · intro hz hW;exact hz (mem_image_of_mem _ hW)
    · intro hz hw
      obtain ⟨x,hx,he⟩:=hw
      exact hz ((M.H s).injective he ▸ hx)
  obtain ⟨g,hG,hgh,hhg⟩:=hLift.inverse hP₀ hP₁ W.finite_toSet.isClosed.isOpen_compl hCompl hMα
  have hq:∀u∈ball (0:ℂ) 1,∀v∈ball (0:ℂ) 1,
      dD (h u) (h v)≤q*(1+dD u v)∧dD u v≤q*(1+dD (h u) (h v)):=by
    intro u hu v hv
    have hh:=hQI M W s α α' P₀ P₁ h hs hP₀ hP₁ hLift u hu v hv
    have he:dD (h u) (h v)≤Cq*(1+dD u v)∧dD u v≤Cq*(1+dD (h u) (h v)):=by simpa only [dD_eq_dd] using hh
    exact ⟨he.1.trans (mul_le_mul_of_nonneg_right hqR (by linarith [dD_nonneg (mem_ball_zero_iff.1 hu) (mem_ball_zero_iff.1 hv)])),
      he.2.trans (mul_le_mul_of_nonneg_right hqR (by linarith [dD_nonneg (mem_ball_zero_iff.1 (hLift.maps _ hu)) (mem_ball_zero_iff.1 (hLift.maps _ hv))]))⟩
  have hb0:0<b:=div_pos (by linarith) hk
  let ρ:=Real.log (1/b)
  have hExp:Real.exp (-ρ)=b:=by
    dsimp [ρ]
    rw [one_div,Real.log_inv,neg_neg,Real.exp_log hb0]
  have hρ1:Real.exp (-ρ)/B≤b:=by rw [hExp];exact div_le_self hb0.le hB
  have hρ2:b≤B*Real.exp (-ρ):=by rw [hExp];exact le_mul_of_one_le_left hb0.le hB
  have hC:∀u:ℂ,‖u‖=1-b→ρ-B≤dD (h u) 0∧dD (h u) 0≤ρ+B:=by
    intro u hu
    have hc:=abs_le.1 (hCirc u hu)
    dsimp [ρ];constructor<;>linarith
  exact lift_inclusions hCircle (by linarith:0≤K) hk rfl hβ ha haP hP hLift.cont hG.cont
    hLift.maps hG.maps hgh hhg hLift.zero hG.zero hq hb2 hρ1 hρ2 hC

/-- Source power absorption: if the current scale L*A₀ is bounded by
Bδ^m with Bδ≥2, the absolute polynomial loss is bounded by one uniform
power of Bδ*a. The exponent depends only on m and the fixed constants. -/
theorem actual_motion_loss_power {K Q₀:ℝ}(hK:1≤K)(hQ₀:1≤Q₀)(q m:ℕ):
    ∃ CE:ℕ,1≤CE∧∀ Bδ L A₀ a:ℝ,2≤Bδ→1≤L*A₀→L*A₀≤Bδ^m→1≤a→
      a≤(Bδ*a)^CE∧K*(Q₀*L*A₀)^(q+1)*a^q≤(Bδ*a)^CE:=by
  obtain ⟨N,hN⟩:=((tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ)<2)).eventually_ge_atTop (K*Q₀^(q+1))).exists
  let CE:=N+m*(q+1)+q+1
  refine ⟨CE,by dsimp [CE];omega,?_⟩
  intro Bδ L A₀ a hBδ hLA hLA' ha
  have hB0:0≤Bδ:=by linarith
  have ha0:0≤a:=by linarith
  have hB1:1≤Bδ:=by linarith
  have hProd:1≤Bδ*a:=by nlinarith [mul_nonneg (show 0≤Bδ-1 by linarith) (show 0≤a-1 by linarith)]
  have haCE:a≤(Bδ*a)^CE:=by
    calc a≤Bδ*a:=le_mul_of_one_le_left ha0 hB1
      _=(Bδ*a)^1:=by rw [pow_one]
      _≤(Bδ*a)^CE:=pow_le_pow_right₀ hProd (by dsimp [CE];omega)
  refine ⟨haCE,?_⟩
  have hScale:K*Q₀^(q+1)≤Bδ^N:=hN.trans (pow_le_pow_left₀ (by norm_num:0≤(2:ℝ)) hBδ _)
  have hPow:(L*A₀)^(q+1)≤(Bδ^m)^(q+1):=pow_le_pow_left₀ (by linarith:0≤L*A₀) hLA' _
  have hCore:K*(Q₀*L*A₀)^(q+1)*a^q≤Bδ^(N+m*(q+1))*a^q:=by
    rw [mul_assoc Q₀ L A₀,mul_pow]
    calc K*(Q₀^(q+1)*(L*A₀)^(q+1))*a^q=(K*Q₀^(q+1))*((L*A₀)^(q+1))*a^q:=by ring
      _≤Bδ^N*((Bδ^m)^(q+1))*a^q:=by gcongr
      _=Bδ^(N+m*(q+1))*a^q:=by rw [pow_add Bδ N (m*(q+1)),pow_mul Bδ m (q+1)]
  refine hCore.trans ?_
  rw [mul_pow]
  have he1:N+m*(q+1)≤CE:=by dsimp [CE];omega
  have he2:q≤CE:=by dsimp [CE];omega
  exact mul_le_mul (pow_le_pow_right₀ hB1 he1) (pow_le_pow_right₀ ha he2) (by positivity) (by positivity)

end GeneralMultibrot.UnboundedMovingPhysicalLiftInclusions

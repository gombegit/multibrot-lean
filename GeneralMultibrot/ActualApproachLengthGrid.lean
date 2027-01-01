/- Degree-free logarithmic subdivision of an actual near-root
multiplier segment. The available disk radius decreases with
distance to the enlarged multiplier circle, giving polynomial cost. -/
module
public import GeneralMultibrot.ActualMotionFamilyShort
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1600000

def approachGrid (ε r₀:ℝ)(j:ℕ):ℝ:=min 1 (1+ε-(1+ε-r₀)*(3/4:ℝ)^j)

lemma approachGrid_bounds {ε r₀:ℝ}(hε:0<ε)(hr:1/2≤r₀)(hr1:r₀≤1)(i:ℕ):
    approachGrid ε r₀ i∈Icc r₀ 1:=by
  have hq:(3/4:ℝ)^i≤1:=pow_le_one₀ (by norm_num) (by norm_num)
  have hq0:0≤(3/4:ℝ)^i:=by positivity
  unfold approachGrid
  exact ⟨le_min hr1 (by nlinarith [mul_nonneg (show 0≤1+ε-r₀ by linarith) (sub_nonneg.mpr hq)]),min_le_left _ _⟩

lemma approachGrid_zero {ε r₀:ℝ}(hr:r₀≤1):approachGrid ε r₀ 0=r₀:=by
  unfold approachGrid;rw [pow_zero,mul_one,sub_sub_cancel,min_eq_right hr]

lemma approachGrid_step {ε r₀:ℝ}(hε:0<ε)(hε1:ε≤1/2)(hr:1/2≤r₀)(hr1:r₀≤1)(i:ℕ):
    0≤approachGrid ε r₀ (i+1)-approachGrid ε r₀ i ∧
    approachGrid ε r₀ (i+1)-approachGrid ε r₀ i≤min (1/2) (1+ε-approachGrid ε r₀ i)/2:=by
  have hL:0≤1+ε-r₀:=by linarith
  let Q:ℝ:=(3/4:ℝ)^i
  have hQ:0≤Q:=by dsimp [Q];positivity
  have hQ1:Q≤1:=pow_le_one₀ (by norm_num) (by norm_num)
  have hMon:1+ε-(1+ε-r₀)*Q≤1+ε-(1+ε-r₀)*(Q*(3/4)):=by
    nlinarith [mul_nonneg hL hQ]
  unfold approachGrid
  rw [pow_succ]
  change 0≤min 1 (1+ε-(1+ε-r₀)*(Q*(3/4)))-min 1 (1+ε-(1+ε-r₀)*Q)∧
    min 1 (1+ε-(1+ε-r₀)*(Q*(3/4)))-min 1 (1+ε-(1+ε-r₀)*Q)≤
      min (1/2) (1+ε-min 1 (1+ε-(1+ε-r₀)*Q))/2
  refine ⟨sub_nonneg.mpr (min_le_min_left _ hMon),?_⟩
  by_cases ha:1≤1+ε-(1+ε-r₀)*Q
  · rw [min_eq_left ha,min_eq_left (ha.trans hMon),sub_self]
    exact div_nonneg (le_min (by norm_num) (by linarith)) (by norm_num)
  · have ha':1+ε-(1+ε-r₀)*Q≤1:=le_of_not_ge ha
    rw [min_eq_right ha']
    have hM:=min_le_right 1 (1+ε-(1+ε-r₀)*(Q*(3/4)))
    have hB: (1+ε-r₀)*Q≤1:=by
      nlinarith [mul_nonneg hL (show 0≤1-Q by linarith)]
    apply (le_div_iff₀ (by norm_num : 0<(2:ℝ))).2
    refine le_min ?_ ?_ <;> nlinarith

lemma approachGrid_final {ε r₀:ℝ}(hε:0<ε)(hε1:ε≤1/2)(hr:1/2≤r₀)(hr1:r₀≤1):
    ∃ m:ℕ,approachGrid ε r₀ m=1∧(m:ℝ)≤Real.log (1/ε)/Real.log (4/3)+1:=by
  let X:=1/ε
  have hX:1≤X:=(le_div_iff₀ hε).2 (by linarith)
  have hX0:0<X:=by linarith
  have hLog:0<Real.log (4/3):=Real.log_pos (by norm_num)
  let m:=⌈Real.log X/Real.log (4/3)⌉₊
  have hm:(m:ℝ)≤Real.log X/Real.log (4/3)+1:=
    (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hX) hLog.le)).le
  have hm1:Real.log X/Real.log (4/3)≤m:=Nat.le_ceil _
  have hP:X≤(4/3:ℝ)^m:=by
    apply (Real.log_le_log_iff hX0 (by positivity)).1
    rw [Real.log_pow]
    exact (div_le_iff₀ hLog).1 hm1
  have hI:((4/3:ℝ)^m)⁻¹≤X⁻¹:=inv_anti₀ hX0 hP
  rw [←inv_pow,show (4/3:ℝ)⁻¹=3/4 by norm_num] at hI
  have hXinv:X⁻¹=ε:=by dsimp [X];rw [one_div,inv_inv]
  rw [hXinv] at hI
  refine ⟨m,?_,hm⟩
  unfold approachGrid
  apply min_eq_left
  have hQ:0≤(3/4:ℝ)^m:=by positivity
  nlinarith [mul_nonneg hQ (show 0≤1-(1+ε-r₀) by linarith)]

/-- Abstract numerical summation of the actual two-sided local path
transfer. Only logarithmically many of the allowed half-disk steps
are used, hence no exponential-in-collar-width bound occurs. -/
theorem actual_approach_polynomial (C:ℝ)(hC:1≤C):
    ∃ K:ℝ,1≤K∧∃ E:ℕ,∀ ε r₀:ℝ,0<ε → ε≤1/2 → 1/2≤r₀ → r₀≤1 →
      ∀ P:ℝ→ℝ→Prop,
        (∀ a ℓ ℓ',ℓ≤ℓ'→P a ℓ→P a ℓ')→
        (∀ a b, a∈Icc r₀ 1→b∈Icc r₀ 1→a≤b→b-a≤min (1/2) (1+ε-a)/2→
          ∀ ℓ,0≤ℓ→(P a ℓ→P b (C*(1+ℓ)))∧(P b ℓ→P a (C*(1+ℓ))))→
      ∀ ℓ,0≤ℓ→
        (P r₀ ℓ→P 1 (K*(1/ε)^E*(1+ℓ)))∧(P 1 ℓ→P r₀ (K*(1/ε)^E*(1+ℓ))) := by
  let K:=2*C
  have hK:1≤K:=by dsimp [K];linarith
  let E:=⌈Real.log K/Real.log (4/3)⌉₊
  have hE:Real.log K/Real.log (4/3)≤E:=Nat.le_ceil _
  refine ⟨K,hK,E,?_⟩
  intro ε r₀ hε hε1 hr hr1 P hMono hStep ℓ hℓ
  obtain ⟨m,hm,hm'⟩:=approachGrid_final hε hε1 hr hr1
  let a:=approachGrid ε r₀
  have ha0:a 0=r₀:=approachGrid_zero hr1
  have ha (i:ℕ):a i∈Icc r₀ 1:=approachGrid_bounds hε hr hr1 i
  have hA (i:ℕ):a i≤a (i+1):=sub_nonneg.1 (approachGrid_step hε hε1 hr hr1 i).1
  have hB (i:ℕ):a (i+1)-a i≤min (1/2) (1+ε-a i)/2:=(approachGrid_step hε hε1 hr hr1 i).2
  have hPow (i:ℕ):1≤K^i:=one_le_pow₀ hK
  have hL (i:ℕ) (l:ℝ)(hl:0≤l):1≤K^i*(1+l):=by nlinarith [hPow i]
  have hF (i:ℕ):P r₀ ℓ→P (a i) (K^i*(1+ℓ)):=by
    intro h
    induction i with
    | zero=>rw [ha0];exact hMono _ _ _ (by simp) h
    | succ i ih=>
      have h:= (hStep _ _ (ha i) (ha (i+1)) (hA i) (hB i) _ (by linarith [hL i ℓ hℓ])).1 ih
      apply hMono _ _ _ _ h
      rw [pow_succ]
      dsimp [K] at *
      nlinarith [mul_nonneg (show 0≤C by linarith) (show 0≤(2*C)^i*(1+ℓ)-1 by linarith [hL i ℓ hℓ])]
  have hR (i:ℕ):∀ l:ℝ,0≤l→P (a i) l→P r₀ (K^i*(1+l)):=by
    induction i with
    | zero=>intro l hl h;rw [ha0] at h;exact hMono _ _ _ (by simp) h
    | succ i ih=>
      intro l hl h
      have hl':0≤C*(1+l):=by positivity
      have h1: P (a i) (C*(1+l)):=(hStep _ _ (ha i) (ha (i+1)) (hA i) (hB i) _ hl).2 h
      have h2:=ih _ hl' h1
      apply hMono _ _ _ _ h2
      rw [pow_succ]
      have hP':0≤K^i:=by positivity
      dsimp [K] at *
      nlinarith [mul_nonneg hP' (show 0≤C*(1+l)-1 by nlinarith)]
  let X:=1/ε
  have hX:1≤X:=(le_div_iff₀ hε).2 (by linarith)
  have hX0:0<X:=by linarith
  have hK0:0<K:=by linarith
  have hlogK:0≤Real.log K:=Real.log_nonneg hK
  have hlogX:0≤Real.log X:=Real.log_nonneg hX
  have hlog:0<Real.log (4/3):=Real.log_pos (by norm_num)
  have hNum:K^m≤K*X^E:=by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).1
    rw [Real.log_pow,Real.log_mul hK0.ne' (by positivity),Real.log_pow]
    have he:(Real.log X/Real.log (4/3))*Real.log K≤(E:ℝ)*Real.log X:=by
      calc _=(Real.log K/Real.log (4/3))*Real.log X:=by ring
        _≤_:=mul_le_mul_of_nonneg_right hE hlogX
    have hM:=mul_le_mul_of_nonneg_right hm' hlogK
    dsimp [X] at he ⊢;linarith
  have hL':K^m*(1+ℓ)≤K*X^E*(1+ℓ):=mul_le_mul_of_nonneg_right hNum (by linarith)
  have hAm:a m=1:=hm
  constructor
  · intro h
    have h1:=hF m h
    rw [hAm] at h1
    exact hMono _ _ _ hL' h1
  · intro h
    have h1:=hR m ℓ hℓ (hAm.symm ▸ h)
    exact hMono _ _ _ hL' h1

end GeneralMultibrot.ActualMotionQuasisymmetry

/-
Private GeneralMultibrot research development.
Full actual angular connector to true marked-root T-coordinate,
with the distance to the Multibrot set derived from the strip.
-/
module
public import GeneralMultibrot.UnboundedConnectorTTransfer

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedConnectorNearRoot
open UnboundedParameterChart UnboundedConnectorTTransfer UnboundedHardStripCrossing
open UnboundedActualAngularConnector
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualDynamicalBoettcher
set_option maxHeartbeats 1600000

/-- The actual normalized inward root cap gives the true multiplier
interior test on a common small disk. This avoids assuming that
all (d−1)-st roots select the same component coordinate. -/
theorem actual_true_chart_mem_component {d p : ℕ} (hd : 2≤d)
    {c : ℂ} (A : HyperbolicMultiplierChart d p c)
    {P : ℂ→ℂ} {s t : ℝ} (ht : 0<t) (ht1 : t≤1/4) (hts : 4*t≤s)
    (hPEq : EqOn (fun w : ℂ=>P (w^(d-1))) A.ψ (ball (1:ℂ) s∩ball 0 1)) :
    ∀ μ∈ball (1:ℂ) t,‖μ‖<1→P μ∈connectedComponentIn (hyperbolicLocus d) c := by
  intro μ hμ hμnorm
  have hμhalf : μ∈closedBall (1:ℂ) (1/2) := ball_subset_closedBall (ball_subset_ball (ht1.trans (by norm_num)) hμ)
  have hμ0 := (log_regular_about_one le_rfl hμhalf).2.1
  have hlog : ‖Complex.log μ‖≤2*‖μ-1‖ := by
    have h := log_halfDisk_lipschitz hμhalf (mem_closedBall_self (by norm_num))
    simpa only [Complex.log_one,sub_zero] using h
  let w := Complex.exp (Complex.log μ/((d-1:ℕ):ℂ))
  have hm : 1≤((d-1:ℕ):ℝ) := by exact_mod_cast (show 0<d-1 by omega)
  have hmne : ((d-1:ℕ):ℂ)≠0 := Nat.cast_ne_zero.2 (by omega)
  have hNorm : ‖Complex.log μ/((d-1:ℕ):ℂ)‖≤2*‖μ-1‖ := by
    rw [norm_div,Complex.norm_natCast]
    exact (div_le_self (norm_nonneg _) hm).trans hlog
  have hSmall : ‖Complex.log μ/((d-1:ℕ):ℂ)‖≤1 := by
    have h := mem_ball_iff_norm.1 hμ
    linarith
  have hwcap : w∈ball (1:ℂ) s := by
    apply mem_ball_iff_norm.2
    change ‖Complex.exp (Complex.log μ/((d-1:ℕ):ℂ))-1‖<s
    have H := (Complex.norm_exp_sub_one_le hSmall).trans (mul_le_mul_of_nonneg_left hNorm (by norm_num))
    linarith [mem_ball_iff_norm.1 hμ]
  have hpow : w^(d-1)=μ := by dsimp [w];rw [← Complex.exp_nat_mul,mul_div_cancel₀ _ hmne,Complex.exp_log hμ0]
  have hwN : ‖w‖<1 := by
    have h := congrArg norm hpow
    rw [norm_pow] at h
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (show d-1≠0 by omega)).1 (h ▸ hμnorm)
  have h := hPEq ⟨hwcap,mem_ball_zero_iff.2 hwN⟩
  change P (w^(d-1))=A.ψ w at h
  rw [hpow] at h
  exact h ▸ A.ψ_maps (mem_ball_zero_iff.2 hwN)

/-- Distance of an actual strip parameter to M_d at reciprocal
scale q. The comparison point is strictly inside the true root
chart, with logarithmic real part −q⁻². -/
theorem uniform_strip_point_near_multibrot {t M H : ℝ}
    (ht : 0<t) (hM : 0<M) (hH : 0≤H) :
    ∃ K A : ℝ,0<K ∧ 0<A ∧
      ∀ (d q : ℕ),K<(q:ℝ)→∀ S : ℝ,0<S→∀ P : ℂ→ℂ,
      (∀ μ∈ball (1:ℂ) t,‖μ‖<1→P μ∈multibrotSet d) →
      (∀ x∈closedBall (1:ℂ) t,∀ y∈closedBall (1:ℂ) t,
        ‖P x-P y‖≤M*S*‖x-y‖) →
      ∀ T₀ : ℂ,(q:ℝ)/2≤‖T₀‖→0≤T₀.im→T₀.im≤H →
      ∃ b∈multibrotSet d,‖P (Complex.exp (T T₀))-b‖≤A*S/(q:ℝ)^2 := by
  let D := 8*Real.pi*H+1
  have hD : 0<D := by dsimp [D];positivity
  let K := 8*(4*Real.pi+D)/t+4*(4*Real.pi+D)+2
  let A := 2*M*D
  have hK : 0<K := by dsimp [K];positivity
  have hA : 0<A := by dsimp [A];positivity
  refine ⟨K,A,hK,hA,?_⟩
  intro d q hq S hS P hInside hLip T₀ hTlow hTim hTimH
  have hqR : 0<(q:ℝ) := hK.trans hq
  have hq1 : 1≤(q:ℝ) := by dsimp [K] at hq;linarith [div_pos (by positivity : 0<8*(4*Real.pi+D)) ht,Real.pi_pos]
  have hq2 : (q:ℝ)≤(q:ℝ)^2 := by nlinarith
  have hqT : 8*(4*Real.pi+D)/t<(q:ℝ) := by dsimp [K] at hq;linarith [Real.pi_pos]
  have hqD : 4*(4*Real.pi+D)<(q:ℝ) := by dsimp [K] at hq;linarith [div_pos (by positivity : 0<8*(4*Real.pi+D)) ht]
  have hTn : 0<‖T₀‖ := (by positivity : 0<(q:ℝ)/2).trans_le hTlow
  have hTne : T₀≠0 := norm_pos_iff.1 hTn
  let v := T T₀
  have hvN : ‖v‖≤4*Real.pi/(q:ℝ) := by
    rw [T_norm]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity : 0<(q:ℝ)/2) hTlow).trans_eq (by ring)
  have hvRe : v.re=2*Real.pi*T₀.im/‖T₀‖^2 := by
    unfold v T
    rw [Complex.div_re,Complex.normSq_eq_norm_sq]
    simp
  have hvRe₀ : 0≤v.re := by rw [hvRe];positivity
  have hvReB : v.re≤8*Real.pi*H/(q:ℝ)^2 := by
    rw [hvRe]
    have hsq : ((q:ℝ)/2)^2≤‖T₀‖^2 := by nlinarith [mul_nonneg (sub_nonneg.2 hTlow) (add_nonneg hTn.le (show 0≤(q:ℝ)/2 by positivity))]
    calc
      _≤2*Real.pi*H/‖T₀‖^2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hTimH (by positivity)) (sq_nonneg _)
      _≤2*Real.pi*H/((q:ℝ)/2)^2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      _=_ := by ring
  let u := v-((v.re+1/(q:ℝ)^2:ℝ):ℂ)
  have huRe : u.re= -(1/(q:ℝ)^2) := by dsimp [u];ring
  have hDist : ‖v-u‖≤D/(q:ℝ)^2 := by
    dsimp [u]
    rw [show v-(v-((v.re+1/(q:ℝ)^2:ℝ):ℂ))=((v.re+1/(q:ℝ)^2:ℝ):ℂ) by ring,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    dsimp [D]
    calc
      _≤8*Real.pi*H/(q:ℝ)^2+1/(q:ℝ)^2 := by linarith only [hvReB]
      _=_ := by ring
  have hN : ‖v‖≤(4*Real.pi+D)/(q:ℝ) :=
    hvN.trans (div_le_div_of_nonneg_right (by linarith) hqR.le)
  have huN : ‖u‖≤(4*Real.pi+D)/(q:ℝ) := by
    have h := norm_sub_le v (v-u)
    rw [sub_sub_cancel] at h
    exact h.trans ((add_le_add hvN (hDist.trans (div_le_div_of_nonneg_left hD.le hqR hq2))).trans_eq (by ring))
  have hsmall : (4*Real.pi+D)/(q:ℝ)<t/8 := (div_lt_iff₀ hqR).2 (by
    have h := (div_lt_iff₀ ht).1 hqT
    nlinarith only [h])
  have hsmall1 : (4*Real.pi+D)/(q:ℝ)<1/4 := (div_lt_iff₀ hqR).2 (by linarith)
  have hvSmall := hN.trans_lt hsmall1
  have huSmall := huN.trans_lt hsmall1
  have hvBall : Complex.exp v∈ball (1:ℂ) t := mem_ball_iff_norm.2
    ((Complex.norm_exp_sub_one_le (hvSmall.le.trans (by norm_num))).trans_lt
      (by linarith [hN.trans_lt hsmall]))
  have huBall : Complex.exp u∈ball (1:ℂ) t := mem_ball_iff_norm.2
    ((Complex.norm_exp_sub_one_le (huSmall.le.trans (by norm_num))).trans_lt
      (by linarith [huN.trans_lt hsmall]))
  have huInside : ‖Complex.exp u‖<1 := by rw [Complex.norm_exp,huRe];exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))
  have hDiff1 : ‖v-u‖≤1 := hDist.trans
    ((div_le_div_of_nonneg_left hD.le hqR hq2).trans
      ((div_le_iff₀ hqR).2 (by linarith [Real.pi_pos])))
  have hExpDist : ‖Complex.exp v-Complex.exp u‖≤2*D/(q:ℝ)^2 := by
    rw [show Complex.exp v-Complex.exp u=Complex.exp u*(Complex.exp (v-u)-1) by
      rw [mul_sub,← Complex.exp_add,show u+(v-u)=v by ring,mul_one],
      norm_mul]
    calc
      _≤2*‖v-u‖ := (mul_le_of_le_one_left (norm_nonneg _) huInside.le).trans (Complex.norm_exp_sub_one_le hDiff1)
      _≤2*(D/(q:ℝ)^2) := mul_le_mul_of_nonneg_left hDist (by norm_num)
      _=_ := by ring
  refine ⟨P (Complex.exp u),hInside _ huBall huInside,?_⟩
  calc
    _≤M*S*‖Complex.exp v-Complex.exp u‖ := hLip _ (ball_subset_closedBall hvBall) _ (ball_subset_closedBall huBall)
    _≤M*S*(2*D/(q:ℝ)^2) := mul_le_mul_of_nonneg_left hExpDist (by positivity)
    _=A*S/(q:ℝ)^2 := by dsimp [A];ring

/-- Full actual uniform angular connector at a marked satellite
root, conditional on the root-ray point being in the verified
reciprocal strip at scale q. Its remaining hypotheses are exactly
the actual ray anchor and elementary angular gap, not a hypothetical
new parameter chart. -/
theorem actual_marked_root_angular_connector {d : ℕ} (hd : 2≤d) {H : ℝ} (hH : 0≤H) :
    ∃ K B R : ℝ,0<K ∧ 0<B ∧ 0<R ∧
      ∀ p k : ℕ,2≤k→∀ c₀ z : ℂ,
      ExactPeriodicPoint d c₀ z p→IsPrimitiveRoot (cycleMultiplier d c₀ z p) k→
      ∀ c : ℂ,c∈attractingPeriodLocus d (p*k)→∀ A : HyperbolicMultiplierChart d (p*k) c,
      ∀ F : ℂ→ℂ,ContinuousOn F (closedBall (0:ℂ) 1)→EqOn F A.ψ (ball 0 1)→F 1=c₀→
      ∃ P : ℂ→ℂ,AnalyticOnNhd ℂ P (ball (1:ℂ) R) ∧ P 1=c₀ ∧
        EqOn (fun w : ℂ=>P (w^(d-1))) A.ψ
          (ball 1 (min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1))))∩ball 0 1) ∧
        ∀ (E : ExteriorData d),(∀ c,E.chart c=parameterPhi d hd c) →
        ∀ (q : ℕ),K<(q:ℝ)→∀ G θ γ : ℝ,0<G→G≤1→2*Real.pi*|γ-θ|≤G/2 →
        ∀ T₀ : ℂ,(q:ℝ)/2≤‖T₀‖→‖T₀‖≤2*(q:ℝ)→0≤T₀.im→T₀.im≤H →
          P (Complex.exp (T T₀))=parameterStrip E (G,θ) →
          ∃ T₁ : ℂ,T₁≠0 ∧
            P (Complex.exp (T T₁))=parameterStrip E (G,γ) ∧
            ‖T₁-T₀‖≤B*|γ-θ|/G := by
  obtain ⟨R,l,M,t0,hR,hl,hM,ht0,ht0R,hRoot⟩ := UnboundedRootUnconditional.actual_uniform_satellite_root_chart hd
  let s := min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1)))
  have hs : 0<s := by dsimp [s];have h : 0<((d-1:ℕ):ℝ) := Nat.cast_pos.2 (by omega);positivity
  let t := min t0 (min (1/4:ℝ) (s/4))
  have ht : 0<t := lt_min ht0 (lt_min (by norm_num) (by positivity))
  have htt0 : t≤t0 := min_le_left _ _
  have ht1 : t≤1/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hts : 4*t≤s := by have h : t≤s/4 := (min_le_right _ _).trans (min_le_right _ _);linarith
  obtain ⟨K0,A0,hK0,hA0,hNear⟩ := uniform_strip_point_near_multibrot ht hM hH
  obtain ⟨C,hC,hAng⟩ := actual_parameter_equipotential_connector
  obtain ⟨K1,B,hK1,hB,hT⟩ := true_chart_connector_transfer (half_pos hl) ht (ht1.trans (by norm_num)) (mul_pos hC hA0)
  refine ⟨max K0 K1,B,R,hK0.trans_le (le_max_left _ _),hB,hR,?_⟩
  intro p k hk c₀ z hz hm c hc A F hF hEq hF0
  obtain ⟨P,hP,hP0,hPEq,hPMarks,hPDer,hPSec,hPInj⟩ := hRoot p k hk c₀ z hz hm c hc A F hF hEq hF0
  refine ⟨P,hP,hP0,hPEq,?_⟩
  intro E hE q hq G θ γ hG hG1 hGap T₀ hTlow hTup hTim hTimH hAnchor
  let S := ‖deriv A.ψ 0‖
  have hS : 0<S := norm_pos_iff.2 (A.ψ_deriv_ne 0 (mem_ball_self one_pos))
  have hInside : ∀ μ∈ball (1:ℂ) t,‖μ‖<1→P μ∈multibrotSet d := by
    intro μ hμ hn
    have h := actual_true_chart_mem_component hd A ht ht1 hts hPEq μ hμ hn
    exact attracting_mem_multibrotSet hd (connectedComponentIn_subset _ _ h)
  have hLip : ∀ x∈closedBall (1:ℂ) t,∀ y∈closedBall (1:ℂ) t,‖P x-P y‖≤M*S*‖x-y‖ :=
    fun x hx y hy=>(hPSec x (closedBall_subset_closedBall htt0 hx) y (closedBall_subset_closedBall htt0 hy)).2
  obtain ⟨b,hb,hNearby⟩ := hNear d q ((le_max_left _ _).trans_lt hq) S hS P hInside hLip T₀ hTlow hTim hTimH
  have hdelta : 0≤|γ-θ|/G := div_nonneg (abs_nonneg _) hG.le
  have hdelta1 : |γ-θ|/G≤1 := by
    apply (div_le_iff₀ hG).2
    nlinarith [Real.pi_gt_three,mul_nonneg (abs_nonneg (γ-θ)) (show 0≤2*Real.pi-1 by linarith [Real.pi_gt_three])]
  have hDiff : ‖parameterStrip E (G,γ)-P (Complex.exp (T T₀))‖≤(C*A0)*S*(|γ-θ|/G)/(q:ℝ)^2 := by
    have h := hAng d hd E hE G θ γ hG hG1 hGap b hb
    rw [← hAnchor] at h
    calc
      _≤C*‖P (Complex.exp (T T₀))-b‖*|γ-θ|/G := h
      _≤C*(A0*S/(q:ℝ)^2)*|γ-θ|/G :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hNearby hC.le) (abs_nonneg _)) hG.le
      _=_ := by ring
  have hPa : AnalyticOnNhd ℂ P (ball (1:ℂ) t) := hP.mono (ball_subset_ball (by linarith))
  have hInj : InjOn P (closedBall (1:ℂ) t) := hPInj.mono (closedBall_subset_closedBall htt0)
  have hDer : ∀ w∈closedBall (1:ℂ) t,‖deriv P w‖≥l/2*S := by
    intro w hw
    exact (mul_le_mul_of_nonneg_right (by linarith : l/2≤l) hS.le).trans
      ((hPDer w ((mem_closedBall_iff_norm.1 hw).trans (htt0.trans ht0R))).1)
  have hSec : ∀ x∈closedBall (1:ℂ) t,∀ y∈closedBall (1:ℂ) t,
        l/2*S*‖x-y‖≤‖P x-P y‖ :=
    fun x hx y hy=>(hPSec x (closedBall_subset_closedBall htt0 hx) y (closedBall_subset_closedBall htt0 hy)).1
  obtain ⟨T₁,hT₁,hE₁,hB₁⟩ := hT q ((le_max_right _ _).trans_lt hq) S hS P hPa hInj hDer hSec T₀ hTlow hTup
    (parameterStrip E (G,γ)) (|γ-θ|/G) hdelta hdelta1 hDiff
  exact ⟨T₁,hT₁,hE₁.symm,hB₁.trans_eq (by ring)⟩

end GeneralMultibrot.UnboundedConnectorNearRoot

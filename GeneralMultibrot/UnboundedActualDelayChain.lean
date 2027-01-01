/- Actual finite satellite-chain radius delay bound (Eq. 8.1). A chain
starts at the physical parameter 0 and uses only genuine marked
hyperbolic component boundary attachments. -/
module
public import GeneralMultibrot.UnboundedActualDelayArithmetic
public import GeneralMultibrot.UnboundedActualDelayTransfer
public import GeneralMultibrot.UnboundedActualL41
public import GeneralMultibrot.ActualSatelliteNoSecondChildLimit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.UnboundedActualCenterDelayModel GeneralMultibrot.UnboundedActualDelayArithmetic
open GeneralMultibrot.UnboundedActualDelayTransfer GeneralMultibrot.UnboundedActualL41
open GeneralMultibrot.UnboundedActualRadiusPhaseShift GeneralMultibrot.CenterContactDynamics
open GeneralMultibrot.ActualSatelliteNoSecondChildLimit GeneralMultibrot.FatouComponentCover
namespace GeneralMultibrot.UnboundedActualDelayChain
set_option maxHeartbeats 2200000

/-- A marked edge is entirely physical: parent and child hyperbolic
charts of the actual centers, common root with primitive multiplier,
and actual attachment parameter. -/
structure Link (d p k:ℕ) (a b:ℂ) : Prop where
  ha:IsCenter d a p
  hb:IsCenter d b (p*k)
  hk:2 ≤ k
  mark:∃ a₀ b₀:ℂ,a₀∈attractingPeriodLocus d p∧b₀∈attractingPeriodLocus d (p*k)∧
    ∃ (A:HyperbolicMultiplierChart d p a₀) (B:HyperbolicMultiplierChart d (p*k) b₀)
    (F G:ℂ → ℂ) (ξ z:ℂ),A.center=a ∧ B.center=b ∧ ContinuousOn F (closedBall (0:ℂ) 1) ∧ EqOn F A.ψ (ball 0 1) ∧ ContinuousOn G (closedBall (0:ℂ) 1) ∧ EqOn G B.ψ (ball 0 1) ∧ ‖ξ‖=1 ∧ IsPrimitiveRoot (ξ^(d-1)) k ∧ G 1=F ξ ∧ G 1∈closure (connectedComponentIn (hyperbolicLocus d) b) ∧ ExactPeriodicPoint d (G 1) z p ∧ cycleMultiplier d (G 1) z p=ξ^(d-1)

inductive Chain (d Q:ℕ) : ℕ → ℂ → Prop
  | main (h:IsCenter d 0 1) : Chain d Q 1 0
  | sat {p k:ℕ} {a b:ℂ} : Chain d Q p a → Link d p k a b → k ≤ Q → Chain d Q (p*k) b

lemma LL_bounds {Q:ℕ} (hQ:2 ≤ Q):
    1 ≤ Real.log (Real.log (10*(Q:ℝ))) ∧ ∀ k:ℕ,2 ≤ k → k ≤ Q → 1+Real.log (k:ℝ) ≤ Real.log (10*(Q:ℝ)):=by
  have hQR:(2:ℝ) ≤ Q:=by exact_mod_cast hQ
  have h10:1 ≤ Real.log 10:=by rw [Real.le_log_iff_exp_le (by norm_num)];linarith [Real.exp_one_lt_d9]
  constructor
  · rw [Real.le_log_iff_exp_le (Real.log_pos (by linarith))]
    have h16:Real.log 16=4*Real.log 2:=by rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow];norm_num
    have h16':Real.log 16 ≤ Real.log (10*(Q:ℝ)):=Real.log_le_log (by norm_num) (by linarith)
    linarith [Real.exp_one_lt_d9,Real.log_two_gt_d9]
  · intro k hk hkQ
    rw [Real.log_mul (by norm_num) (by positivity)]
    have hL:=Real.log_le_log (show 0 < (k:ℝ) by positivity) (by exact_mod_cast hkQ : (k:ℝ) ≤ Q)
    linarith

lemma actual_center_mem_locus {d n:ℕ} (hd:2 ≤ d) {c:ℂ} (hc:IsCenter d c n):c∈attractingPeriodLocus d n:=
  ⟨0,hc,by rw [hc.multiplier_zero hd,norm_zero];norm_num⟩

/-- Actual contraction at every edge of a physical satellite chain.
Uniform L4.1 charts and actual contact, rather than extra hypotheses,
supply the analytic transfer. -/
theorem actual_edge_delay_contraction {d:ℕ} (hd:2 ≤ d)
    (E₀:ExteriorData d) (hE₀:∀ c,E₀.chart c=parameterPhi d hd c):
    ∃ B:ℝ,0 < B ∧ ∀ p k:ℕ,∀ a b:ℂ,∀ Lk:Link d p k a b,
      ∀ P:Data d p a,∀ H:Data d (p*k) b,
      ∀ L:ℝ,1+Real.log (k:ℝ) ≤ L → 1 ≤ Real.log L → (H.delay hd Lk.hb:ℝ) ≤ 3/4*(P.delay hd Lk.ha:ℝ)+B*Real.log L:=by
  obtain ⟨ε,C,σ,hε,hC,hσ,hσε,h41⟩:=actual_uniform_l41 hd
  let ρ:=min σ (1/2:ℝ)
  have hρ:0 < ρ:=lt_min hσ one_half_pos
  have hρ1:ρ ≤ 1/2:=min_le_right _ _
  have hρσ:ρ ≤ σ:=min_le_left _ _
  have hρε:ρ ≤ ε:=hρσ.trans hσε
  obtain ⟨K,F,hK,hTransfer⟩:=actual_delay_transfer hd hρ hρ1
  obtain ⟨B,hB,hContr⟩:=delay_contraction hK F
  refine ⟨B,hB,?_⟩
  intro p k a b lk P H L hL hL1
  obtain ⟨a₀,b₀,ha,hb,A,Z,F,G,ξ,z,hA,hZ,hF,hFE,hG,hGE,hξ,hPrim,hAtt,hCl,hz,hzM⟩:=lk.mark
  subst a
  subst b
  obtain ⟨ψp,hdP,hEqP,_,_,h41p⟩:=h41 p a₀ ha A
  obtain ⟨ψ,hdH,hEqH,_,_,h41h⟩:=h41 (p*k) b₀ hb Z
  have hBP:=chart_eq_closed_disk A hε hdP hEqP hF hFE
  have hBH:=chart_eq_closed_disk Z hε hdH hEqH hG hGE
  have hψAtt:ψ 1=ψp ξ:=by rw [hBH (mem_closedBall_zero_iff.2 (by simp)),hBP (mem_closedBall_zero_iff.2 hξ.le),hAtt]
  have h41p':∀ j:ℕ,2 ≤ j → ∀ w:ℂ,‖w‖ < 1+ρ/(j:ℝ)^2 → greenPotential d (ψp w) 0 < (d:ℝ)^(-((j*p:ℕ):ℝ)) ∧ (w≠0 → InjOn (fun i:ℕ=>orbitPoint d (ψp w) 0 i) (Iic (j*p))):=by
    intro j hj w hw
    exact h41p j hj w (hw.trans_le (by gcongr))
  have h41h':∀ j:ℕ,2 ≤ j → ∀ w:ℂ,‖w‖ < 1+ρ/(j:ℝ)^2 → greenPotential d (ψ w) 0 < (d:ℝ)^(-((j*(p*k):ℕ):ℝ)) ∧ (w≠0 → InjOn (fun i:ℕ=>orbitPoint d (ψ w) 0 i) (Iic (j*(p*k)))):=by
    intro j hj w hw
    exact h41h j hj w (hw.trans_le (by gcongr))
  have hCon:=actual_satellite_center_has_contact hd lk.hk E₀ hE₀ lk.hb hCl hz (hzM.symm ▸ hPrim)
  obtain ⟨q,hq, j,hj,hneq,hqj⟩:=hCon
  have hj0:0 < j:=Nat.pos_of_ne_zero (fun he=>hneq (congrArg (phaseFatou d Z.center) he))
  have hTouch:∃ i:ℕ,0 < i ∧ i < p*k ∧ (closure (fatouComponent d Z.center 0)∩
      closure (fatouComponent d Z.center (orbitPoint d Z.center 0 i))).Nonempty:=by
    exact ⟨j,hj0,hj,q,hq,hqj⟩
  have hh:=hTransfer p k lk.hk a₀ b₀ ha hb A Z ψp ψ
    (hdP.mono (ball_subset_ball (by linarith))) hEqP
    (hdH.mono (ball_subset_ball (by linarith))) hEqH ξ hξ hPrim hψAtt h41p' h41h' hTouch P H
  exact hContr d p k hd lk.hk A.center Z.center lk.ha lk.hb P H hh L hL hL1

/-- All physical finite chains with bounded relative denominators obey
uniform start depth O(log log Q). -/
theorem actual_chain_delay {d:ℕ} (hd:2 ≤ d)
    (E₀:ExteriorData d) (hE₀:∀ c,E₀.chart c=parameterPhi d hd c):
    ∃ CT:ℝ,0 < CT ∧ ∀ Q:ℕ,2 ≤ Q → ∀ n:ℕ,∀ c:ℂ,Chain d Q n c → ∀ (hc:IsCenter d c n) (M:Data d n c),
      (M.delay hd hc:ℝ) ≤ CT*Real.log (Real.log (10*(Q:ℝ))):=by
  obtain ⟨B,hB,hStep⟩:=actual_edge_delay_contraction hd E₀ hE₀
  let CT:=4*(B+1)
  refine ⟨CT,by positivity,?_⟩
  intro Q hQ n c hCh
  have hL:1 ≤ Real.log (Real.log (10*(Q:ℝ))):=(LL_bounds hQ).1
  induction hCh with
  | main hc=>
    intro h M
    rw [main_delay hd h M]
    dsimp [CT];nlinarith
  | @sat p k a b hCh lk hk ih=>
    intro h M
    obtain ⟨P⟩:=exists_data hd lk.ha
    have hParent:=ih lk.ha P
    have h:=hStep p k a b lk P M (Real.log (10*(Q:ℝ))) ((LL_bounds hQ).2 k lk.hk hk) hL
    dsimp [CT] at hParent ⊢
    nlinarith [mul_nonneg (show 0 ≤ B by linarith) (show 0 ≤ Real.log (Real.log (10*(Q:ℝ))) by linarith)]

end GeneralMultibrot.UnboundedActualDelayChain

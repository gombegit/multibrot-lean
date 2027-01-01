/- Final true all-phase radius delay estimate for finite satellite
chains, Eq. (8.1). The exponent base is the actual degree d. -/
module
public import GeneralMultibrot.UnboundedActualDelayChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.UnboundedActualCenterDelayModel GeneralMultibrot.UnboundedActualDelayChain
open GeneralMultibrot.UnboundedActualRadiusPhaseShift GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.CenterPhaseDynamics
namespace GeneralMultibrot.UnboundedActualEq81
set_option maxHeartbeats 1800000

lemma phase_shift_to_zero {d n:ℕ} (hd:2 ≤ d) {c:ℂ} (hc:IsCenter d c n)
    (M:Data d n c) (s:ℝ) {j:ℕ} (hj:j < n):M.ups s j ≤ M.ups (s-n) 0:=by
  by_cases h:j=0
  · subst j;exact M.ups_mono hd hc (by linarith) hj
  have hj0:0 < j:=Nat.pos_of_ne_zero h
  let l:=n-j
  have he:level d (s-l)=(d:ℝ)^l*level d s:=by
    have h:=level_shift hd (n:=l) (s-l)
    rw [sub_add_cancel] at h
    have hdP:(d:ℝ)^l≠0:=by positivity
    have h' := (eq_div_iff hdP).1 h
    simpa [mul_comm] using h'.symm
  have hh:=actual_phase_radius_shift hd hc M.G hj0 hj (level_pos hd s) (M.A s j)
    (M.A' ((d:ℝ)^l*level d s) 0 (by have hh:=level_pos hd s;positivity))
  have h':M.ups s j ≤ M.ups (s-l) 0:=by
    unfold Data.ups
    rw [M.radius_congr 0 (by have hh:=level_pos hd s;positivity) he]
    exact hh
  have hl: (l:ℝ) ≤ n:=by exact_mod_cast Nat.sub_le n j
  exact h'.trans (M.ups_mono hd hc (by linarith) hc.1)

/-- Radius ratio decay at every phase beyond the finite center's
actual delay, with no factor depending on its period. -/
theorem actual_eq81_from_delay {d n:ℕ} (hd:2 ≤ d) {c:ℂ} (hc:IsCenter d c n)
    (M:Data d n c) (s:ℝ) (hS:(M.delay hd hc:ℝ)+1 ≤ s/n) {j:ℕ} (hj:j < n):
    M.ups s j ≤ Real.log 2*(d:ℝ)^((M.delay hd hc:ℝ)+2)*level d (s/n):=by
  let τ:=M.delay hd hc
  let v:=s/n-(τ:ℝ)-1
  have hv:0 ≤ v:=by dsimp [v, τ];linarith
  let m:=⌊v⌋₊
  have hm:(m:ℝ) ≤ v:=Nat.floor_le hv
  have hm':v < (m:ℝ)+1:=Nat.lt_floor_add_one _
  have hn:0 < (n:ℝ):=by exact_mod_cast hc.1
  have hdR:0 < (d:ℝ):=by exact_mod_cast (show 0 < d by omega)
  have hd1:1 ≤ (d:ℝ):=by exact_mod_cast (show 1 ≤ d by omega)
  have hDepth:(τ:ℝ)*n+(m:ℝ)*n ≤ s-n:=by
    have hh:((τ:ℝ)+(m:ℝ)+1)*n ≤ s:=(le_div_iff₀ hn).1 (by dsimp [v] at hm;linarith)
    nlinarith
  have hStep:=M.iterate_step hd hc ((τ:ℝ)*n) hc.1 m
  have hLog:=M.delay_spec hd hc
  have hU:M.ups s j ≤ Real.log 2/(d:ℝ)^m:=by
    refine (phase_shift_to_zero hd hc M s hj).trans ((M.ups_mono hd hc hDepth hc.1).trans ?_)
    apply (le_div_iff₀ (by positivity)).2
    have hh:=hStep.trans hLog.2
    simpa [mul_comm] using hh
  have he:(-(m:ℝ)) ≤ (τ:ℝ)+2-s/n:=by dsimp [v] at hm';linarith
  unfold level
  calc
    _ ≤ Real.log 2/(d:ℝ)^m:=hU
    _=Real.log 2*(d:ℝ)^(-(m:ℝ)):=by rw [Real.rpow_neg hdR.le,Real.rpow_natCast,div_eq_mul_inv]
    _ ≤ Real.log 2*(d:ℝ)^((τ:ℝ)+2-s/n):=mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hd1 he) (Real.log_pos one_lt_two).le
    _=_:=by rw [sub_eq_add_neg,Real.rpow_add hdR];ring

/-- Actual Eq. 8.1 for every degree d>=2 over all finite physical
chains of bounded relative denominators. Constants are selected once
for d, before Q, chain length, period, and phase. -/
theorem actual_eq81 {d:ℕ} (hd:2 ≤ d)
    (E:ExteriorData d) (hE:∀ c,E.chart c=parameterPhi d hd c):
    ∃ B C:ℝ,0 < B ∧ 0 < C ∧ ∀ Q:ℕ,2 ≤ Q → ∀ n:ℕ,∀ c:ℂ,Chain d Q n c → ∀ (hc:IsCenter d c n) (M:Data d n c),∀ j < n,∀ s:ℝ,
      B*Real.log (Real.log (10*(Q:ℝ))) ≤ s/n → M.ups s j ≤ (Real.log (10*(Q:ℝ)))^C*level d (s/n):=by
  obtain ⟨CT,hCT,hD⟩:=actual_chain_delay hd E hE
  let B:=CT+2
  let C:=(CT+2)*Real.log (d:ℝ)
  have hLg:0 < Real.log (d:ℝ):=Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  refine ⟨B,C,by dsimp [B];positivity,by dsimp [C];positivity,?_⟩
  intro Q hQ n c hCh hc M j hj s hs
  let L:=Real.log (10*(Q:ℝ))
  have hL:1 ≤ Real.log L:=(LL_bounds hQ).1
  have hLpos:0 < L:=by
    dsimp [L];apply Real.log_pos
    have hQR:(2:ℝ) ≤ Q:=by exact_mod_cast hQ
    linarith
  have hτ:=hD Q hQ n c hCh hc M
  have hS:(M.delay hd hc:ℝ)+1 ≤ s/n:=by
    dsimp [B] at hs
    nlinarith
  have h:=actual_eq81_from_delay hd hc M s hS hj
  have hdR:0 < (d:ℝ):=by positivity
  have hn:0 < (n:ℝ):=by exact_mod_cast hc.1
  have hPower:(d:ℝ)^((M.delay hd hc:ℝ)+2) ≤ L^C:=by
    rw [←Real.log_le_log_iff (Real.rpow_pos_of_pos hdR _) (Real.rpow_pos_of_pos hLpos _),Real.log_rpow hdR,Real.log_rpow hLpos]
    dsimp [C]
    nlinarith [mul_le_mul_of_nonneg_right (show (M.delay hd hc:ℝ)+2 ≤ (CT+2)*Real.log L by
      nlinarith) hLg.le]
  have hLog2:Real.log 2 ≤ 1:=(Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
  calc
    _ ≤ Real.log 2*(d:ℝ)^((M.delay hd hc:ℝ)+2)*level d (s/n):=h
    _ ≤ L^C*level d (s/n):=by
      apply mul_le_mul_of_nonneg_right _ (level_pos hd _).le
      exact (mul_le_of_le_one_left (by positivity) hLog2).trans hPower

/-- The physical all-phase Eq81 interface in the form used by the
finite cap estimates: actual injective Riemann charts and radius ratio,
for every prescribed genuine marked phase family. -/
theorem actual_eq81_riemann {d:ℕ} (hd:2≤d)
    (E:ExteriorData d) (hE:∀ c,E.chart c=parameterPhi d hd c):
    ∃ C:ℝ,0<C∧∀ Q:ℕ,2≤Q→∀ n:ℕ,∀ c:ℂ,Chain d Q n c→
      ∀ (hc:IsCenter d c n) (G:MarkedPhaseFamily d n c),∀ j < n,∀ s:ℝ,
      C*Real.log (Real.log (10*(Q:ℝ)))≤s/n→
      ∃ φ:ℂ→ℂ,DifferentiableOn ℂ φ (ball 0 1)∧InjOn φ (ball 0 1)∧
        φ '' ball 0 1={z:ℂ|greenPotential d c z<level d s}∧φ 0=orbitPoint d c 0 j∧
        0≤Real.log (‖deriv φ 0‖/‖deriv (G.H j) 0‖)∧
        Real.log (‖deriv φ 0‖/‖deriv (G.H j) 0‖)≤(Real.log (10*(Q:ℝ)))^C*level d (s/n):=by
  obtain ⟨B,C,hB,hC,h⟩:=actual_eq81 hd E hE
  let D:=max B C
  refine ⟨D,hB.trans_le (le_max_left _ _),?_⟩
  intro Q hQ n c hCh hc G j hj s hs
  obtain ⟨M₀⟩:=exists_data hd hc
  let M:Data d n c:=⟨hd,G,M₀.A'⟩
  have hLLog:0≤Real.log (Real.log (10*(Q:ℝ))):=by linarith [(LL_bounds hQ).1]
  have hL:1≤Real.log (10*(Q:ℝ)):=by
    by_contra! he
    have hQR:(2:ℝ)≤Q:=by exact_mod_cast hQ
    have hLpos:0<Real.log (10*(Q:ℝ)):=Real.log_pos (by linarith)
    linarith [Real.log_neg hLpos he,(LL_bounds hQ).1]
  have hDep:B*Real.log (Real.log (10*(Q:ℝ)))≤s/n:=
    (mul_le_mul_of_nonneg_right (le_max_left B C) hLLog).trans hs
  have hh:=h Q hQ n c hCh hc M j hj s hDep
  refine ⟨(M.A s j).φ,(M.A s j).φd,(M.A s j).φb.injOn,(M.A s j).φb.image_eq,
    (M.A s j).φ0,M.ups_nonneg hd hc s hj,hh.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL (le_max_right B C)) (level_pos hd _).le

end GeneralMultibrot.UnboundedActualEq81

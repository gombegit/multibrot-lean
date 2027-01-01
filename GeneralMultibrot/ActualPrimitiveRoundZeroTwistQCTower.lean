/- True global QC pullback tower in round Böttcher coordinates.
Every finite stage is actual QC with the SAME round bound,
matches the same outer annulus, and the same zero-twist log
formula specifies its branch. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveZeroTwistExteriorLift
public import GeneralMultibrot.ActualPrimitiveRoundOverlapOverwrite
public import GeneralMultibrot.ActualPrimitiveMarkedQCPowerPullback
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveZeroTwistExteriorLift
open GeneralMultibrot.ActualPrimitiveRoundOverlapOverwrite
open GeneralMultibrot.ActualPrimitiveMarkedQCPowerPullback
namespace GeneralMultibrot.ActualPrimitiveRoundZeroTwistQCTower
set_option maxHeartbeats 6000000

theorem actual_logLiftTower_continuous_global {d:ℕ}(hd:2≤d){R:ℝ}(hR:1<R)
    {L₀:ℂ→ℂ}(hL:Continuous L₀)
    (hSame:∀z,‖z‖=R→L₀ (z^d)=(d:ℂ)*L₀ z):
    ∀n,Continuous (logLiftTower d R L₀ n):=by
  intro n
  induction n with
  |zero=>exact hL
  |succ n ih=>
    change Continuous (fun z=>if ‖z‖≤R then logLiftTower d R L₀ n (z^d)/(d:ℂ) else L₀ z)
    apply continuous_if
    · intro z hz
      have hfr:frontier {w:ℂ|‖w‖≤R}=sphere 0 R:=by
        rw[show {w:ℂ|‖w‖≤R}=closedBall 0 R from by ext w;simp[mem_closedBall_zero_iff]]
        exact frontier_closedBall _ (zero_lt_one.trans hR).ne'
      have he:=mem_sphere_zero_iff_norm.1 (hfr ▸ hz)
      have hFar:R<‖z^d‖:=by
        rw[norm_pow,he]
        calc
          R=R^1:=by simp
          _<R^d:=pow_lt_pow_right₀ hR (by omega)
      rw[actual_logLiftTower_outer _ _ hFar,hSame _ he]
      field_simp [show (d:ℂ)≠0 by exact_mod_cast (by omega:d≠0)]
    · exact ((ih.comp (continuous_id.pow d)).div_const _).continuousOn
    · exact hL.continuousOn

theorem actual_round_zero_twist_QC_tower {d:ℕ}(hd:2≤d){R r s ρ K:ℝ}
    (hR:1<R)(hr:r<R)(hs:R<s)(hr1:1<r)(hρ:1<ρ)(hρR:ρ≤R)
    (hrPow:R<r^d)(hK:1≤K)
    {G₀:ℂ≃ₜℂ}{b₀:BeltramiCoeff}(hG₀:IsQCAnalytic G₀ b₀)(hK₀:b₀.K≤K)(hG₀zero:G₀ 0=0)
    {L₀:ℂ→ℂ}(hL:Continuous L₀)
    (hForm:∀z:ℂ,z≠0→G₀ z=z*Complex.exp (L₀ z))
    (hZero:∀z:ℂ,‖z‖<ρ→L₀ z=0)
    (hSame:∀z:ℂ,r<‖z‖→‖z‖<s→L₀ (z^d)=(d:ℂ)*L₀ z):
    ∃G:ℕ→ℂ≃ₜℂ,∃b:ℕ→BeltramiCoeff,
      (∀n,IsQCAnalytic (G n) (b n))∧(∀n,(b n).K≤K)∧(∀n,G n 0=0)∧
      (∀n z,z≠0→G n z=exteriorLift d R L₀ n z)∧
      (∀n z,r<‖z‖→G n z=G₀ z)∧
      (∀n z,‖z‖≤R→(G (n+1) z)^d=G n (z^d))∧
      (∀n z,‖z‖^(d^n)<ρ→G n z=z):=by
  have hd0:0<d:=by omega
  have hLcont:=actual_logLiftTower_continuous_global hd hR hL
    (fun z hz=>hSame z (hz.symm ▸ hr) (hz.symm ▸ hs))
  have hExist:∀n:ℕ,∃G:ℂ≃ₜℂ,∃b:BeltramiCoeff,IsQCAnalytic G b∧b.K≤K∧
      G 0=0∧∀z,z≠0→G z=exteriorLift d R L₀ n z:=by
    intro n
    induction n with
    |zero=>exact ⟨G₀,b₀,hG₀,hK₀,hG₀zero,hForm⟩
    |succ n ih=>
      obtain ⟨G,b,hG,hb,hG0,hGn⟩:=ih
      let F:ℂ→ℂ:=fun z=>z*Complex.exp (logLiftTower d R L₀ n (z^d)/(d:ℂ))
      have hFc:Continuous F:=continuous_id.mul (Complex.continuous_exp.comp
        (((hLcont n).comp (continuous_id.pow d)).div_const _))
      have hFpow:∀z,(F z)^d=G (z^d):=by
        intro z
        by_cases hz:z=0
        · subst z;simp[F,zero_pow hd0.ne',hG0]
        · rw[hGn _ (pow_ne_zero _ hz),exteriorLift]
          dsimp[F]
          rw[mul_pow,←Complex.exp_nat_mul]
          congr 2
          field_simp [show (d:ℂ)≠0 by exact_mod_cast hd0.ne']
      obtain ⟨J,γ,hJ,hγ,hJ0,hMark,hPow,hDeck⟩:=
        actual_marked_global_power_QC_lift hd hG hG0 (w:=1) (v:=F 1) one_ne_zero (hFpow 1)
      let J':ℂ≃ₜℂ:=hJ.1.1.homeomorph J
      have hJe:(⇑J':ℂ→ℂ)=J:=funext fun z=>IsHomeomorph.homeomorph_apply _ _ _
      have hJ'QC:IsQCAnalytic J' γ:=hJe.symm ▸ hJ
      have hEqP:EqOn J F ({0}:Set ℂ)ᶜ:=by
        have hZ:IsPreconnected ({0}:Set ℂ)ᶜ:=
          (isConnected_compl_singleton_of_one_lt_rank (by simp[Complex.rank_real_complex]) (0:ℂ)).isPreconnected
        apply actual_power_lifts_agree_on_connected hd0 hZ hJ.1.1.continuous.continuousOn hFc.continuousOn
          (fun z hz=>mul_ne_zero hz (Complex.exp_ne_zero _))
          (fun z hz=>(hPow z).trans (hFpow z).symm)
          (show (1:ℂ)∈({0}:Set ℂ)ᶜ from one_ne_zero)
          hMark
      have hMatch:∀z:ℂ,r<‖z‖→‖z‖<s→J' z=G₀ z:=by
        intro z hz₁ hz₂
        have hz:z≠0:=norm_pos_iff.1 (zero_lt_one.trans (hr1.trans hz₁))
        have hFar:R<‖z^d‖:=by rw[norm_pow];exact hrPow.trans_le (pow_le_pow_left₀ (zero_lt_one.trans hr1).le hz₁.le d)
        rw[hJe,hEqP hz,hForm _ hz]
        dsimp[F]
        rw[actual_logLiftTower_outer _ _ hFar,hSame _ hz₁ hz₂]
        congr 2
        field_simp [show (d:ℂ)≠0 by exact_mod_cast hd0.ne']
      obtain ⟨G',b',hG',hb',hGJ,hGO⟩:=
        actual_round_overlap_QC_overwrite (zero_lt_one.trans hR) hr hs hK hG₀ hJ'QC hK₀
          (hγ.trans hb) hMatch
      refine ⟨G',b',hG',hb',?_,?_⟩
      · rw[hGJ (mem_closedBall_self (zero_le_one.trans hR.le)),hJe,hJ0]
      · intro z hz
        by_cases hzn:‖z‖≤R
        · rw[hGJ (mem_closedBall_zero_iff.2 hzn),hJe,hEqP hz,exteriorLift,logLiftTower]
          dsimp only
          rw[ite_eq_left hzn]
        · rw[hGO (fun h=>hzn (mem_ball_zero_iff.1 h).le),hForm _ hz,exteriorLift,
            actual_logLiftTower_outer _ _ (lt_of_not_ge hzn)]
  choose G b hG hb hGzero hGform using hExist
  refine ⟨G,b,hG,hb,hGzero,hGform,?_,?_,?_⟩
  · intro n z hz
    have hz0:z≠0:=norm_pos_iff.1 (zero_lt_one.trans (hr1.trans hz))
    by_cases he:R<‖z‖
    · rw[hGform _ _ hz0,hForm _ hz0,exteriorLift,actual_logLiftTower_outer _ _ he]
    · have hzR:‖z‖≤R:=not_lt.mp he
      have hFar:R<‖z^d‖:=by
        rw[norm_pow];exact hrPow.trans_le (pow_le_pow_left₀ (zero_lt_one.trans hr1).le hz.le d)
      cases n with
      |zero=>exact hGform 0 z hz0 |>.trans (hForm z hz0).symm
      |succ n=>
        rw[hGform _ _ hz0,hForm _ hz0,exteriorLift,logLiftTower]
        dsimp only
        rw[ite_eq_left hzR,
          actual_logLiftTower_outer _ _ hFar,hSame _ hz (hzR.trans_lt hs)]
        congr 2
        field_simp [show (d:ℂ)≠0 by exact_mod_cast hd0.ne']
  · intro n z hz
    by_cases hz0:z=0
    · subst z;simp[hGzero,zero_pow hd0.ne']
    · rw[hGform _ _ hz0,hGform _ _ (pow_ne_zero _ hz0)]
      exact actual_logLiftTower_power hd0 hz
  · intro n z hzn
    by_cases hz0:z=0
    · subst z;exact hGzero n
    · rw[hGform _ _ hz0,exteriorLift,actual_logLiftTower_inner_zero_all hd0 hR hρR hZero _ _ hzn,Complex.exp_zero,mul_one]
end GeneralMultibrot.ActualPrimitiveRoundZeroTwistQCTower

/- Uniform old-cycle multiplier lower bound on a literal normalized
degree-d conformal collar. Uses actual critical orbit quotients, not
an assumption of uniform old repelling derivative. -/
module
public import GeneralMultibrot.UnboundedAreaCriticalRatios
public import GeneralMultibrot.ElementarySchottkyConsequences
public import GeneralMultibrot.UnboundedActualL41
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedAreaCriticalModel GeneralMultibrot.UnboundedAreaCriticalRatios
open GeneralMultibrot.ElementarySchottkyConsequences
open GeneralMultibrot.UnboundedDelayBasinRatio
namespace GeneralMultibrot.UnboundedAreaOldMultiplierLower
set_option maxHeartbeats 2000000

theorem actual_uniform_old_multiplier_lower {d:ℕ}(hd:2≤d){eF:ℝ}(hF:0<eF)(hF1:eF≤1):
    ∃ ε ρ:ℝ,0<ε∧ε<1∧0<ρ∧ρ≤eF/8∧
    ∀(ψ:ℂ → ℂ)(p k:ℕ),0<p → 2≤k→
      DifferentiableOn ℂ ψ (ball 0 (1+eF))→
      (∀μ∈ball (0:ℂ) 1,∃z,ExactPeriodicPoint d (ψ μ) z (k*p)∧
        ‖cycleMultiplier d (ψ μ) z (k*p)‖=‖μ‖^(d-1))→
      (∀μ∈ball (0:ℂ) (1+eF),μ≠0 → ∀i j:ℕ,i<j → j≤2*(k*p)→
        orbitPoint d (ψ μ) 0 i≠orbitPoint d (ψ μ) 0 j)→
      ∀ζ:ℂ,‖ζ‖=1 → ∀μ∈ball ζ ρ,∀z,ExactPeriodicPoint d (ψ μ) z p→
        ε≤‖cycleMultiplier d (ψ μ) z p‖:=by
  let a:=min (eF/8) (1/(4*(d:ℝ)))
  have ha:0<a:=lt_min (by positivity) (by positivity)
  have haF:a≤eF/8:=min_le_left _ _
  have haD:a≤1/(4*(d:ℝ)):=min_le_right _ _
  have ha8:a≤1/8:=by linarith
  let C:=128*(d:ℝ)^4/a^4
  obtain ⟨S₀,hS₀⟩:=schottky.disk C
  let S:=max 1 S₀
  let b₀:ℝ:=(1/4:ℝ)^(d-1)
  let ε:=min ((1:ℝ)/(512*S)) (min b₀ (1/2))
  have hS:1≤S:=le_max_left _ _
  have hε:0<ε:=by dsimp[ε,b₀];positivity
  refine ⟨ε,a,hε,(min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num)),ha,haF,?_⟩
  intro ψ p k hp hk hψ hcyc hdist ζ hζ μ hμ z hz
  let n:=k*p
  have hn:0<n:=Nat.mul_pos (by omega) hp
  have hpN:p<n:=by dsimp[n];nlinarith
  let b:ℂ:=((1-a:ℝ):ℂ)*ζ
  have hbn:‖b‖=1-a:=by rw [norm_mul,hζ,mul_one,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
  have hbζ:‖ζ-b‖=a:=by
    have he:ζ-b=(a:ℂ)*ζ:=by dsimp[b];push_cast;ring
    rw [he,norm_mul,hζ,mul_one,Complex.norm_real,Real.norm_of_nonneg ha.le]
  have hBall(w:ℂ)(hw:w∈ball b (4*a)):w∈ball (0:ℂ) (1+eF)∧w≠0:=by
    have hw':‖w-b‖<4*a:=mem_ball_iff_norm.1 hw
    constructor
    · rw [mem_ball_zero_iff]
      have h:=norm_add_le (w-b) b
      rw [sub_add_cancel,hbn] at h
      linarith
    · rintro rfl;rw [zero_sub,norm_neg,hbn] at hw';linarith
  have hNo(w:ℂ)(hw:w∈ball b (4*a)):
      orbitPoint d (ψ w) 0 n≠0∧orbitPoint d (ψ w) 0 (n+p)≠0∧
      orbitPoint d (ψ w) 0 n-orbitPoint d (ψ w) 0 (n+p)≠0:=by
    obtain ⟨hU,h0⟩:=hBall w hw
    refine ⟨?_,?_,sub_ne_zero.2 (hdist w hU h0 n (n+p) (by omega) (by omega))⟩
    · have h:=hdist w hU h0 0 n hn (by omega);rw [orbitPoint_zero] at h;exact h.symm
    · have h:=hdist w hU h0 0 (n+p) (by omega) (by omega);rw [orbitPoint_zero] at h;exact h.symm
  let G:ℂ → ℂ:=fun w=>orbitPoint d (ψ w) 0 n/(orbitPoint d (ψ w) 0 n-orbitPoint d (ψ w) 0 (n+p))
  have hPdiff(j:ℕ):DifferentiableOn ℂ (fun w=>orbitPoint d (ψ w) 0 j) (ball b (4*a)):=by
    have hh:=((differentiable_criticalOrbit d j).differentiableOn : DifferentiableOn ℂ (fun z:ℂ=>criticalOrbit d z j) univ).comp
      (hψ.mono (fun w hw=>(hBall w hw).1)) (mapsTo_univ _ _)
    simpa only [criticalOrbit,orbitPoint,Function.comp_def] using hh
  have hGd:DifferentiableOn ℂ G (ball b (4*a)):=(hPdiff _).div ((hPdiff _).sub (hPdiff _)) (fun w hw=>(hNo w hw).2.2)
  have hG01(w:ℂ)(hw:w∈ball b (4*a)):G w≠0∧G w≠1:=by
    obtain ⟨h1,h2,h3⟩:=hNo w hw
    refine ⟨div_ne_zero h1 h3,?_⟩
    intro he
    change orbitPoint d (ψ w) 0 n/(orbitPoint d (ψ w) 0 n-orbitPoint d (ψ w) 0 (n+p))=1 at he
    rw [div_eq_one_iff_eq h3] at he
    exact h2 (by linear_combination he)
  have hBb:b∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 (by rw [hbn];linarith)
  obtain ⟨z',hz',hm'⟩:=hcyc b hBb
  have hlam:1/2≤‖cycleMultiplier d (ψ b) z' n‖:=by
    rw [hm',hbn]
    have hD:=one_sub_pow_le (show 0≤1-a by linarith) (show 1-a≤1 by linarith) (d-1)
    have hda:(d:ℝ)*a≤1/4:=by
      have h:0<(d:ℝ):=by positivity
      have hh:4*(d:ℝ)*a≤1:=by simpa only [mul_comm a (4*(d:ℝ))] using (le_div_iff₀ (by positivity:0<4*(d:ℝ))).1 haD
      nlinarith
    have hcast:((d-1:ℕ):ℝ)≤(d:ℝ):=by exact_mod_cast Nat.sub_le d 1
    nlinarith only [hD,mul_le_mul_of_nonneg_right hcast ha.le,hda]
  have hDef:a≤1-‖cycleMultiplier d (ψ b) z' n‖:=by
    rw [hm',hbn]
    have hP:(1-a)^(d-1)≤1-a:=by
      simpa using pow_le_pow_of_le_one (show 0≤1-a by linarith) (show 1-a≤1 by linarith) (show (1:ℕ)≤d-1 by omega)
    linarith
  have hlam1:‖cycleMultiplier d (ψ b) z' n‖<1:=by linarith
  obtain ⟨Mb⟩:=actual_critical_model hd hz' hlam1
  have hDvd:¬n∣n+p:=by
    intro h
    have h':n∣p:=by simpa using Nat.dvd_sub h (dvd_refl n)
    exact (not_le_of_gt hpN) (Nat.le_of_dvd hp h')
  have hAt:=Crit.other_phase_ratio hd Mb hlam ha hDef hDvd
  have hGb:‖G b‖≤C:=by
    change ‖orbitPoint d (ψ b) 0 n/(orbitPoint d (ψ b) 0 n-orbitPoint d (ψ b) 0 (n+p))‖≤128*(d:ℝ)^4/a^4
    rw [norm_div,div_le_iff₀ (norm_pos_iff.2 (hNo b (mem_ball_self (by positivity))).2.2)]
    change ‖orbitPoint d (ψ b) 0 n‖≤(128*(d:ℝ)^4/a^4)*‖orbitPoint d (ψ b) 0 n-orbitPoint d (ψ b) 0 (n+p)‖ at hAt
    first | exact hAt | simpa only [mul_comm (128*(d:ℝ)^4/a^4)] using hAt
  have hμb:μ∈ball b (4*a/2):=by
    rw [mem_ball_iff_norm] at hμ ⊢
    have h:=norm_add_le (μ-ζ) (ζ-b)
    rw [sub_add_sub_cancel,hbζ] at h
    linarith
  have hμ4:μ∈ball b (4*a):=ball_subset_ball (by linarith) hμb
  have hGμ:‖G μ‖≤S:=(hS₀ G b (4*a) (by positivity) hGd hG01 hGb μ hμb).trans (le_max_right _ _)
  let lam:=‖cycleMultiplier d (ψ μ) z p‖
  by_cases hSmall:lam<b₀
  · have hB01:b₀≤1/4:=by dsimp[b₀];simpa using pow_le_pow_of_le_one (by norm_num:0≤(1/4:ℝ)) (by norm_num) (show (1:ℕ)≤d-1 by omega)
    have hlam1:lam<1:=by linarith
    obtain ⟨M⟩:=actual_critical_model hd hz hlam1
    have hMul:=M.multiplier_lower hd (show 0≤lam from norm_nonneg _)
    have hr:‖M.u‖≤1/4:=by
      by_contra! he
      have hh:=pow_lt_pow_left₀ he (by norm_num:0≤(1/4:ℝ)) (by omega:d-1≠0)
      exact (not_le_of_gt hSmall) (hh.le.trans hMul)
    have hRatio:=Crit.small_return_ratio hd M (show 0≤lam from norm_nonneg _) hr k (by omega)
    rw [mul_comm p k,show p*(k+1)=k*p+p by ring] at hRatio
    change ‖orbitPoint d (ψ μ) 0 n-orbitPoint d (ψ μ) 0 (n+p)‖≤512*lam*‖orbitPoint d (ψ μ) 0 n‖ at hRatio
    have hA:0<‖orbitPoint d (ψ μ) 0 n‖:=norm_pos_iff.2 (hNo μ hμ4).1
    have hC:‖orbitPoint d (ψ μ) 0 n‖≤S*‖orbitPoint d (ψ μ) 0 n-orbitPoint d (ψ μ) 0 (n+p)‖:=by
      change ‖orbitPoint d (ψ μ) 0 n/(orbitPoint d (ψ μ) 0 n-orbitPoint d (ψ μ) 0 (n+p))‖≤S at hGμ
      rwa [norm_div,div_le_iff₀ (norm_pos_iff.2 (hNo μ hμ4).2.2)] at hGμ
    have hC':1≤512*S*lam:=by
      refine le_of_mul_le_mul_right ?_ hA
      have h:=hC.trans (mul_le_mul_of_nonneg_left hRatio (by linarith:0≤S))
      nlinarith
    refine (min_le_left _ _).trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (le_of_not_gt hSmall))
end GeneralMultibrot.UnboundedAreaOldMultiplierLower

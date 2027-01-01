/- Uniform hard target placement at signed rotation 0<τ≤Q^(−θ).
All required numerical cutoff conditions are consequences of the true
record q=floor(Q^(θ/2)); root and sibling points are physically distinct. -/
module
public import GeneralMultibrot.UnboundedPhysicalParentWitness
public import GeneralMultibrot.UnboundedParameterChart
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open UnboundedParameterChart (T)
open ActualDynamicalRayOrder ActualCoLandingPeriod
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false

lemma reciprocal_phase_real {τ:ℝ}(hτ:0<τ)(hτ1:τ<1/2):
    T (Complex.log (phaseAngle τ))=(1/τ:ℝ):=by
  unfold phaseAngle
  have him:(((2*Real.pi*τ:ℝ):ℂ)*I).im=2*Real.pi*τ:=by simp
  rw [Complex.log_exp (by rw [him];nlinarith [Real.pi_pos]) (by rw [him];nlinarith [Real.pi_pos])]
  unfold T
  push_cast
  have hτ0:(τ:ℂ)≠0:=by exact_mod_cast hτ.ne'
  have hpi:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  field_simp [hτ0,hpi,Complex.I_ne_zero]

/-- All real numerical hard-range conditions after a uniform record cutoff.
No dependence on an old absolute period or a rotation history. -/
theorem actual_hard_target_numeric_cutoff {θ ρ b:ℝ}(hθ:0<θ)(hθ1:θ<1)(hρ:0<ρ)(hb:0<b):
    ∃ Q₀:ℕ,∀ Q:ℕ,Q₀≤Q→
      let q:=⌊(Q:ℝ)^(θ/2)⌋₊
      (100:ℝ)≤q∧12*Real.pi/(q:ℝ)<ρ∧2*Real.pi≤(q:ℝ)/3∧1/(q:ℝ)<b∧
      ∀ τ:ℝ,0<τ→τ≤(Q:ℝ)^(-θ)→
        τ<b∧τ<1/(q:ℝ)∧τ<1/2∧phaseAngle τ∈closedBall (1:ℂ) ρ∧phaseAngle τ≠1∧
        3*(q:ℝ)≤(T (Complex.log (phaseAngle τ))).re:=by
  have hphaseC:ContinuousAt phaseAngle (0:ℝ):=by unfold phaseAngle;fun_prop
  obtain ⟨δ,hδ,hPhase⟩:=Metric.continuousAt_iff.1 hphaseC ρ hρ
  let L:=max 100 (max (12*Real.pi/ρ+1) (max (6*Real.pi) (max (1/b+1) (1/δ+1))))
  have ht:Tendsto (fun Q:ℕ=>(Q:ℝ)^(θ/2)) atTop atTop:=(tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have hqT:Tendsto (fun Q:ℕ=>(⌊(Q:ℝ)^(θ/2)⌋₊:ℕ)) atTop atTop:=tendsto_nat_floor_atTop.comp ht
  have hqR:Tendsto (fun Q:ℕ=>((⌊(Q:ℝ)^(θ/2)⌋₊:ℕ):ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp hqT
  obtain ⟨Q₀,hQ₀⟩:=eventually_atTop.1 ((eventually_ge_atTop (2:ℕ)).and (hqR.eventually_ge_atTop L))
  refine ⟨Q₀,?_⟩
  intro Q hQ q
  obtain ⟨hQ2,hqL⟩:=hQ₀ _ hQ
  have hq100:(100:ℝ)≤q:=(le_max_left _ _).trans hqL
  have hq0:0<(q:ℝ):=by linarith
  have hQpos:0<(Q:ℝ):=by exact_mod_cast (show 0<Q by omega)
  have hρq:12*Real.pi/ρ+1≤(q:ℝ):=(le_max_left _ _).trans ((le_max_right _ _).trans hqL)
  have hρq':12*Real.pi/(q:ℝ)<ρ:=by
    -- explicitly use the stronger estimate with positive spare ρ
    rw [div_lt_iff₀ hq0]
    have h : 12*Real.pi/ρ<(q:ℝ):=by linarith [hρq]
    rw [div_lt_iff₀ hρ] at h
    nlinarith
  have hπq:2*Real.pi≤(q:ℝ)/3:=by
    have h:6*Real.pi≤(q:ℝ):=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hqL))
    linarith
  have hbq:1/(q:ℝ)<b:=by
    have h:1/b+1≤(q:ℝ):=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hqL)))
    have h':1/b<(q:ℝ):=by linarith
    rwa [div_lt_iff₀ hb,mul_comm,←div_lt_iff₀ hq0] at h'
  have hδq:1/(q:ℝ)<δ:=by
    have h:1/δ+1≤(q:ℝ):=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hqL)))
    have h':1/δ<(q:ℝ):=by linarith
    rwa [div_lt_iff₀ hδ,mul_comm,←div_lt_iff₀ hq0] at h'
  refine ⟨hq100,hρq',hπq,hbq,?_⟩
  intro τ hτ hτQ
  have hqpow:(q:ℝ)≤(Q:ℝ)^(θ/2):=Nat.floor_le (by positivity)
  have hq2:(q:ℝ)^2≤(Q:ℝ)^θ:=by
    have h:=pow_le_pow_left₀ hq0.le hqpow 2
    have hPow:((Q:ℝ)^(θ/2))^2=(Q:ℝ)^θ:=by rw [←Real.rpow_natCast,←Real.rpow_mul hQpos.le];congr 1;ring
    exact h.trans_eq hPow
  have hτprod:τ*(q:ℝ)^2≤1:=by
    have h1:=mul_le_mul_of_nonneg_left hq2 hτ.le
    have h2:=mul_le_mul_of_nonneg_right hτQ (Real.rpow_nonneg hQpos.le θ)
    have he:(Q:ℝ)^(-θ)*(Q:ℝ)^θ=1:=by rw [Real.rpow_neg hQpos.le,inv_mul_cancel₀ (Real.rpow_pos_of_pos hQpos _).ne']
    linarith
  have hτq:τ<1/(q:ℝ):=by
    rw [lt_div_iff₀ hq0]
    have hA:0<τ*(q:ℝ):=by positivity
    have hB:τ*(q:ℝ)<τ*(q:ℝ)^2:=by
      have hC:(q:ℝ)<(q:ℝ)^2:=by nlinarith [mul_pos hq0 (show 0<(q:ℝ)-1 by linarith)]
      exact mul_lt_mul_of_pos_left hC hτ
    linarith
  have hτhalf:τ<1/2:=hτq.trans (by rw [div_lt_iff₀ hq0];linarith)
  have hξ:phaseAngle τ∈closedBall (1:ℂ) ρ:=by
    have hdist:dist τ 0<δ:=by simpa [Real.dist_eq,abs_of_pos hτ] using hτq.trans hδq
    have hP:=hPhase hdist
    apply ball_subset_closedBall
    simpa [mem_ball,phaseAngle] using hP
  have hξne:phaseAngle τ≠1:=by
    intro he
    have hh:phaseAngle τ=phaseAngle 0:=by simpa [phaseAngle] using he
    obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 hh
    have hj0:(0:ℤ)<j:=by exact_mod_cast (show (0:ℝ)<(j:ℝ) by linarith)
    have hj1:j<1:=by exact_mod_cast (show (j:ℝ)<(1:ℝ) by linarith)
    omega
  have hRight:3*(q:ℝ)≤(T (Complex.log (phaseAngle τ))).re:=by
    rw [reciprocal_phase_real hτ hτhalf,Complex.ofReal_re]
    rw [le_div_iff₀ hτ]
    have hQ:(3:ℝ)*(q:ℝ)≤(q:ℝ)^2:=by nlinarith [mul_nonneg hq0.le (show 0≤(q:ℝ)-3 by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hQ hτ.le]
  exact ⟨hτq.trans hbq,hτq,hτhalf,hξ,hξne,hRight⟩

variable [Deg:CuspDegree]

/-- Actual old root, sibling root and hard target in the genuine physical
closed component chart. Distinctness is literal by the true Jordan chart,
not a formal coincidence in an abstract multiplier sheet. -/
theorem actual_named_hard_target_placement {ε K C₂ B RT ρ l M t:ℝ}{Q₀ Q p k q:ℕ}{a c:ℂ}{Φ:ℂ→ℂ}
    (R:NamedParentRecord ε K C₂ B RT ρ l M t Q₀ Q p k a c Φ)
    (hq:2≤q){τ:ℝ}(hτ:0<τ)(hτq:τ<1/(q:ℝ)):
    let ξ:=phaseAngle (τ/((Deg.d-1:ℕ):ℝ))
    let η:=phaseAngle (1/((q:ℝ)*((Deg.d-1:ℕ):ℝ)))
    R.F 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) a)∧
    R.F η∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c)∧
    R.F ξ∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c)∧
    R.F ξ≠R.F 1∧R.F η≠R.F 1∧R.F ξ≠R.F η:=by
  intro ξ η
  have hξ:ξ∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.2 (le_of_eq (norm_phaseAngle _))
  have hη:η∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.2 (le_of_eq (norm_phaseAngle _))
  have h1:(1:ℂ)∈closedBall 0 1:=by simp
  have hAnc:R.F 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) a):=by
    rw [R.hAttach,←R.parComponent]
    have hcF:ContinuousOn R.FPar (closure (ball (0:ℂ) 1)):=by rw [closure_ball _ (by norm_num:(1:ℝ)≠0)];exact R.hFPar
    have hI:=hcF.image_closure
    have hζ:R.ζ∈closure (ball (0:ℂ) 1):=by rw [closure_ball _ (by norm_num:(1:ℝ)≠0)];exact mem_closedBall_zero_iff.2 R.hζ.le
    apply closure_mono _ (hI ⟨R.ζ,hζ,rfl⟩)
    rintro z ⟨w,hw,rfl⟩
    rw [R.hEqPar hw]
    exact R.APar.ψ_maps hw
  have hSib:R.F η∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c):=by rw [←R.hImg];exact ⟨η,hη,rfl⟩
  have hTarget:R.F ξ∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c):=by rw [←R.hImg];exact ⟨ξ,hξ,rfl⟩
  have hd1:1≤((Deg.d-1:ℕ):ℝ):=by exact_mod_cast (show 1≤Deg.d-1 by have:=Deg.hd;omega)
  have hd0:0<((Deg.d-1:ℕ):ℝ):=by linarith
  have hqR:(2:ℝ)≤q:=by exact_mod_cast hq
  have hq0:0<(q:ℝ):=by linarith
  let u:=τ/((Deg.d-1:ℕ):ℝ)
  let v:=1/((q:ℝ)*((Deg.d-1:ℕ):ℝ))
  have hu:0<u:=by dsimp [u];positivity
  have hv:0<v:=by dsimp [v];positivity
  have huv:u<v:=by dsimp [u,v];rw [show 1/((q:ℝ)*((Deg.d-1:ℕ):ℝ))=(1/(q:ℝ))/((Deg.d-1:ℕ):ℝ) by ring];exact div_lt_div_of_pos_right hτq hd0
  have hv1:v<1:=by dsimp [v];rw [div_lt_iff₀ (by positivity)];nlinarith [mul_nonneg (show 0≤(q:ℝ)-2 by linarith) (show 0≤((Deg.d-1:ℕ):ℝ)-1 by linarith)]
  have hNo {x y:ℝ}(hx:0≤x)(hy:y<1)(hxy:x<y):phaseAngle x≠phaseAngle y:=by
    intro he
    obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 he
    have hj0:j<0:=by exact_mod_cast (show (j:ℝ)<0 by linarith)
    have hj1:(-1:ℤ)<j:=by exact_mod_cast (show (-1:ℝ)<(j:ℝ) by linarith)
    omega
  refine ⟨hAnc,hSib,hTarget,?_,?_,?_⟩
  · intro he
    have h:=R.hFInj hξ h1 he
    have h':phaseAngle 0=phaseAngle u:=by simpa [ξ,u,phaseAngle] using h.symm
    exact hNo (by norm_num) (huv.trans hv1) hu h'
  · intro he
    have h:=R.hFInj hη h1 he
    have h':phaseAngle 0=phaseAngle v:=by simpa [η,v,phaseAngle] using h.symm
    exact hNo (by norm_num) hv1 hv h'
  · intro he
    exact hNo hu.le hv1 huv (R.hFInj hξ hη he)

end GeneralMultibrot.ActualSibling21

/- Actual positive child correction and return to its hyperbolic
center. The chosen width is 1/3, hence the true disk critical mark
is 1/2 and the critical first return is (1/2)^d. -/
module
public import GeneralMultibrot.ActualNegativeStageC
public import GeneralMultibrot.ActualStageEGeometry
public import GeneralMultibrot.ActualModelPrescribedRadius
public import GeneralMultibrot.SatellitePrescribedAttractingModel
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real unitInterval
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.CenterBasinChart
open GeneralMultibrot.SatelliteTwoCoords (Hp Conf)
open GeneralMultibrot.SatelliteNegativeMarkQuantitative
open GeneralMultibrot.SatelliteActualParentReturn
open GeneralMultibrot.SatelliteNormalizedHalfPlaneModel GeneralMultibrot.SatelliteComplexDiskNormalization
open GeneralMultibrot.BasinCriticalRadius GeneralMultibrot.SatelliteActualAttractingModel
open GeneralMultibrot.AttractingBasinImmediate GeneralMultibrot.ActualLogRayDepth
open GeneralMultibrot.SatellitePrescribedAttractingModel GeneralMultibrot.SatelliteMovingNormalizedReturn GeneralMultibrot.SatelliteMultiplierRadiusQuadratic
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 2200000

lemma positive_fixed_width_scalar {d:ℕ}(hd:2≤d):
    let b:ℝ:=(1/2:ℝ)^d
    let v:ℝ:=((1/2:ℝ)-b)/(1-(1/2)*b)
    0<b∧b≤1/4∧1/4≤v∧v≤1/2∧chi (1/3) (b:ℂ)=(v:ℂ):=by
  intro b v
  have hb:0<b:=pow_pos (by norm_num) _
  have hb1:b≤1/4:=by
    dsimp [b];have hh:=pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1) hd
    norm_num at hh;exact hh
  have hD:0<1-(1/2:ℝ)*b:=by linarith
  have hvl:1/4≤v:=by dsimp [v];apply (le_div_iff₀ hD).2;nlinarith
  have hvu:v≤1/2:=by dsimp [v];apply (div_le_iff₀ hD).2;nlinarith
  refine ⟨hb,hb1,hvl,hvu,?_⟩
  unfold chi v
  push_cast
  have he:(1:ℂ)-(1/2:ℂ)*(b:ℂ)≠0:=by
    have h:(((1-(1/2:ℝ)*b:ℝ):ℂ))≠0:=Complex.ofReal_ne_zero.2 hD.ne'
    push_cast at h;exact h
  have he2:(2:ℂ)-(b:ℂ)≠0:=by
    have h:(((2-b:ℝ)):ℂ)≠0:=Complex.ofReal_ne_zero.2 (by linarith)
    push_cast at h;exact h
  have he4:(4:ℂ)-2*(b:ℂ)≠0:=by
    have h:(((4-2*b:ℝ)):ℂ)≠0:=Complex.ofReal_ne_zero.2 (by linarith)
    push_cast at h;exact h
  have he4':(4:ℂ)-(b:ℂ)*2≠0:=by simpa only [mul_comm] using he4
  field_simp [he,he2,he4,he4']
  ring_nf
  field_simp [he4']
  ring

lemma positive_fixed_width_marks {d:ℕ}(hd:2≤d):
    radius (1/3)=(1/2:ℝ) ∧
      marks d 1 (1/3) 0=(1/2:ℂ)∧marks d 1 (1/3) 1=(1/2:ℂ)^d:=by
  have hR:radius (1/3)=(1/2:ℝ):=by norm_num [radius]
  refine ⟨hR,?_,?_⟩
  · change (radius (1/3):ℂ)=1/2;rw [hR];norm_num
  · rw [first_mark (by omega:d>0) (by norm_num : 0<(1/3:ℝ)) (by norm_num : (1/3:ℝ)<1),hR,one_mul]
    norm_num

/-- Complete positive-side correction for the actual prescribed
multiplier radius, with true critical prefix and real external ray.
The constants depend on d only, not the physical period. -/
theorem actual_positive_stage_E {d:ℕ}(hd:2≤d):
    ∃ K:ℝ,1≤K∧∃ r∈Ioo (0:ℝ) 1,(1/2:ℝ)≤r∧r=chartRadius d (1/3)∧
      ∀ {n:ℕ}{c:ℂ},c∈attractingPeriodLocus d n→∀ A:HyperbolicMultiplierChart d n c,
        let p:=A.ψ (r:ℂ)
        ∃ Φ:ℂ→ℂ,Conf Φ (fatouComponent d p 0)∧Φ Complex.I=0∧
          (∀ z∈Hp,(criticalIter d p)^[n] (Φ z)=Φ (normalizedReturn d 1 (1/2) z))∧
        ∃ B:ℂ→ℂ,∃ hB:JordanChart B,
          EqOn B (Φ∘toHalfPlane (1/2)) (ball 0 1)∧
          ∃ L:ℂ,∃ hL:L.re≤0,∃ hLog:exp L=chi (1/3) ((1/2:ℂ)^d),L.im=0∧
        ∀ u:ℂ,∀ hu:‖u‖=1,∀ θ:ℝ,∀ hθ:exp (θ*Complex.I)=chi (1/3) u,|θ|≤10→
        ∀ y:ℂ,∀ R:Path (B u) y,∀ ζ:unitInterval→ℂ,
          (∀ t:unitInterval,0<t→0<(ζ t).re∧R t=logRay d hd p (ζ t))→
          (∀ t,R t∉criticalPrefixSet d p n)→∀ ℓ:ℝ,0≤ℓ→
          Short (criticalPrefixSet d p n)ᶜ (ed (criticalPrefixSet d p n))
            ((mapOn (kapP (q:=1/3) (by norm_num) (by norm_num)
                hL
                (b:=(1/2:ℂ)^d) (by norm_num [norm_pow];exact pow_le_one₀ (by norm_num) (by norm_num))
                hu.le hLog hθ)
              hB.cont (fun t=>mem_closedBall_zero_iff.2 (kap_norm (by norm_num) (by norm_num)
                hL t.property.1))).trans R) ℓ→
        ∃ G:BasinRayFrame,G.z=0∧G.U=fatouComponent d A.center 0∧
          G.E=criticalPrefixSet d A.center n∧
          (∀ t:unitInterval,0<t→G.R t=logRay d hd A.center (ζ t))∧
          Short G.Eᶜ (ed G.E) G.path (K*(1+ℓ)):=by
  obtain ⟨C,hC,e,hStageE⟩:=actual_critical_stage_E
  obtain ⟨r,hr,hrLow,hrEq,hrdef,hrdef',hModel⟩:=actual_model_prescribed_radius hd (q:=1/3) (by norm_num) (by norm_num)
  obtain ⟨hT,hBzero,hBone⟩:=positive_fixed_width_marks hd
  let b:ℝ:=(1/2:ℝ)^d
  let v:ℝ:=((1/2:ℝ)-b)/(1-(1/2)*b)
  obtain ⟨hb,hb1,hv,hv1,hχ⟩:=positive_fixed_width_scalar hd
  let L:ℂ:=((Real.log v:ℝ):ℂ)
  have hv0:0<v:=by linarith
  have hL:L.re≤0:=Real.log_nonpos hv0.le (by linarith)
  have hLog:exp L=chi (1/3) ((1/2:ℂ)^d):=by
    change exp ((Real.log v:ℝ):ℂ)=_
    rw [←Complex.ofReal_exp,Real.exp_log hv0]
    have hh:chi (1/3) (b:ℂ)=(v:ℂ):=hχ
    rw [←hh]
    congr 1
    dsimp [b];push_cast;ring
  have hLNorm:‖L‖≤Real.log 4:=by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (show Real.log v≤0 from hL)]
    rw [←Real.log_inv]
    apply Real.log_le_log (by positivity)
    rw [inv_eq_one_div]
    exact (div_le_iff₀ hv0).2 (by linarith)
  let W:=16*(256*(2*‖π*Complex.I-L‖+2*(10+π)+1)/(1/4)+2)+1
  have hW:1≤W:=by
    dsimp [W]
    have h:=Real.pi_pos
    linarith [norm_nonneg (π*Complex.I-L)]
  let K:=C*(1/(1-r))^e*(1+W)
  have hr1:1≤1/(1-r):=(le_div_iff₀ (by linarith [hr.2])).2 (by linarith [hr.1])
  have hK:1≤K:=by
    dsimp [K]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hr1)) (by linarith)
  obtain ⟨r',hr',hp',hRoot',_,_,hUnique⟩:=actual_multiplier_radius_defect hd (q:=1/3) (by norm_num) (by norm_num)
  have hrchart:r=chartRadius d (1/3):=by
    rw [hUnique r ⟨hr.1.le,hr.2.le⟩ hrEq,hRoot']
    simp [chartRadius,widthParam]
  refine ⟨K,hK,r,hr,by rw [hT] at hrLow;exact hrLow,hrchart,?_⟩
  intro n c hc A p
  have hn:=A.center_exact.1
  obtain ⟨Φ,hΦ,hΦ0,hConj⟩:=hModel hc A 1 1 (by simp) (by simp)
  -- the source uses r·1 and width radius(1/3); both are exact equalities.
  simp only [mul_one] at hΦ hΦ0 hConj
  have hConj':∀ z∈Hp,(criticalIter d p)^[n] (Φ z)=Φ (normalizedReturn d 1 (1/2) z):=by
    simpa only [hT] using hConj
  refine ⟨Φ,hΦ,hΦ0,hConj',?_⟩
  have hConj0:∀ z∈Hp,(criticalIter d p)^[n] (Φ z)=Φ (normalizedReturn d 1 (radius (1/3)) z):=hConj
  obtain ⟨hP,hPB,hFix,hMarks⟩:=physical_negative_open_chart (d:=d) (n:=n) hd (c:=p) (ξ:=1)
    (by simp) (q:=1/3) (by norm_num) (by norm_num) hΦ hΦ0 hConj0
  obtain ⟨a,ha,hPer,hMult,hMu,h0,hCycle,hDist,hJ⟩:=actual_hyperbolic_phase_geometry hd hc A (r:ℂ)
    (by rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonneg hr.1.le];exact hr.2)
  let P:=Φ∘toHalfPlane (radius (1/3))
  have hAll (j:ℕ)(hj:j≤1):‖marks d 1 (1/3) j‖≤1-(1/3:ℝ)∧
      P (marks d 1 (1/3) j)=orbitPoint d p 0 (j*n):=by
    refine ⟨?_,hMarks j⟩
    interval_cases j
    · rw [hBzero];norm_num
    · rw [hBone,norm_pow]
      have hb':‖(1/2:ℂ)‖=1/2:=by norm_num
      rw [hb'];have hh:(1/2:ℝ)^d≤1/4:=hb1;linarith
  obtain ⟨B,S,hB,hBΦ,hOld,hBs,hBj,hNew,hOnly⟩:=
    actual_all_phase_mark_bound hd hn (show 0<(1:ℕ) by norm_num) h0 hCycle hDist hJ hP hPB
      (rfl:P 0=P 0) hFix (marks d 1 (1/3)) (by norm_num) hAll
  refine ⟨B 0,hB,by simpa only [hT] using hBΦ,L,hL,hLog,by simp [L],?_⟩
  intro u hu θ hθ hθ10 y R ζ hR hRayAvoid ℓ hℓ hShort
  have hCrit:B 0 (1/2:ℂ)=0:=by
    have hh:=hBj 0 (by norm_num);rw [hBzero] at hh
    simpa [orbitPoint] using hh
  have hχ0:chi (1/3) (1/2:ℂ)=0:=by norm_num [chi]
  have hPrior (z:ℂ)(hz:z∈closedBall 0 1)(hz0:z≠(1/2:ℂ)):B 0 z∉criticalPrefixSet d p n:=by
    have he:z∉range (fun j:Fin 1=>marks d 1 (1/3) j):=by
      rintro ⟨j,rfl⟩
      have hj:(j:ℕ)=0:=by have:=j.isLt;omega
      exact hz0 (by change marks d 1 (1/3) j.val=1/2;rw [hj,hBzero])
    simpa using hOnly z hz he
  obtain ⟨D⟩:=fatou_basin_disc hd p 0 h0
  obtain ⟨D'⟩:=actual_basinDisc_closed_of_jordan D (criticalPhase_bounded hd p 0) (hJ 0 hn)
  have hbN:‖(1/2:ℂ)^d‖≤1:=by rw [norm_pow,show ‖(1/2:ℂ)‖=1/2 by norm_num];exact pow_le_one₀ (by norm_num) (by norm_num)
  have hLow:(1/4:ℝ)≤‖exp L‖:=by
    change (1/4:ℝ)≤‖exp ((Real.log v:ℝ):ℂ)‖
    rw [←Complex.ofReal_exp,Real.exp_log hv0,Complex.norm_real,Real.norm_of_nonneg hv0.le];exact hv
  have hHigh:‖exp L‖≤1-(1/4:ℝ):=by
    change ‖exp ((Real.log v:ℝ):ℂ)‖≤_
    rw [←Complex.ofReal_exp,Real.exp_log hv0,Complex.norm_real,Real.norm_of_nonneg hv0.le];linarith
  obtain ⟨u',hu',hLanding,R',hR',hGeo⟩:=actual_positive_stage_E_geometry
    hB (hBs 0 hn) (q:=1/3) (δ:=1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (b₀:=1/2) (by norm_num) hbN hu hCrit hχ0 hL hLog hθ hLow hHigh
    (criticalPrefixSet_nonempty _ _ hn) hPrior D' R hRayAvoid hℓ hShort
  have hGeoCost:
      (16*(256*(2*‖π*Complex.I-L‖+2*|θ-π|+1)/(1/4)+2)+1)*(1+ℓ)≤W*(1+ℓ):=by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    dsimp [W]
    have hθB:|θ-π|≤10+π:=by
      have hh:=abs_sub θ π;rw [abs_of_pos Real.pi_pos] at hh;linarith
    gcongr
  have hNew:=hGeo.mono hGeoCost
  have hRphys (t:unitInterval)(ht:0<t):0<(ζ t).re∧R' t=logRay d hd p (ζ t):=by rw [hR'];exact hR t ht
  have hAvoid' (t:unitInterval):R' t∉cycleMarkSet d p 0 n:=by
    rw [hR'];exact hRayAvoid t
  obtain ⟨G,hGz,hGU,hGE,hGR,hGS⟩:=hStageE hd hc A r hr.1.le hr.2 D' u' hu' y R' ζ
    hRphys hAvoid' _ (by positivity) hNew
  refine ⟨G,hGz,hGU,hGE,hGR,hGS.mono ?_⟩
  dsimp [K]
  have hPos:0≤C*(1/(1-r))^e:=by positivity
  calc _≤(C*(1/(1-r))^e)*((1+W)*(1+ℓ)):=mul_le_mul_of_nonneg_left (by nlinarith) hPos
       _=_:=by ring

end GeneralMultibrot.ActualMotionQuasisymmetry

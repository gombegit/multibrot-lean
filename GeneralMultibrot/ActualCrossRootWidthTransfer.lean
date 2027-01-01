/- Apply the actual L4.1 cross-root polynomial loss to physical
width-parameter arms. Uniform in the old and new component periods. -/
module
public import GeneralMultibrot.ActualRootArmReparameterize
public import GeneralMultibrot.ActualCrossRootStageD
public import GeneralMultibrot.ActualRootTwoSidePre
public import GeneralMultibrot.ActualModelPrescribedRadius
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped unitInterval
open GeneralMultibrot.SatellitePrescribedAttractingModel GeneralMultibrot.SatelliteActualPairPathModels
open GeneralMultibrot.ActualLogRayDepth GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.SatelliteMovingNormalizedReturn GeneralMultibrot.SatelliteNegativeMarkQuantitative
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 2200000

lemma actual_width_half {d:ℕ}(hd:2≤d){q:ℝ}(hq:0<q)(hq3:q≤1/3):
    1/2≤chartRadius d q ∧ chartRadius d q<1:=by
  have ht:=radius_in q hq (by linarith)
  have hr:=chartRadius_nonzero hd (by rw [abs_of_pos hq];linarith) hq.ne'
  have he:widthParam q=radius q:=by simp [widthParam,abs_of_pos hq]
  have hR:=multiplier_radius_lower hd ht.1 ht.2 hr.1.1 (by rw [←he];exact hr.2.1)
  exact ⟨(radius_closed_range hq.le hq3).1.trans hR,hr.1.2⟩

theorem actual_cross_root_width_transfer {d:ℕ}(hd:2≤d):
    ∃ C:ℝ,1≤C∧∃ E:ℕ,∀ n k:ℕ,2≤k→∀ cp cc:ℂ,
      cp∈attractingPeriodLocus d n→cc∈attractingPeriodLocus d (n*k)→
      ∀ (Ap:HyperbolicMultiplierChart d n cp)(Ac:HyperbolicMultiplierChart d (n*k) cc)
        (Fp Fc:ℂ→ℂ),ContinuousOn Fp (closedBall 0 1)→ContinuousOn Fc (closedBall 0 1)→
        EqOn Fp Ap.ψ (ball 0 1)→EqOn Fc Ac.ψ (ball 0 1)→∀η:ℂ,‖η‖=1→Fp η=Fc 1→
      ∀ J:ℕ,2≤J→k≤J→∀ζ:ℂ,(d:ℝ)^(-((J*n:ℕ):ℝ))*(d:ℝ)^(k*n)<ζ.re→
          (d:ℝ)^(-((J*(n*k):ℕ):ℝ))*(d:ℝ)^(k*n)<ζ.re→
      ∀ (F G:ℝ→I→ℂ),
        let Q:=negativeWidth d k
        let c:=pairPath d Fp Fc η
        ContinuousOn (fun z:ℝ × I=>F z.1 z.2) (Icc 0 Q×ˢuniv)→
        ContinuousOn (fun z:ℝ × I=>G z.1 z.2) (Icc 0 (1/3)×ˢuniv)→
        F 0=G 0→
        (∀ q∈Icc 0 Q,F q 0=orbitPoint d (c (-q)) 0 (k*n) ∧ F q 1=logRay d hd (c (-q)) ζ∧
          ∀ t,F q t∉criticalPrefixSet d (c (-q)) (k*n))→
        (∀ q∈Icc (0:ℝ) (1/3),G q 0=orbitPoint d (c q) 0 (k*n) ∧ G q 1=logRay d hd (c q) ζ∧
          ∀ t,G q t∉criticalPrefixSet d (c q) (k*n))→
        ∀ ℓ:ℝ,0≤ℓ→
        Cls (criticalPrefixSet d (c (-Q)) (k*n))ᶜ (ed (criticalPrefixSet d (c (-Q)) (k*n))) (F Q) ℓ→
        Cls (criticalPrefixSet d (c (1/3)) (k*n))ᶜ (ed (criticalPrefixSet d (c (1/3)) (k*n))) (G (1/3)) (C*(J:ℝ)^E*(1+ℓ)):=by
  obtain ⟨C,hC,E,hD⟩:=actual_cross_root_stage_D hd
  refine ⟨C,hC,E,?_⟩
  intro n k hk cp cc hcp hcc Ap Ac Fp Fc hFp hFc hEp hEc η hη hAttach J hJ hkJ ζ hζ hζ' F G Q c hF hG hSame hFn hGn ℓ hℓ hLen
  have hn:=Ap.center_exact.1
  have hN:0<k*n:=Nat.mul_pos (by omega) hn
  obtain ⟨P,P',hP,hP',hPC,hPC',hTrans⟩:=hD n (n*k) cp cc hcp hcc Ap Ac
  have hEq:EqOn Fp P (closedBall 0 1):=actual_closed_chart_eqOn hFp hPC (fun v hv=>(hEp hv).trans (hP hv).symm)
  have hEq':EqOn Fc P' (closedBall 0 1):=actual_closed_chart_eqOn hFc hPC' (fun v hv=>(hEc hv).trans (hP' hv).symm)
  have hRoot:P η=P' 1:=by
    rw [←hEq (mem_closedBall_zero_iff.2 hη.le),←hEq' (mem_closedBall_zero_iff.2 (by simp))]
    exact hAttach
  obtain ⟨hQ,hQ3,_⟩:=negativeWidth_props hd hk
  have hQ1:Q<1:=by linarith
  have hr:=actual_width_half hd hQ hQ3
  have hr':=actual_width_half hd (q:=1/3) (by norm_num) (by norm_num)
  have hnq(q:ℝ)(hq:q∈Icc 0 Q):c (-q)=P ((chartRadius d q:ℂ)*η):=by
    have hqS:q∈Icc (-1:ℝ) 1:=⟨by linarith [hq.1],by linarith [hq.2]⟩
    have hR:=chartRadius_closed hd hqS
    have hμ:((chartRadius d q:ℂ)*η)∈closedBall (0:ℂ) 1:=by
      rw [mem_closedBall_zero_iff,norm_mul,hη,mul_one,norm_real,Real.norm_of_nonneg hR.1];exact hR.2
    rcases hq.1.eq_or_lt with he|he
    · have heq:q=0:=he.symm
      subst q
      simp only [neg_zero,pairPath_zero hd,chartRadius_zero hd,ofReal_one,one_mul]
      change pairPath d Fp Fc η 0=P η
      rw [pairPath_zero hd,←hAttach,hEq (mem_closedBall_zero_iff.2 hη.le)]
    · have hz:¬0≤-q:=by linarith
      have hEven:chartRadius d (-q)=chartRadius d q:=by simp [chartRadius,widthParam]
      rw [show c (-q)=Fp (η*(chartRadius d (-q):ℂ)) by simp [c,pairPath,hz],hEven,mul_comm]
      exact hEq hμ
  have hpq(q:ℝ)(hq:q∈Icc (0:ℝ) (1/3)):c q=P' ((chartRadius d q:ℂ)*1):=by
    have hR:=chartRadius_closed hd (s:=q) ⟨by linarith [hq.1],by linarith [hq.2]⟩
    have hμ:(chartRadius d q:ℂ)∈closedBall (0:ℂ) 1:=by
      rw [mem_closedBall_zero_iff,norm_real,Real.norm_of_nonneg hR.1];exact hR.2
    rw [show c q=Fc (chartRadius d q:ℂ) by simp [c,pairPath,hq.1],mul_one,hEq' hμ]
  obtain ⟨F',hF',hFL,hFR⟩:=actual_reparameterize_root_arm hd hQ hQ1 hnq hF
    (fun q hq=>(hFn q hq).1) (fun q hq=>(hFn q hq).2.1) (fun q hq=>(hFn q hq).2.2)
  obtain ⟨G',hG',hGL,hGR⟩:=actual_reparameterize_root_arm hd (Q:=1/3) (by norm_num) (by norm_num) hpq hG
    (fun q hq=>(hGn q hq).1) (fun q hq=>(hGn q hq).2.1) (fun q hq=>(hGn q hq).2.2)
  have hEq0:F' 1=G' 1:=hFR.trans (hSame.trans hGR.symm)
  have hN1:k*n≤J*n:=Nat.mul_le_mul_right n hkJ
  have hN2:k*n≤J*(n*k):=by rw [Nat.mul_comm k n];exact Nat.le_mul_of_pos_left _ (by omega)
  have ht:=hTrans η 1 hη norm_one hRoot J (k*n) hJ hN hN1 hN2 ζ hζ hζ'
    (chartRadius d Q) (chartRadius d (1/3)) hr.1 hr.2.le hr'.1 hr'.2.le F' G' hF' hG' hEq0 ℓ hℓ
  have hi:NearRootArm.shortAt d (k*n) (fun μ=>P (μ*η)) F' (chartRadius d Q) ℓ:=by
    unfold NearRootArm.shortAt
    rw [hFL]
    change Cls (criticalPrefixSet d (P ((chartRadius d Q:ℂ)*η)) (k*n))ᶜ (ed (criticalPrefixSet d (P ((chartRadius d Q:ℂ)*η)) (k*n))) (F Q) ℓ
    rw [←hnq Q ⟨hQ.le,le_rfl⟩]
    exact hLen
  have ho:=ht hi
  unfold NearRootArm.shortAt at ho
  rw [hGL] at ho
  change Cls (criticalPrefixSet d (P' ((chartRadius d (1/3):ℂ)*1)) (k*n))ᶜ (ed (criticalPrefixSet d (P' ((chartRadius d (1/3):ℂ)*1)) (k*n))) (G (1/3)) _ at ho
  rwa [←hpq (1/3) (by norm_num)] at ho

end GeneralMultibrot.ActualMotionQuasisymmetry

/- The true two-side physical arm assembly. The only geometric data in
the interface are the actual moving half-plane and closed disk charts,
the same actual continued ray and its actual local access at the root. -/
module
public import GeneralMultibrot.ActualRootTwoSidePre
public import GeneralMultibrot.ActualRootPrePair
public import GeneralMultibrot.ActualRootArmReparameterize
public import GeneralMultibrot.SatelliteContinuousFarCut
public import GeneralMultibrot.SatelliteActualPairRayFollow
public import GeneralMultibrot.ActualModelPrescribedRadius
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped unitInterval
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.SatelliteTwoCoords
open GeneralMultibrot.SatelliteNormalizedHalfPlaneModel GeneralMultibrot.SatelliteNegativeMarkQuantitative
open GeneralMultibrot.SatelliteStageCMarkControls GeneralMultibrot.SatelliteMovingNormalizedReturn
open GeneralMultibrot.SatelliteActualPairPathModels GeneralMultibrot.SatellitePrescribedAttractingModel
open GeneralMultibrot.SatelliteActualSingleReturn GeneralMultibrot.SatelliteContinuousFarCut GeneralMultibrot.SatelliteActualParentReturn
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ParabolicBasinMultiplierOne
open GeneralMultibrot.ActualMotionQuasisymmetry.RootArmMix
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 3200000

theorem actual_chartRadius_even (d:ℕ)(s:ℝ):chartRadius d (-s)=chartRadius d s:=by simp [chartRadius,widthParam]
lemma actual_chartRadius_half {d:ℕ}(hd:2≤d){q:ℝ}(hq:0<q)(hq3:q≤1/3):
    1/2≤chartRadius d q ∧ chartRadius d q<1:=by
  have ht:=radius_in q hq (by linarith)
  have hr:=chartRadius_nonzero hd (by rw [abs_of_pos hq];linarith) hq.ne'
  have he:widthParam q=radius q:=by simp [widthParam,abs_of_pos hq]
  have hR:=multiplier_radius_lower hd ht.1 ht.2 hr.1.1 (by rw [←he];exact hr.2.1)
  exact ⟨(radius_closed_range hq.le hq3).1.trans hR,hr.1.2⟩

theorem actual_root_physical_pair_from_closed_charts {d n k:ℕ}(hd:2≤d)(hk:2≤k)
    {cp cc:ℂ}(hcp:cp∈attractingPeriodLocus d n)(hcc:cc∈attractingPeriodLocus d (n*k))
    (Ap:HyperbolicMultiplierChart d n cp)(Ac:HyperbolicMultiplierChart d (n*k) cc)
    {Fp Fc:ℂ→ℂ}(hEp:EqOn Fp Ap.ψ (ball 0 1))(hEc:EqOn Fc Ac.ψ (ball 0 1))
    {η b:ℂ}(hη:‖η‖=1)(hAttach:Fp η=Fc 1)
    (hb:ExactPeriodicPoint d (Fc 1) b n)
    (hPrim:IsPrimitiveRoot (cycleMultiplier d (Fc 1) b n) k)
    (hξη:η^(d-1)=cycleMultiplier d (Fc 1) b n)
    {Φ Ψ:ℝ→ℂ→ℂ}{x u:ℝ→ℂ}{R:ℝ→ℝ→ℂ}{uRay:ℂ}(hRay:‖uRay‖=1)
    {h:ℝ}(hh:0<h)(v₀:ℝ)
    (hΦC:ContinuousOn (fun p:ℝ × ℂ=>Φ p.1 p.2) (Ioo (-1:ℝ) 1×ˢHp))
    (hModel:∀ s∈Ioo (-1:ℝ) 1,Conf (Φ s) (fatouComponent d (pairPath d Fp Fc η s) 0)∧Φ s Complex.I=0∧
      ∀ z∈Hp,(criticalIter d (pairPath d Fp Fc η s))^[n*k] (Φ s z)=
        Φ s (moving d k (cycleMultiplier d (Fc 1) b n) s z))
    (hΨCneg:ContinuousOn (fun p:ℝ × ℂ=>Ψ p.1 p.2) (Ico (-negativeWidth d k) 0×ˢclosedBall 0 1))
    (hΨCpos:ContinuousOn (fun p:ℝ × ℂ=>Ψ p.1 p.2) (Ioc (0:ℝ) (1/3)×ˢclosedBall 0 1))
    (hChart:∀ s∈Icc (-negativeWidth d k) (1/3),s≠0→JordanChart (Ψ s)∧EqOn (Ψ s) (Φ s∘toHalfPlane (widthParam s)) (ball 0 1))
    (hU:∀ s∈Icc (-negativeWidth d k) (1/3),s≠0→‖u s‖=1∧x s=Ψ s (u s))
    (hUn:∀ s∈Ico (-negativeWidth d k) 0,(∃ m:ℕ,0<m∧(diskPhase d (cycleMultiplier d (Fc 1) b n) (widthParam s))^[m] (u s)=u s)∧
      (diskPhase d (cycleMultiplier d (Fc 1) b n) (widthParam s))^[k] (u s)≠u s)
    (hUp:∀ s∈Ioc (0:ℝ) (1/3),chi s (u s)≠1)
    (hRC:ContinuousOn (fun p:ℝ × ℝ=>R p.1 p.2) (Icc (-1:ℝ) 1×ˢIcc 0 1))
    (hR:∀ s∈Icc (-1:ℝ) 1,x s∈frontier (fatouComponent d (pairPath d Fp Fc η s) 0)∧
      R s 0=x s∧∀ t>0,R s t=rayPt (fun z=>globalChi d hd z.1 z.2) (pairPath d Fp Fc η s) uRay (h*t))
    (hTail:∀ ε>0,∃ δ>0,∃ ϖ ϖ':ℝ→ℝ→ℂ,
      Tail (fun q=>Ψ (-q)) (Φ 0) (fun q=>x (-q)) v₀ ε δ ϖ ∧
      Tail Ψ (Φ 0) x v₀ ε δ ϖ' ∧ ϖ 0=ϖ' 0):
    let Q:=negativeWidth d k
    let c:=pairPath d Fp Fc η
    let ξ:=cycleMultiplier d (Fc 1) b n
    ∃ e:ℝ→ℂ,∃ F G:ℝ→I→ℂ,
      ContinuousOn (fun z:ℝ × I=>F z.1 z.2) (Icc 0 Q×ˢuniv) ∧
      ContinuousOn (fun z:ℝ × I=>G z.1 z.2) (Icc 0 (1/3)×ˢuniv) ∧
      F 0=G 0 ∧
      (∀ q∈Icc 0 Q,F q 0=orbitPoint d (c (-q)) 0 (k*n) ∧ F q 1=R (-q) 1 ∧
          ∀ t,F q t∉criticalPrefixSet d (c (-q)) (k*n)) ∧
      (∀ q∈Icc (0:ℝ) (1/3),G q 0=orbitPoint d (c q) 0 (k*n) ∧ G q 1=R q 1 ∧
          ∀ t,G q t∉criticalPrefixSet d (c q) (k*n)) ∧
      exp (thq e (fun q=>u (-q)) Q*Complex.I)=chi Q (u (-Q))∧|thq e (fun q=>u (-q)) Q|≤10 ∧
      exp (thq (fun _=>1) u (1/3)*Complex.I)=chi (1/3) (u (1/3))∧|thq (fun _=>1) u (1/3)|≤10 ∧
      (∀t,F Q t=if (t:ℝ)≤1/2 then Ψ (-Q) (kap Q (log (parentRootW d k ξ Q)) (thq e (fun q=>u (-q)) Q) (2*t)) else R (-Q) (2*t-1)) ∧
      (∀t,G (1/3) t=if (t:ℝ)≤1/2 then Ψ (1/3) (kap (1/3) (log (rootW d (1/3))) (thq (fun _=>1) u (1/3)) (2*t)) else R (1/3) (2*t-1)) :=by
  intro Q c ξ
  obtain ⟨hQ,hQ3,hQs⟩:=negativeWidth_props hd hk
  have hQ1:Q<1:=by linarith
  have hSSn(q:ℝ)(hq:q∈Ioc 0 Q):-q∈Ioo (-1:ℝ) 0:=⟨by linarith [hq.2],by linarith [hq.1]⟩
  have hSSp(q:ℝ)(hq:q∈Ioc 0 (1/3)):q∈Ioo (0:ℝ) 1:=⟨hq.1,by linarith [hq.2]⟩
  have hSn(q:ℝ)(hq:q∈Icc 0 Q):-q∈Ioo (-1:ℝ) 1:=⟨by linarith [hq.2],by linarith [hq.1]⟩
  have hSp(q:ℝ)(hq:q∈Icc (0:ℝ) (1/3)):q∈Ioo (-1:ℝ) 1:=⟨by linarith [hq.1],by linarith [hq.2]⟩
  have hSmallN(q:ℝ)(hq:q∈Ioc 0 Q):-q∈Icc (-Q) (1/3):=⟨by linarith [hq.2],by linarith [hq.1]⟩
  have hSmallP(q:ℝ)(hq:q∈Ioc (0:ℝ) (1/3)):q∈Icc (-Q) (1/3):=⟨by linarith [hq.1],hq.2⟩
  have hNside(q:ℝ)(hq:q∈Ioc 0 Q):-q∈Ico (-Q) 0:=⟨by linarith [hq.2],by linarith [hq.1]⟩
  have hWidthN(q:ℝ)(hq:0≤q):widthParam (-q)=radius q:=by simp [widthParam,abs_of_nonneg hq]
  have hWidthP(q:ℝ)(hq:0≤q):widthParam q=radius q:=by simp [widthParam,abs_of_nonneg hq]
  have hμn(q:ℝ)(hq:q∈Ioc 0 Q):(η*(chartRadius d (-q):ℂ))∈ball (0:ℂ) 1 ∧ c (-q)=Ap.ψ (η*(chartRadius d (-q):ℂ)):=by
    have hr:=chartRadius_nonzero hd (by rw [abs_neg,abs_of_pos hq.1];linarith [hq.2]) (by linarith [hq.1])
    have hμ:η*(chartRadius d (-q):ℂ)∈ball (0:ℂ) 1:=by
      rw [mem_ball_zero_iff,norm_mul,hη,one_mul,norm_real,Real.norm_of_nonneg hr.1.1.le];exact hr.1.2
    exact ⟨hμ,by rw [show c (-q)=Fp (η*(chartRadius d (-q):ℂ)) by simp [c,pairPath,show ¬0≤-q by linarith [hq.1]],hEp hμ]⟩
  have hμp(q:ℝ)(hq:q∈Ioc 0 (1/3)):(chartRadius d q:ℂ)∈ball (0:ℂ) 1∧c q=Ac.ψ (chartRadius d q:ℂ):=by
    have hr:=chartRadius_nonzero hd (by rw [abs_of_pos hq.1];linarith [hq.2]) hq.1.ne'
    have hμ:(chartRadius d q:ℂ)∈ball (0:ℂ) 1:=by
      rw [mem_ball_zero_iff,norm_real,Real.norm_of_nonneg hr.1.1.le];exact hr.1.2
    exact ⟨hμ,by rw [show c q=Fc (chartRadius d q:ℂ) by simp [c,pairPath,hq.1.le],hEc hμ]⟩
  have hc0:c 0=Fc 1:=pairPath_zero hd Fp Fc η
  obtain ⟨h0,hRootP⟩:=actual_root_prefix_separation hd (by omega:k>0) hb hPrim
  have hRoot0:(0:ℂ)∈interior (filledJuliaSet d (c 0)):=hc0.symm ▸ h0
  obtain ⟨hΦ0,hI0,hConj0⟩:=hModel 0 (by norm_num)
  have hRootAvoid:∀ v∈Hp,v≠Complex.I→Φ 0 v∉criticalPrefixSet d (c 0) (k*n):=by
    rw [hc0,Nat.mul_comm]
    change Conf (Φ 0) (fatouComponent d (c 0) 0) at hΦ0
    rw [hc0] at hΦ0
    exact actual_root_model_avoids_prefix hd (by omega) hb hPrim hΦ0 hI0
  have hRootStart:Φ 0 (cinv (rootW d 0))=orbitPoint d (c 0) 0 (k*n):=by
    rw [Nat.mul_comm]
    exact actual_root_corrected_start hd hI0 fun z hz=>by rw [←moving_zero (by omega:d>0)];exact hConj0 z hz
  obtain ⟨e,hEc0,_,he⟩:=actual_continuous_negative_cut_strong hd hk hPrim hQ hQs
  have hnC:ContinuousOn (fun p:ℝ × ℂ=>Ψ (-p.1) p.2) (Ioc 0 Q×ˢclosedBall 0 1):=
    hΨCneg.comp (f:=fun p:ℝ × ℂ=>(-p.1,p.2)) (by fun_prop) fun p hp=>⟨hNside _ hp.1,hp.2⟩
  have hpC:ContinuousOn (fun p:ℝ × ℂ=>Ψ p.1 p.2) (Ioc (0:ℝ) (1/3)×ˢclosedBall 0 1):=
    hΨCpos
  have hnF:ContinuousOn (fun p:ℝ × ℂ=>Φ (-p.1) p.2) (Icc 0 Q×ˢHp):=
    hΦC.comp (f:=fun p:ℝ × ℂ=>(-p.1,p.2)) (by fun_prop) fun p hp=>⟨hSn _ hp.1,hp.2⟩
  have hpF:ContinuousOn (fun p:ℝ × ℂ=>Φ p.1 p.2) (Icc (0:ℝ) (1/3)×ˢHp):=
    hΦC.mono fun p hp=>⟨hSp _ hp.1,hp.2⟩
  have hnM(q:ℝ)(hq:q∈Ioc 0 Q):Conf (Φ (-q)) (fatouComponent d (c (-q)) 0)∧Φ (-q) Complex.I=0∧
      ∀ z∈Hp,(criticalIter d (c (-q)))^[n] (Φ (-q) z)=Φ (-q) (normalizedReturn d ξ (radius q) z):=by
    obtain ⟨hF,hI,hRet⟩:=hModel (-q) (hSn q ⟨hq.1.le,hq.2⟩)
    refine ⟨hF,hI,?_⟩
    have h:=actual_pair_parent_single_return hd (by omega:k>0) hcp Ap hEp hη hξη hPrim (hSSn _ hq) hF hI hRet
    rwa [hWidthN _ hq.1.le] at h
  have hpM(q:ℝ)(hq:q∈Ioc 0 (1/3)):Conf (Φ q) (fatouComponent d (c q) 0)∧Φ q Complex.I=0∧
      ∀ z∈Hp,(criticalIter d (c q))^[n*k] (Φ q z)=Φ q (normalizedReturn d 1 (radius q) z):=by
    obtain ⟨hF,hI,hRet⟩:=hModel q (hSp q ⟨hq.1.le,hq.2⟩)
    refine ⟨hF,hI,?_⟩
    intro z hz
    have he:=moving_pos_actual (d:=d) (k:=k) (ξ:=ξ) (by omega) hq.1 (hSSp q hq).2 hz
    rw [hWidthP _ hq.1.le] at he
    exact (hRet z hz).trans (congrArg (Φ q) he)
  have hnCM(q:ℝ)(hq:q∈Icc 0 Q):c (-q)∈multibrotSet d:=by
    rcases hq.1.eq_or_lt with he|he
    · have :q=0:=he.symm
      rw [this,neg_zero]
      exact (mem_multibrotSet_iff_zero_mem_filled d _).2 (interior_subset hRoot0)
    · obtain ⟨hμ,hc⟩:=hμn q ⟨he,hq.2⟩
      rw [hc]
      exact attracting_mem_multibrotSet hd (connectedComponentIn_subset _ _ (Ap.ψ_maps hμ))
  have hpCM(q:ℝ)(hq:q∈Icc 0 (1/3)):c q∈multibrotSet d:=by
    rcases hq.1.eq_or_lt with he|he
    · have :q=0:=he.symm
      rw [this]
      exact (mem_multibrotSet_iff_zero_mem_filled d _).2 (interior_subset hRoot0)
    · obtain ⟨hμ,hc⟩:=hμp q ⟨he,hq.2⟩
      rw [hc]
      exact attracting_mem_multibrotSet hd (connectedComponentIn_subset _ _ (Ac.ψ_maps hμ))
  have hnR:ContinuousOn (fun p:ℝ × ℝ=>R (-p.1) p.2) (Icc 0 Q×ˢIcc 0 1):=
    hRC.comp (f:=fun p:ℝ × ℝ=>(-p.1,p.2)) (by fun_prop) fun p hp=>⟨Ioo_subset_Icc_self (hSn _ hp.1),hp.2⟩
  have hpR:ContinuousOn (fun p:ℝ × ℝ=>R p.1 p.2) (Icc (0:ℝ) (1/3)×ˢIcc 0 1):=
    hRC.mono fun p hp=>⟨Ioo_subset_Icc_self (hSp _ hp.1),hp.2⟩
  have hnU(q:ℝ)(hq:q∈Ioc 0 Q):‖u (-q)‖=1∧x (-q)=Ψ (-q) (u (-q))∧chi q (u (-q))≠e q:=by
    obtain ⟨hn,hx⟩:=hU (-q) (hSmallN q hq) (by linarith [hq.1])
    obtain ⟨hm,hnf⟩:=hUn (-q) (hNside _ hq)
    rw [hWidthN _ hq.1.le] at hm hnf
    exact ⟨hn,hx,(he q hq).2.2.2 _ hn hm hnf⟩
  have hpU(q:ℝ)(hq:q∈Ioc 0 (1/3)):‖u q‖=1∧x q=Ψ q (u q)∧chi q (u q)≠1:=by
    obtain ⟨hn,hx⟩:=hU q (hSmallP q hq) hq.1.ne'
    exact ⟨hn,hx,hUp q hq⟩
  have heSmall:δd d/8≤(1/50:ℝ):=by
    unfold δd;rw [div_div]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [show 2≤(d:ℝ) by exact_mod_cast hd]
  have P:=actual_negative_physical_pre hd hk hcp Ap hμn
    (hξ:=hPrim) (Φ:=fun q=>Φ (-q)) (Ψ:=fun q=>Ψ (-q))
    (fun q hq=>by simpa only [hWidthN q hq.1.le] using hChart (-q) (hSmallN q hq) (by linarith [hq.1]))
    hnC hnF hnM (by simpa using hRoot0)
    (by simpa using hRootAvoid) (by simpa using hRootStart)
    hEc0 (fun q hq=>(he q hq).1) (fun q hq=>⟨(he q hq).2.2.1,(he q hq).2.1.trans heSmall⟩)
    hnU hnR hRay hnCM hh (fun q hq=>hR (-q) (Ioo_subset_Icc_self (hSn _ hq)))
  have P':=actual_positive_physical_pre hd hcc Ac hμp
    (Φ:=Φ) (Ψ:=Ψ)
    (fun q hq=>by simpa only [hWidthP q hq.1.le] using hChart q (hSmallP q hq) hq.1.ne')
    hpC hpF hpM hRoot0 (by simpa only [Nat.mul_comm] using hRootAvoid)
    (by simpa only [Nat.mul_comm] using hRootStart) hpU hpR hRay hpCM hh (fun q hq=>hR q (Ioo_subset_Icc_self (hSp _ hq)))
  obtain ⟨F,G,hF,hG,hSame,hFN,hGP,hFE,hGE⟩:=actual_pre_pair_to_arms P P' (by simp) (by simp)
    (by simp [parentRootW]) (by simp) v₀ (by simpa only [neg_zero] using hTail)
  refine ⟨e,F,G,hF,hG,hSame,hFN,?_,P.exp_thq ⟨hQ,le_rfl⟩,P.thq_abs ⟨hQ,le_rfl⟩,
    P'.exp_thq ⟨by norm_num,le_rfl⟩,P'.thq_abs ⟨by norm_num,le_rfl⟩,hFE,hGE⟩
  simpa only [Nat.mul_comm] using hGP

end GeneralMultibrot.ActualMotionQuasisymmetry

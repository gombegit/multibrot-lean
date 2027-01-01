/- Both true closed disk side charts are constructed from the same
actual signed half-plane family, with the respective exact periods. -/
module
public import GeneralMultibrot.ActualRootPhysicalPair
public import GeneralMultibrot.SatelliteActualClosedSide
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped unitInterval
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.SatelliteTwoCoords
open GeneralMultibrot.SatelliteNormalizedHalfPlaneModel GeneralMultibrot.SatelliteNegativeMarkQuantitative
open GeneralMultibrot.SatelliteStageCMarkControls GeneralMultibrot.SatelliteMovingNormalizedReturn
open GeneralMultibrot.SatelliteActualPairPathModels GeneralMultibrot.SatellitePrescribedAttractingModel
open GeneralMultibrot.SatelliteActualSingleReturn GeneralMultibrot.SatelliteActualClosedSide
open GeneralMultibrot.SatelliteClosedBoundaryMarks GeneralMultibrot.SatelliteActualParentReturn
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 3200000

theorem actual_pair_closed_charts {d n k m:ℕ}(hd:2≤d)(hk:2≤k)
    {cp cc:ℂ}(hcp:cp∈attractingPeriodLocus d n)(hcc:cc∈attractingPeriodLocus d (n*k))
    (Ap:HyperbolicMultiplierChart d n cp)(Ac:HyperbolicMultiplierChart d (n*k) cc)
    {Fp Fc:ℂ→ℂ}(hEp:EqOn Fp Ap.ψ (ball 0 1))(hEc:EqOn Fc Ac.ψ (ball 0 1))
    {η ξ:ℂ}(hη:‖η‖=1)(hξη:η^(d-1)=ξ)(hξ:IsPrimitiveRoot ξ k)
    {Φ:ℝ→ℂ→ℂ}{x:ℝ→ℂ}
    (hΦC:ContinuousOn (fun p:ℝ × ℂ=>Φ p.1 p.2) (Ioo (-1:ℝ) 1×ˢHp))
    (hModel:∀ s∈Ioo (-1:ℝ) 1,Conf (Φ s) (fatouComponent d (pairPath d Fp Fc η s) 0)∧Φ s Complex.I=0∧
      ∀ z∈Hp,(criticalIter d (pairPath d Fp Fc η s))^[n*k] (Φ s z)=Φ s (moving d k ξ s z))
    (hxC:ContinuousOn x (Icc (-1:ℝ) 1))
    (hx:∀ s∈Icc (-1:ℝ) 1,x s∈frontier (fatouComponent d (pairPath d Fp Fc η s) 0)∧
      (criticalIter d (pairPath d Fp Fc η s))^[m] (x s)=x s ∧
      (criticalIter d (pairPath d Fp Fc η s))^[n*k] (x s)≠x s):
    let Q:=negativeWidth d k
    ∃ Ψ:ℝ→ℂ→ℂ,∃ u:ℝ→ℂ,
      ContinuousOn (fun p:ℝ × ℂ=>Ψ p.1 p.2) (Ico (-Q) 0×ˢclosedBall 0 1) ∧
      ContinuousOn (fun p:ℝ × ℂ=>Ψ p.1 p.2) (Ioc (0:ℝ) (1/3)×ˢclosedBall 0 1) ∧
      (∀ s∈Icc (-Q) (1/3),s≠0→JordanChart (Ψ s)∧EqOn (Ψ s) (Φ s∘toHalfPlane (widthParam s)) (ball 0 1)) ∧
      (∀ s∈Icc (-Q) (1/3),s≠0→‖u s‖=1∧x s=Ψ s (u s)) ∧
      (∀ s∈Ico (-Q) 0,(diskPhase d ξ (widthParam s))^[m] (u s)=u s ∧ (diskPhase d ξ (widthParam s))^[k] (u s)≠u s) ∧
      ∀ s∈Ioc (0:ℝ) (1/3),chi s (u s)≠1:=by
  intro Q
  let c:=pairPath d Fp Fc η
  obtain ⟨hQ,hQ3,hQs⟩:=negativeWidth_props hd hk
  have hQ1:Q<1:=by linarith
  have hSn(q:ℝ)(hq:q∈Ioc 0 Q):-q∈Ioo (-1:ℝ) 1:=⟨by linarith [hq.2],by linarith [hq.1]⟩
  have hSp(q:ℝ)(hq:q∈Ioc 0 (1/3)):q∈Ioo (-1:ℝ) 1:=⟨by linarith [hq.1],by linarith [hq.2]⟩
  have hμn(q:ℝ)(hq:q∈Ioc 0 Q):(η*(chartRadius d (-q):ℂ))∈ball (0:ℂ) 1∧c (-q)=Ap.ψ (η*(chartRadius d (-q):ℂ)):=by
    have hr:=chartRadius_nonzero hd (by rw [abs_neg,abs_of_pos hq.1];linarith [hq.2]) (by linarith [hq.1])
    have hμ:η*(chartRadius d (-q):ℂ)∈ball (0:ℂ) 1:=by rw [mem_ball_zero_iff,norm_mul,hη,one_mul,norm_real,Real.norm_of_nonneg hr.1.1.le];exact hr.1.2
    exact ⟨hμ,by rw [show c (-q)=Fp (η*(chartRadius d (-q):ℂ)) by simp [c,pairPath,show ¬0≤-q by linarith [hq.1]],hEp hμ]⟩
  have hμp(q:ℝ)(hq:q∈Ioc 0 (1/3)):(chartRadius d q:ℂ)∈ball (0:ℂ) 1∧c q=Ac.ψ (chartRadius d q:ℂ):=by
    have hr:=chartRadius_nonzero hd (by rw [abs_of_pos hq.1];linarith [hq.2]) hq.1.ne'
    have hμ:(chartRadius d q:ℂ)∈ball (0:ℂ) 1:=by rw [mem_ball_zero_iff,norm_real,Real.norm_of_nonneg hr.1.1.le];exact hr.1.2
    exact ⟨hμ,by rw [show c q=Fc (chartRadius d q:ℂ) by simp [c,pairPath,hq.1.le],hEc hμ]⟩
  have hμnC:ContinuousOn (fun q=>η*(chartRadius d (-q):ℂ)) (Ioc 0 Q):=
    continuousOn_const.mul (continuous_ofReal.comp_continuousOn ((chartRadius_continuousOn hd).comp continuous_neg.continuousOn fun q hq=>hSn q hq))
  have hμpC:ContinuousOn (fun q=>(chartRadius d q:ℂ)) (Ioc 0 (1/3)):=
    continuous_ofReal.comp_continuousOn ((chartRadius_continuousOn hd).mono hSp)
  have hnF:ContinuousOn (fun p:ℝ × ℂ=>Φ (-p.1) p.2) (Ioc 0 Q×ˢHp):=
    hΦC.comp (f:=fun p:ℝ × ℂ=>(-p.1,p.2)) (by fun_prop) fun p hp=>⟨hSn _ hp.1,hp.2⟩
  have hpF:ContinuousOn (fun p:ℝ × ℂ=>Φ p.1 p.2) (Ioc (0:ℝ) (1/3)×ˢHp):=
    hΦC.mono fun p hp=>⟨hSp _ hp.1,hp.2⟩
  have hnM(q:ℝ)(hq:q∈Ioc 0 Q):Conf (Φ (-q)) (fatouComponent d (c (-q)) 0)∧Φ (-q) Complex.I=0∧
      ∀ z∈Hp,(criticalIter d (c (-q)))^[n] (Φ (-q) z)=Φ (-q) (normalizedReturn d ξ (radius q) z):=by
    obtain ⟨hF,hI,hRet⟩:=hModel (-q) (hSn q hq)
    have hS:-q∈Ioo (-1:ℝ) 0:=⟨by linarith [hq.2],by linarith [hq.1]⟩
    have hR:=actual_pair_parent_single_return hd (by omega:k>0) hcp Ap hEp hη hξη hξ hS hF hI hRet
    have hW:widthParam (-q)=radius q:=by simp [widthParam,abs_of_pos hq.1]
    rw [hW] at hR
    exact ⟨hF,hI,hR⟩
  have hpM(q:ℝ)(hq:q∈Ioc 0 (1/3)):Conf (Φ q) (fatouComponent d (c q) 0)∧Φ q Complex.I=0∧
      ∀ z∈Hp,(criticalIter d (c q))^[n*k] (Φ q z)=Φ q (normalizedReturn d 1 (radius q) z):=by
    obtain ⟨hF,hI,hRet⟩:=hModel q (hSp q hq)
    refine ⟨hF,hI,?_⟩
    intro z hz
    have he:=moving_pos_actual (d:=d) (k:=k) (ξ:=ξ) (by omega) hq.1 (hSp q hq).2 hz
    have hW:widthParam q=radius q:=by simp [widthParam,abs_of_pos hq.1]
    rw [hW] at he
    exact (hRet z hz).trans (congrArg (Φ q) he)
  have hxN:ContinuousOn (fun q=>x (-q)) (Ioc 0 Q):=hxC.comp continuous_neg.continuousOn fun q hq=>Ioo_subset_Icc_self (hSn q hq)
  have hxP:ContinuousOn x (Ioc (0:ℝ) (1/3)):=hxC.mono fun q hq=>Ioo_subset_Icc_self (hSp q hq)
  obtain ⟨Ψn,un,hΨn,hunC,hΨnB,hunB⟩:=actual_closed_disk_side (m:=m) (k:=k) hd hcp Ap
    (hξ.norm'_eq_one (by omega)) hQ hQ1 hμnC hμn hnF hnM hxN (fun q hq=>hx (-q) (Ioo_subset_Icc_self (hSn q hq)))
  obtain ⟨Ψp,up,hΨp,hupC,hΨpB,hupB⟩:=actual_closed_disk_side (m:=m) (k:=1) hd hcc Ac
    norm_one (by norm_num:0<(1/3:ℝ)) (by norm_num) hμpC hμp hpF hpM hxP (fun q hq=>by simpa only [Nat.mul_one] using hx q (Ioo_subset_Icc_self (hSp _ hq)))
  let Ψ(s:ℝ):ℂ→ℂ:=if s<0 then Ψn (-s) else Ψp s
  let u(s:ℝ):ℂ:=if s<0 then un (-s) else up s
  have hNS(s:ℝ)(hs:s∈Ico (-Q) 0):-s∈Ioc 0 Q:=⟨by linarith [hs.2],by linarith [hs.1]⟩
  have hPS(s:ℝ)(hs:s∈Ioc (0:ℝ) (1/3)):0≤s:=hs.1.le
  refine ⟨Ψ,u,?_,?_,?_,?_,?_,?_⟩
  · refine (hΨn.comp (s:=Ico (-Q) 0×ˢclosedBall (0:ℂ) 1) (f:=fun p:ℝ × ℂ=>(-p.1,p.2)) (by fun_prop) (fun p hp=>⟨hNS _ hp.1,hp.2⟩)).congr ?_
    intro p hp
    simp [Ψ,hp.1.2]
  · exact hΨp.congr fun p hp=>by simp [Ψ,not_lt.2 (hPS _ hp.1)]
  · intro s hs hs0
    rcases lt_or_gt_of_ne hs0 with h|h
    · have hq:=hNS s ⟨hs.1,h⟩
      have hW:widthParam s=radius (-s):=by simp [widthParam,abs_of_neg h]
      rw [show Ψ s=Ψn (-s) by simp [Ψ,h],hW]
      have hr:=hΨnB (-s) hq
      exact ⟨hr.1,by simpa only [neg_neg] using hr.2.2.2.1⟩
    · have hW:widthParam s=radius s:=by simp [widthParam,abs_of_pos h]
      rw [show Ψ s=Ψp s by simp [Ψ,h.not_gt],hW]
      exact ⟨(hΨpB s ⟨h,hs.2⟩).1,(hΨpB s ⟨h,hs.2⟩).2.2.2.1⟩
  · intro s hs hs0
    rcases lt_or_gt_of_ne hs0 with h|h
    · have hr:=hunB (-s) (hNS s ⟨hs.1,h⟩)
      simpa [u,Ψ,h] using And.intro hr.1 hr.2.1
    · have hr:=hupB s ⟨h,hs.2⟩
      simpa [u,Ψ,h.not_gt] using And.intro hr.1 hr.2.1
  · intro s hs
    have hr:=hunB (-s) (hNS _ hs)
    have hW:widthParam s=radius (-s):=by simp [widthParam,abs_of_neg hs.2]
    simpa [u,hs.2,hW] using hr.2.2
  · intro s hs
    have hr:=hupB s hs
    have hSingle:diskPhase d 1 (radius s) (up s)≠up s:=by simpa using hr.2.2.2
    simpa [u,not_lt.2 hs.1.le] using (positive_cut_avoids (by omega:d>0) hs.1 (by linarith [hs.2]) hr.1 hSingle).2

end GeneralMultibrot.ActualMotionQuasisymmetry

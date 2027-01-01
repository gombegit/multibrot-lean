/-
Private general-degree Multibrot.
The global next-child characteristic pair transports through the
genuine noncritical parent tail to the actual local characteristic-
value gap containing the old return's critical value. Complete
phase period is retained by the same real angular shift.
-/
module
public import GeneralMultibrot.ActualRegularGapImage
public import GeneralMultibrot.ActualRawPhaseCapture

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualRegularGapImage
open GeneralMultibrot.ActualRawPhaseCapture GeneralMultibrot.ActualFixedPortraitTransitive
noncomputable section
namespace GeneralMultibrot.ActualParentCharacteristicGapTransfer
set_option maxHeartbeats 1600000

/-- Any finite shift shorter than a true period preserves that exact
period: apply the complementary power to move back around the
original finite phase cycle, not by assuming injectivity globally. -/
theorem actual_exact_shifted_phase_period {d N k:ℕ} (hk:k≤N)
    {u:ℂ} (hU:u^(d^N)=u)
    (hMin:∀j,0<j→u^(d^j)=u→N≤j) :
    (u^(d^k))^(d^N)=u^(d^k)∧
      ∀j,0<j→(u^(d^k))^(d^j)=u^(d^k)→N≤j := by
  constructor
  · rw [←pow_mul,mul_comm (d^k) (d^N),pow_mul,hU]
  · intro j hj he
    apply hMin j hj
    calc
      u^(d^j)=(u^(d^N))^(d^j):=by rw [hU]
      _=u^(d^(N+j)):=by rw [pow_add,pow_mul]
      _=u^(d^(k+j+(N-k))):=by congr 2;omega
      _=((u^(d^k))^(d^j))^(d^(N-k)):=by rw [pow_add,pow_mul,pow_add,pow_mul]
      _=(u^(d^k))^(d^(N-k)):=congrArg (fun z:ℂ=>z^(d^(N-k))) he
      _=u^(d^N):=by rw [←pow_mul,←pow_add,show k+(N-k)=N by omega]
      _=u:=hU

/-- Actual global characteristic pair at the critical-value phase,
transported by the p−1 noncritical parent tail. The resulting true
consecutive gap contains f^p(0), so it is the local critical-value
gap used by the normalized old return. -/
theorem actual_global_characteristic_maps_local_gap {d p q:ℕ} (hd:2≤d) (hp:0<p) (hq:2≤q)
    {c b:ℂ} (hc:c∈multibrotSet d)
    (hRep:1<‖cycleMultiplier d c b p‖) {A B:ℝ}
    (hG:NextGap (landingAngles d hd c b) A B) (hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀j,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j)
    {C:Set ℂ} (hC:IsPreconnected C) (hbC:b∈C) (hcC:c∈C)
    (hCne:(C\{b}).Nonempty) (hCG:C⊆filledJuliaSet d c)
    (hInside:C\{b}⊆inside hd c b A B)
    (hNext:IsPreconnected (((criticalIter d c)^[p-1] '' C)\{(criticalIter d c)^[p-1] b}))
    (hCVne:(criticalIter d c)^[p] (0:ℂ)≠(criticalIter d c)^[p-1] b) :
    ∃ R:ℝ,NextGap (landingAngles d hd c ((criticalIter d c)^[p-1] b)) ((d:ℝ)^(p-1)*A) R∧
      R<(d:ℝ)^(p-1)*A+1∧phaseAngle ((d:ℝ)^(p-1)*B)=phaseAngle R∧
      (criticalIter d c)^[p] (0:ℂ)∈inside hd c ((criticalIter d c)^[p-1] b) ((d:ℝ)^(p-1)*A) R∧
      (phaseAngle ((d:ℝ)^(p-1)*A))^(d^(p*q))=phaseAngle ((d:ℝ)^(p-1)*A)∧
      ∀j,0<j→(phaseAngle ((d:ℝ)^(p-1)*A))^(d^j)=phaseAngle ((d:ℝ)^(p-1)*A)→p*q≤j := by
  let f:=criticalIter d c
  let y:=f^[p-1] b
  let D:ℝ:=(d:ℝ)^(p-1)
  have hμ:cycleMultiplier d c b p≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hRep).ne')
  have hReg:deriv (f^[p-1]) b≠0:=by
    change deriv ((criticalIter d c)^[p-1]) b≠0
    rw [deriv_iterate_eq_cycleMultiplier]
    intro h
    obtain ⟨i,hi,he⟩:=(cycleMultiplier_eq_zero_iff hd c b (p-1)).1 h
    exact hμ ((cycleMultiplier_eq_zero_iff hd c b p).2 ⟨i,by omega,he⟩)
  obtain ⟨R,hGap,hR1,hPhase,r,hr,hMap⟩:=actual_regular_image_adjacent_gap hd hc hG hB1 (n:=p-1)
    (y:=y) rfl hReg
  have hC'In:=actual_regular_gap_carries_touching_child hd hc hG.1 hG.2.1 hGap.1 hGap.2.1
    (n:=p-1) (y:=y) rfl hReg hC hbC hCne hInside hCG hNext hr hMap
  have hcF:f^[p-1] c=f^[p] 0:=by
    calc
      f^[p-1] c=f^[p-1] (f 0):=congrArg (f^[p-1]) (criticalIter_zero (by omega:d>0) c).symm
      _=f^[p] 0:=by rw [←iterate_succ_apply,show (p-1).succ=p by omega]
  have hcNext:f^[p] 0∈(f^[p-1] '' C)\{y}:=⟨⟨c,hcC,hcF⟩,hCVne⟩
  have hShift:phaseAngle (D*A)=(phaseAngle A)^(d^(p-1)):=by
    rw [show D=((d^(p-1):ℕ):ℝ) by simp [D],phaseAngle_pow]
  have hKle:p-1≤p*q:=by
    have hpq:p≤p*q:=by simpa using Nat.mul_le_mul_left p (show 1≤q by omega)
    omega
  have hPer:=actual_exact_shifted_phase_period hKle hAP hAM
  rw [←hShift] at hPer
  exact ⟨R,hGap,hR1,hPhase,hC'In hcNext,hPer⟩

end GeneralMultibrot.ActualParentCharacteristicGapTransfer

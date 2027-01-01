/- Same physical digit system supplies the actual positive sibling ray pair.
The left digit is 0 and the neighbor digit 1, not the opposite right
characteristic endpoint in general degree. -/
module
public import GeneralMultibrot.UnboundedActualAllSiblingBins
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualPositiveSiblingDigits
open UnboundedActualAllSiblingBins UnboundedActualSiblingDigitSystem UnboundedSiblingAnglesGeneral
open ActualDynamicalRayOrder ActualParameterBoettcher ActualDynamicalBoettcher ParameterRaysCore
open ActualParameterSectorSeparation ActualParameterShiftedModel ActualRayStripPullback
open ActualDynamicalSectorSeparation ActualRepellingColandingLocus
open CenterPhaseDynamics CenterContactDynamics UnboundedActualCenterWind UnboundedCenterOmission
set_option maxHeartbeats 2500000

theorem actual_positive_sibling_from_digits {d p q n:ℕ}(hd:2≤d)(hp:2≤p)(hq:2≤q)
    (E:ExteriorData d)(hE:∀ c,E.chart c=parameterPhi d hd c)
    {c r₀:ℂ}(hc:IsCenter d c p)(A:HyperbolicMultiplierChart d p c)
    {F:ℂ→ℂ}(hF:ContinuousOn F (closedBall 0 1))(hEq:EqOn F A.ψ (ball 0 1))
    (hFInj:InjOn F (closedBall 0 1))
    (hImg:F '' closedBall 0 1=closure (connectedComponentIn (hyperbolicLocus d) c))
    (hRel:∀η∈closedBall (0:ℂ) 1,∃ z,PeriodicPointOfPeriod d (F η) z p∧cycleMultiplier d (F η) z p=η^(d-1))
    (hF1:F 1=r₀)(hr₀:r₀∈parabolicReturnParameters d n)
    (G:MarkedPhaseFamily d p c){α β:ℝ}(hAB:α<β)(hB1:β<α+1)(hHalf:β-α≤1/2)
    (hPA:Tendsto (ParameterRaysCore.rayPt E (phaseAngle α)) (𝓝[>]0) (𝓝 r₀))
    (hPB:Tendsto (ParameterRaysCore.rayPt E (phaseAngle β)) (𝓝[>]0) (𝓝 r₀))
    (hWake:c∈connectedComponentIn (actualClosedParameterRay E α r₀∪actualClosedParameterRay E β r₀)ᶜ (parameterStrip E (1,(α+β)/2)))
    (hDA:Tendsto (fun t=>physicalStrip hd c (t,α)) (𝓝[>]0) (𝓝 (G.H 1 1)))
    (hDB:Tendsto (fun t=>physicalStrip hd c (t,β)) (𝓝[>]0) (𝓝 (G.H 1 1)))
    (hAP:(phaseAngle α)^(d^p)=phaseAngle α)
    (hMark:G.H 1 1∈phaseContacts d c p 1)(hμ:cycleMultiplier d c (G.H 1 1) p≠0)
    (hOnly:∀z∈centerMarks d c,z∈connectedComponentIn
      (actualClosedRay hd c α (G.H 1 1)∪actualClosedRay hd c β (G.H 1 1))ᶜ
      (physicalStrip hd c (1,(α+β)/2))→z=c)
    (D:Digits d p hd c G α β)(hMono:StrictMono D.a):
    let r:=F (phaseAngle (1/((q:ℝ)*((d-1:ℕ):ℝ))))
    let a:=D.a ⟨0,by omega⟩
    let b:=D.a ⟨1,by omega⟩
    let u:=gam d p a b q q
    let v:=gam d p a b q (q-1)
    ∃ c':ℂ,IsCenter d c' (p*q)∧r∈closure (connectedComponentIn (hyperbolicLocus d) c')∧
      u∈Ioo α β∧v∈Ioo α β∧
      Tendsto (ParameterRaysCore.rayPt E (phaseAngle u)) (𝓝[>]0) (𝓝 r)∧
      Tendsto (ParameterRaysCore.rayPt E (phaseAngle v)) (𝓝[>]0) (𝓝 r)∧
      c'∈connectedComponentIn (actualClosedParameterRay E u r∪actualClosedParameterRay E v r)ᶜ
        (parameterStrip E (1,(u+v)/2)):=by
  obtain ⟨k,hdE⟩:∃ k:ℕ,d=k+1:=⟨d-1,by omega⟩
  subst d
  have hk:0<k:=by omega
  have hFull:=actual_all_positive_attachments hk hp hq E hE hc A hF hEq hFInj hImg
    (by simpa only [Nat.add_sub_cancel_right] using hRel) hF1 hr₀ G hAB hB1 hHalf hPA hPB hWake hDA hDB hAP hMark hμ hOnly D hMono ⟨0,hk⟩
  dsimp only [Fin.val_mk,Nat.cast_zero,zero_add,zero_add,Nat.add_sub_cancel_right] at hFull ⊢
  have he:(((⟨0,hk⟩:Fin k).val:ℝ)+1/(q:ℝ))/(k:ℝ)=1/((q:ℝ)*((k+1-1:ℕ):ℝ)):=by
    rw [show k+1-1=k by omega]
    rw [show ((⟨0,hk⟩:Fin k).val:ℝ)=0 by norm_num]
    ring
  exact he ▸ hFull
end GeneralMultibrot.UnboundedActualPositiveSiblingDigits

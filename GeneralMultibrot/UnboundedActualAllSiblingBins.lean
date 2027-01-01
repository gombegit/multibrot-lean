/- All true positive multiplier attachments, in their degree-d
conformal order, are exactly the corresponding literal bins. -/
module
public import GeneralMultibrot.UnboundedActualSiblingBinAtAttachment
public import GeneralMultibrot.UnboundedSiblingBinOrder
public import GeneralMultibrot.UnboundedActualParameterRayOrder
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualAllSiblingBins
open UnboundedActualSiblingBinAtAttachment UnboundedSiblingBinOrder UnboundedActualParameterRayOrder
open UnboundedActualSiblingDigitSystem UnboundedSiblingAnglesGeneral CenterPhaseDynamics CenterPhaseJordan CenterContactDynamics
open ActualDynamicalRayOrder ActualCoLandingPeriod ActualDynamicalBoettcher ActualParameterBoettcher
open ParameterRaysCore ExteriorCovering ActualParameterSectorSeparation ActualParameterShiftedModel
open ActualRayStripPullback ActualDynamicalSectorSeparation UnboundedActualCenterWind ActualRepellingColandingLocus
open ActualCharacteristicParameterWake
set_option maxHeartbeats 3500000

theorem actual_all_positive_attachments {k p q n:ℕ}(hk:0<k)(hp:2≤p)(hq:2≤q)
    (E:ExteriorData (k+1))(hE:∀c,E.chart c=parameterPhi (k+1) (by omega) c)
    {c₀ r₀:ℂ}(hc₀:IsCenter (k+1) c₀ p)(A:HyperbolicMultiplierChart (k+1) p c₀)
    {F:ℂ→ℂ}(hF:ContinuousOn F (closedBall 0 1))(hEq:EqOn F A.ψ (ball 0 1))
    (hFInj:InjOn F (closedBall 0 1))
    (hImg:F '' closedBall 0 1=closure (connectedComponentIn (hyperbolicLocus (k+1)) c₀))
    (hRel:∀η∈closedBall (0:ℂ) 1,∃ b,PeriodicPointOfPeriod (k+1) (F η) b p∧cycleMultiplier (k+1) (F η) b p=η^k)
    (hF1:F 1=r₀)(hr₀:r₀∈parabolicReturnParameters (k+1) n)
    (G:MarkedPhaseFamily (k+1) p c₀)
    {α β:ℝ}(hAB:α<β)(hB1:β<α+1)(hHalf:β-α≤1/2)
    (hPA:Tendsto (ParameterRaysCore.rayPt E (phaseAngle α)) (𝓝[>]0) (𝓝 r₀))
    (hPB:Tendsto (ParameterRaysCore.rayPt E (phaseAngle β)) (𝓝[>]0) (𝓝 r₀))
    (hWake:c₀∈connectedComponentIn (actualClosedParameterRay E α r₀∪actualClosedParameterRay E β r₀)ᶜ
      (parameterStrip E (1,(α+β)/2)))
    (hDA:Tendsto (fun t=>physicalStrip (by omega:2≤k+1) c₀ (t,α)) (𝓝[>]0) (𝓝 (G.H 1 1)))
    (hDB:Tendsto (fun t=>physicalStrip (by omega:2≤k+1) c₀ (t,β)) (𝓝[>]0) (𝓝 (G.H 1 1)))
    (hAP:(phaseAngle α)^( (k+1)^p)=phaseAngle α)
    (hMark:G.H 1 1∈phaseContacts (k+1) c₀ p 1)(hμ:cycleMultiplier (k+1) c₀ (G.H 1 1) p≠0)
    (hOnly:∀z∈centerMarks (k+1) c₀,z∈connectedComponentIn
      (actualClosedRay (by omega:2≤k+1) c₀ α (G.H 1 1)∪actualClosedRay (by omega:2≤k+1) c₀ β (G.H 1 1))ᶜ
      (physicalStrip (by omega:2≤k+1) c₀ (1,(α+β)/2))→z=c₀)
    (D:Digits (k+1) p (by omega) c₀ G α β)(hMono:StrictMono D.a):
    ∀ i:Fin k,let θ:=((i.val:ℝ)+1/(q:ℝ))/(k:ℝ)
      let r:=F (phaseAngle θ)
      ∃ c:ℂ,IsCenter (k+1) c (p*q)∧
      r∈closure (connectedComponentIn (hyperbolicLocus (k+1)) c)∧
      let a:=D.a ⟨i.val,by omega⟩
      let b:=D.a ⟨i.val+1,by omega⟩
      let u:=gam (k+1) p a b q q
      let v:=gam (k+1) p a b q (q-1)
      u∈Ioo α β∧v∈Ioo α β∧
      Tendsto (ParameterRaysCore.rayPt E (phaseAngle u)) (𝓝[>]0) (𝓝 r)∧
      Tendsto (ParameterRaysCore.rayPt E (phaseAngle v)) (𝓝[>]0) (𝓝 r)∧
      c∈connectedComponentIn (actualClosedParameterRay E u r∪actualClosedParameterRay E v r)ᶜ
        (parameterStrip E (1,(u+v)/2)):=by
  have hd:2≤k+1:=by omega
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  have hqR:1<(q:ℝ):=by exact_mod_cast (show 1<q by omega)
  have hqR0:0<(q:ℝ):=zero_lt_one.trans hqR
  have hqInv:0<1/(q:ℝ):=one_div_pos.2 hqR0
  have hqInv1:1/(q:ℝ)<1:=(div_lt_one hqR0).2 hqR
  let θ:Fin k→ℝ:=fun i=>((i.val:ℝ)+1/(q:ℝ))/(k:ℝ)
  have hθ(i:Fin k):0<θ i∧θ i<1:=by
    have hi:(i.val:ℝ)+1≤k:=by exact_mod_cast (show i.val+1≤k from i.isLt)
    exact ⟨div_pos (by positivity) hkR,(div_lt_one hkR).2 (by linarith)⟩
  have hθmono:StrictMono θ:=by
    intro i j hij
    have hR:(i.val:ℝ)<j.val:=by exact_mod_cast (show i.val<j.val from hij)
    exact (div_lt_div_iff_of_pos_right hkR).2 (by linarith)
  have hη(i:Fin k):(phaseAngle (θ i))^k=phaseAngle (1/(q:ℝ)):=by
    rw [←phaseAngle_pow]
    have he:(k:ℝ)*θ i=1/(q:ℝ)+(i.val:ℤ):=by dsimp [θ];push_cast;field_simp [hkR.ne'];ring
    rw [he,phaseAngle_add_int]
  have hBin(i:Fin k):=actual_bin_for_attachment hk hp hq E hE hc₀ A hF hEq hFInj hImg hRel hF1 hr₀ G hAB hB1 hHalf
    hPA hPB hWake hDA hDB hAP hMark hμ hOnly D hMono (norm_phaseAngle (θ i)) (hη i)
  choose j c hc hCl hU hV hUL hVL hCW using hBin
  let H:=connectedComponentIn (hyperbolicLocus (k+1)) c₀
  have hcH:c₀∈H:=mem_connectedComponentIn (hc₀.hasAttractingCycle hd)
  have hCenter:A.center=c₀:=(A.center_unique hd hcH (by
    rw [attractingMultiplier_eq_of_exact_attracting hd hc₀ (by rw [hc₀.multiplier_zero hd,norm_zero];norm_num),hc₀.multiplier_zero hd])).symm
  have hHolo:DifferentiableOn ℂ F (ball 0 1):=(A.ψ_analytic.differentiableOn).congr hEq
  have hBInner:BijOn F (ball 0 1) H:=by
    refine ⟨fun z hz=>by rw [hEq hz];exact A.ψ_maps hz,hFInj.mono ball_subset_closedBall,?_⟩
    intro z hz
    exact ⟨A.χ z,A.χ_maps hz,(hEq (A.χ_maps hz)).trans (A.right_inverse hz)⟩
  have hBClosed:BijOn F (closedBall 0 1) (closure H):=by
    refine ⟨?_,hFInj,?_⟩
    · intro w hw;rw [←hImg];exact ⟨w,hw,rfl⟩
    · intro w hw;rw [←hImg] at hw;exact hw
  let B:ClosedPhaseChart H c₀:=⟨F,hF,hHolo,hBInner,hBClosed,(hEq (by simp)).trans (A.ψ_zero.trans hCenter)⟩
  have hHK:closure H⊆multibrotSet (k+1):=hyperbolicComponent_closure_subset_multibrot hd c₀
  have hL0:α∈parameterLandingAngles E (B.H 1):=by
    change Tendsto (fun t=>parameterStrip E (t,α)) (𝓝[>]0) (𝓝 (F 1))
    rw [hF1]
    exact parameterStrip_lands hd E (by rw [strip_zero_phaseAngle];exact hPA)
  let L:Fin k→ℝ:=fun i=>gam (k+1) p (D.a ⟨i.val,by omega⟩) (D.a ⟨i.val+1,by omega⟩) q q
  have hLmono:StrictMono L:=ordered_literal_bins hk (by omega) hq D.a hMono
  have hLand(i:Fin k):L (j i)∈parameterLandingAngles E (B.H (phaseAngle (θ i))):=by
    change Tendsto (fun t=>parameterStrip E (t,L (j i))) (𝓝[>]0) (𝓝 (F (phaseAngle (θ i))))
    exact parameterStrip_lands hd E (by rw [strip_zero_phaseAngle];exact hUL i)
  have hjMono:StrictMono j:=by
    intro i l hil
    have hOrder:=actual_parameter_phase_ray_order hd E hE B hHK hAB hB1 hL0
      (hθ i).1 (hθmono hil) (hθ l).2 (hU i) (hU l) (hLand i) (hLand l)
    exact hLmono.lt_iff_lt.1 hOrder
  have hjEq:j=id:=strictMono_fin_self_eq j hjMono
  intro i
  have he:j i=i:=by rw [hjEq];rfl
  refine ⟨c i,hc i,hCl i,?_⟩
  have hAns:=And.intro (hU i) (And.intro (hV i) (And.intro (hUL i) (And.intro (hVL i) (hCW i))))
  simpa only [he] using hAns

end GeneralMultibrot.UnboundedActualAllSiblingBins

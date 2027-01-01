/- Actual hard record profile yields the WHOLE target closed limb
in the positive root-near case: true target characteristic pair,
physical opposite component sides, and actual derivative comparison. -/
module
public import GeneralMultibrot.ActualHardClosedLimb
public import GeneralMultibrot.UnboundedActualHardRecordFamily
public import GeneralMultibrot.UnboundedPhysicalWakeRecenter
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open UnboundedActualDelayChain
open ActualSatelliteClosedLimb ActualHardLimbSideTransfer
open ActualParameterSectorSeparation ActualParameterShiftedModel
open ActualDynamicalRayOrder ActualDynamicalBoettcher ParameterRaysCore UnramifiedRaySwitch
open UnboundedHardBarrierCore UnboundedHardCopyAssembly
open UnboundedParameterChart (T)
variable [Deg:CuspDegree]
set_option maxHeartbeats 2500000

theorem actual_closed_limb_of_hard_record (E:ExteriorData Deg.d)
    (hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)
    {Φ:ℂ→ℂ}
    {ε K C₂ B RTnamed ρ l M t RT Cg K₀:ℝ}
    {Q₀ Q p k q J₀:ℕ}{a c:ℂ}
    (S:HardRecordProfile E Φ ε K C₂ B RTnamed ρ l M t RT Cg K₀ Q₀ Q p k q J₀ a c)
    (hε:0<ε)(hC₂:1≤C₂)(hB:0≤B)(hRTnamed:0<RTnamed)(hRT:RTnamed<RT)
    (hCg:1≤Cg)(hSmall:2*Real.pi/RT≤min (ε/4) (1/2))(hk:2≤k)
    (ha:IsCenter Deg.d a p)
    (hr₀a:S.R.F 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) a))
    {r₁ b₁ c':ℂ}{m:ℕ}(hm:2≤m)
    (hc':IsCenter Deg.d c' (p*k*m))
    (hb₁:ExactPeriodicPoint Deg.d r₁ b₁ (p*k))
    (hPrim₁:IsPrimitiveRoot (cycleMultiplier Deg.d r₁ b₁ (p*k)) m)
    (hr₁c:r₁∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c))
    (hr₁c':r₁∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c'))
    (hr01:S.R.F 1≠r₁)
    (hSib:coord S.R.X.Y.ψ (q:ℂ)∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c))
    (hSibNe:coord S.R.X.Y.ψ (q:ℂ)≠r₁)
    {δ:ℝ}(hδ:0<δ)(hδε:δ<ε/2)(hδhalf:δ≤1/2)
    (hLog:∀ w∈closedBall (1:ℂ) δ,w≠1→RT≤‖T (Complex.log w)‖∧Complex.exp (T (T (Complex.log w)))=w)
    (hδq:12*Real.pi/(q:ℝ)<δ)(hπq:2*Real.pi≤(q:ℝ)/3)
    {ξ:ℂ}(hξ:ξ∈closedBall (1:ℂ) δ)(hAttach:S.R.X.Y.ψ ξ=r₁)
    (hRight:3*(q:ℝ)≤(T (Complex.log ξ)).re):
    ∃ α β:ℝ,α<β∧β<α+1∧PeriodicLanded E r₁ (phaseAngle α)∧PeriodicLanded E r₁ (phaseAngle β) ∧
      c'∈Wake E α β r₁ (parameterStrip E (1,(α+β)/2)) ∧
      let N:=Limb E α β r₁ (parameterStrip E (1,(α+β)/2))
      N⊆S.R.X.Y.ψ '' closedBall (1:ℂ) (12*Real.pi/(q:ℝ)) ∧
      ∀ x∈N,∀y∈N,‖x-y‖≤24*Real.pi*C₂*‖deriv S.R.A.ψ 0‖/(q:ℝ):=by
  have hc:=S.R.hc
  have hWa:=actual_wake_recenter S.hPar S.hWake (c:=c) ⟨0,mem_ball_self one_pos,S.R.hX0⟩
  obtain ⟨hland₀,hland₁,hStrip₀,hStrip₁,hInside₀⟩:=actual_par_wake_physical S.hPar hWa E hE
  have hland₀':PeriodicLanded E (S.R.F 1) (phaseAngle S.α):=S.R.hX1 ▸ hland₀
  have hland₁':PeriodicLanded E (S.R.F 1) (phaseAngle S.β):=S.R.hX1 ▸ hland₁
  have hInside₀':c∈Wake E S.α S.β (S.R.F 1) (parameterStrip E (1,(S.α+S.β)/2)):=S.R.hX1 ▸ hInside₀
  obtain ⟨α,β,hAB,hB1,hAP,hBP,hAL,hBL,hInside₁,_⟩:=
    UnboundedActualSatelliteMinWake.actual_satellite_center_characteristic_min_wake Deg.hd hm E hE hc' hr₁c' hb₁ hPrim₁
  have hn':0<p*k*m:=Nat.mul_pos hb₁.1 (by omega)
  have hAL':PeriodicLanded E r₁ (phaseAngle α):=⟨norm_phaseAngle α,⟨p*k*m,hn',hAP⟩,hAL⟩
  have hBL':PeriodicLanded E r₁ (phaseAngle β):=⟨norm_phaseAngle β,⟨p*k*m,hn',hBP⟩,hBL⟩
  have hPrim₀:IsPrimitiveRoot (cycleMultiplier Deg.d (S.R.F 1) S.R.b p) k:=S.R.hMultiplier.symm ▸ S.R.hPrim
  have hrt:0<RT:=hRTnamed.trans hRT
  have hPdiff:DifferentiableOn ℂ S.R.X.Y.ψ (ball (1:ℂ) ε):=by
    have h:=S.R.X.Y.ψ_diff;rw [Real.exp_log hε] at h;exact h
  have hPInj:InjOn S.R.X.Y.ψ (ball (1:ℂ) ε):=by
    have h:=S.hPar.inj;rw [Real.exp_log hε] at h;exact h
  let D:=C₂*‖deriv S.R.A.ψ 0‖
  have hD:0≤D:=mul_nonneg (by linarith) (norm_nonneg _)
  have hDer:∀ w∈closedBall (1:ℂ) δ,‖deriv S.R.X.Y.ψ w‖≤D:=by
    intro w hw
    exact S.R.hLem2.upper w (by rw [Real.exp_log hε];exact closedBall_subset_ball (hδε.trans (half_lt_self hε)) hw)
  have hLower:∀ z:ℂ,RT≤‖z‖→z.im<0→coord S.R.X.Y.ψ z∈connectedComponentIn (hyperbolicLocus Deg.d) c:=
    fun z hz hi=>S.R.hLower z (hRT.trans_le hz) hi
  have hUpper:∀ z:ℂ,RT≤‖z‖→B<z.im→coord S.R.X.Y.ψ z∈connectedComponentIn (hyperbolicLocus Deg.d) a:=
    fun z hz hi=>S.R.hUpper z (hRT.trans_le hz) hi
  have hProf:=S.profile
  rw [S.R.hXn] at hProf
  refine ⟨α,β,hAB,hB1,hAL',hBL',hInside₁,?_⟩
  obtain ⟨hSub,hDiam⟩:=actual_hard_closed_limb_shrink Deg.hd hk hm S.hq100 S.hJ E hE
    (actual_center_mem_locus Deg.hd ha) (actual_center_mem_locus Deg.hd hc) (actual_center_mem_locus Deg.hd hc')
    S.R.hPeriod hPrim₀ hb₁ hPrim₁ hr₀a S.R.hRoot hr₁c hr₁c' hr01
    S.hPar.lt S.hPar.width_lt hAB hB1 hland₀' hland₁' hAL' hBL' hInside₀' hInside₁
    S.R.hX1 hSib hSibNe S.hlandS hrt S.hRTq S.hU0 S.hUq hB hCg S.hCq S.hAngle
    hLower hUpper hProf hε hδ hδε hδhalf hD hSmall hLog hPdiff hPInj hDer hδq hπq hξ hAttach hRight
  exact ⟨hSub,fun x hx y hy=>(hDiam x hx y hy).trans_eq (by dsimp [D];ring)⟩

end GeneralMultibrot.ActualSibling21

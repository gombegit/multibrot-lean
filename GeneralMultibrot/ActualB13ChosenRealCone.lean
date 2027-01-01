/- A previously chosen actual real mark in the SAME global
hybrid logarithm retains its genuine conical approach. Reusing
the actual cone theorem cannot change the marked direction:
uniqueness of the complex limit fixes the literal real mark. -/
module
public import GeneralMultibrot.ActualB13HybridRealConeAccess
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1500000

theorem actual_chosen_real_cone {d n m q:ℕ}(hd:2≤d)(hn:0<n)(hq:0<q)
    {c a:ℂ}(hc:c∈multibrotSet d)(ha:a∈multibrotSet d)(K:LittleReturn d c n)
    (J:ℂ≃ₜℂ){V0:Set ℂ}(hVo:IsOpen V0)(hKV:littleFill K⊆V0)(hVU:V0⊆K.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J '' littleFill K=filledJuliaSet d a)
    {L:ℂ→ℂ}(hL:ContinuousOn L exteriorLogHalf)
    (hExp:∀z∈exteriorLogHalf,exp (L z)=globalPhi d hd a (J (globalChi d hd c (exp z))))
    {x:ℂ}(hx:x∈littleFill K){A B:ℝ}(hA:A∈landingAngles d hd c x)
    (hPer:(phaseAngle A)^(d^(n*(m+q)))=(phaseAngle A)^(d^(n*m)))
    (hLim:Tendsto (fun t:ℝ=>L ((t:ℂ)+(2*Real.pi*A:ℝ)*I)) (𝓝[>]0)
      (𝓝 ((2*Real.pi*B:ℝ)*I))):
    ∃r C:ℝ,0<r∧0≤C∧∀t∈Ioo 0 r,
      ‖L ((t:ℂ)+(2*Real.pi*A:ℝ)*I)-(2*Real.pi*B:ℝ)*I‖≤
        C*(L ((t:ℂ)+(2*Real.pi*A:ℝ)*I)).re:=by
  obtain ⟨B',r,C,hB',hr,hC,hL',hCone⟩:=
    actual_hybrid_real_cone_access hd hn hq hc ha K J hVo hKV hVU hConj hImg hL hExp hx hA hPer
  have he:((2*Real.pi*B':ℝ):ℂ)*I=((2*Real.pi*B:ℝ):ℂ)*I:=tendsto_nhds_unique hL' hLim
  exact ⟨r,C,hr,hC,fun t ht=>he ▸ (hCone t ht).2⟩

end GeneralMultibrot.ActualNormalizedFilledEnd

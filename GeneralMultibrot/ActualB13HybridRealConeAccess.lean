/- All physically marked periodic or preperiodic rays lift to
literal real labels in one and the same global hybrid exterior
logarithm. The actual lower cone is retained along the entire
low interval, and the phase really lands in the model. -/
module
public import GeneralMultibrot.ActualB13HybridPreperiodicLogCone
public import GeneralMultibrot.ActualB13HybridCommonExteriorLog
public import GeneralMultibrot.ActualB13SharedLogConeMark
public import GeneralMultibrot.ActualRayReturnOrder
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualCanonicalExteriorPair
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2000000

theorem actual_hybrid_real_cone_access {d n m q:ℕ}(hd:2≤d)(hn:0<n)(hq:0<q)
    {c a:ℂ}(hc:c∈multibrotSet d)(ha:a∈multibrotSet d)(K:LittleReturn d c n)
    (J:ℂ≃ₜℂ){V0:Set ℂ}(hVo:IsOpen V0)(hKV:littleFill K⊆V0)(hVU:V0⊆K.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J '' littleFill K=filledJuliaSet d a)
    {L:ℂ→ℂ}(hL:ContinuousOn L exteriorLogHalf)
    (hExp:∀z∈exteriorLogHalf,exp (L z)=globalPhi d hd a (J (globalChi d hd c (exp z))))
    {x:ℂ}(hx:x∈littleFill K){A:ℝ}(hA:A∈landingAngles d hd c x)
    (hPer:(phaseAngle A)^(d^(n*(m+q)))=(phaseAngle A)^(d^(n*m))):
    ∃B r C:ℝ,B∈landingAngles d hd a (J x)∧0<r∧0≤C∧
      Tendsto (fun t:ℝ=>L ((t:ℂ)+(2*Real.pi*A:ℝ)*I)) (𝓝[>]0) (𝓝 ((2*Real.pi*B:ℝ)*I))∧
      ∀t∈Ioo 0 r,0<(L ((t:ℂ)+(2*Real.pi*A:ℝ)*I)).re∧
        ‖L ((t:ℂ)+(2*Real.pi*A:ℝ)*I)-(2*Real.pi*B:ℝ)*I‖≤
          C*(L ((t:ℂ)+(2*Real.pi*A:ℝ)*I)).re:=by
  obtain ⟨p,W,s,C,hp,hs,hC,hW,hWL,hLand,hCone⟩:=
    actual_hybrid_preperiodic_log_cone hd hn hq hc ha K J hVo hKV hVU hConj hImg hx
      (norm_phaseAngle A) hPer hA
  let Ea:=actual_global_exterior_pair hd ha
  have hEq:∀t∈Ioo 0 s,exp (L ((t:ℂ)+(2*Real.pi*A:ℝ)*I))=exp (W t)*p:=by
    intro t ht
    let z:ℂ:=(t:ℂ)+(2*Real.pi*A:ℝ)*I
    have hz:z∈exteriorLogHalf:=by
      change 0<z.re
      simpa[z,add_re,mul_re] using ht.1
    have he:exp z=(Real.exp t:ℂ)*phaseAngle A:=by
      dsimp[z,phaseAngle]
      rw[exp_add,←ofReal_exp]
    have H:exp (W t)*p∈exterior:=by
      change 1<‖exp (W t)*p‖
      rw[norm_mul,hp,mul_one,norm_exp,Real.one_lt_exp_iff]
      exact (hCone t ht).2.1
    change exp (L z)=_
    rw[hExp _ hz,he]
    change globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle A) t))=_
    rw[(hCone t ht).1,Ea.left _ H]
  obtain ⟨B,hB,hBL,hBcone⟩:=actual_shared_log_cone_mark hL hs hC hp hW hWL hEq
    (fun t ht=>(hCone t ht).2)
  refine ⟨B,s,C,?_,hs,hC,hBL,fun t ht=>(hBcone t ht).2⟩
  change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle B)) (𝓝[>]0) (𝓝 (J x))
  change phaseAngle B=p at hB
  rwa[hB]

end GeneralMultibrot.ActualNormalizedFilledEnd

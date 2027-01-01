/- Source-only. The dedicated deepest ForwardRankSeed is chosen
with the already fixed normalized seed angle, not with an arbitrary
characteristic angle. All its model forward phases then occur in
literal right summand of the SAME calibrated original grid. -/
module
public import GeneralMultibrot.ActualB13ForwardRawModelOccurrence
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3200000

theorem actual_deepest_exact_seed_occurrences
    {d N M:ℕ}{hd:2≤d}{a b a₀ b₀:ℂ}
    (hN:0<N)(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    (ha₀:a₀∈multibrotSet d)(hb₀:b₀∈multibrotSet d)
    {Ka:LittleReturn d a N}(Kb:LittleReturn d b N)
    {ι:Type}(R:ι→OriginalRawRankBand hd a Ka)(S:OriginalForwardRankSeed hd a Ka)
    (G:OriginalGridRegistry R S M)
    (Ja Jb Q:ℂ≃ₜℂ){Va Vb:Set ℂ}
    (hVA:IsOpen Va)(hVB:IsOpen Vb)
    (hKA:littleFill Ka⊆Va)(hKB:littleFill Kb⊆Vb)
    (hConjA:∀z∈Va,Ja ((criticalIter d a)^[N] z)=criticalIter d a₀ (Ja z))
    (hConjB:∀z∈Vb,Jb ((criticalIter d b)^[N] z)=criticalIter d b₀ (Jb z))
    (hImgA:Ja '' littleFill Ka=filledJuliaSet d a₀)
    (hImgB:Jb '' littleFill Kb=filledJuliaSet d b₀)
    {x y z:ℂ}{A:ℝ}
    (hz:z∈littleFill Kb)(hLandOriginal:S.A∈landingAngles d hd b z)
    (hX:Ja S.x=x)(hY:Jb z=y)
    (hLandA:A∈landingAngles d hd a₀ x)
    (hLandB:A∈landingAngles d hd b₀ y)
    (hLimA:Tendsto (fun t:ℝ=>globalPhi d hd a₀
      (Ja (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle S.A) t))) (𝓝[>]0) (𝓝 (phaseAngle A)))
    (hLimB:Tendsto (fun t:ℝ=>globalPhi d hd b₀
      (Jb (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle S.A) t))) (𝓝[>]0) (𝓝 (phaseAngle A)))
    (hQ:∀i:Fin M,Q (G.x (Sum.inr i))=(criticalIter d b)^[N*i.val] z)
    (Ba:OriginalGridIndex R M→ℝ)
    (hLim:∀k,Tendsto (fun t:ℝ=>globalPhi d hd a₀
      (Ja (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (G.A k)) t)))
      (𝓝[>]0) (𝓝 (phaseAngle (Ba k)))):
    ∀i:Fin M,Ja (G.x (Sum.inr i))=(criticalIter d a₀)^[i.val] x∧
      Jb (Q (G.x (Sum.inr i)))=(criticalIter d b₀)^[i.val] y∧
      phaseAngle ((d:ℝ)^i.val*A)=phaseAngle (Ba (Sum.inr i)):=by
  intro i
  have hAL:=actual_hybrid_forward_ray_dictionary hd hN ha ha₀ Ka Ja hVA hKA hConjA hImgA S.hx
    (norm_phaseAngle S.A) (norm_phaseAngle A) S.hA (by rw[hX];exact hLandA) hLimA i.val
  have hBL:=actual_hybrid_forward_ray_dictionary hd hN hb hb₀ Kb Jb hVB hKB hConjB hImgB hz
    (norm_phaseAngle S.A) (norm_phaseAngle A) hLandOriginal (by rw[hY];exact hLandB) hLimB i.val
  refine ⟨?_,?_,?_⟩
  · rw[G.forwardVertex,Function.iterate_mul]
    simpa only[hX] using hAL.2.1
  · rw[hQ,Function.iterate_mul]
    simpa only[hY] using hBL.2.1
  · have hP:phaseAngle (G.A (Sum.inr i))=(phaseAngle S.A)^(d^(N*i.val)):=by
      rw[G.forwardAngle,
        show (d:ℝ)^(N*i.val)*S.A=(d^(N*i.val):ℕ)*S.A by norm_cast,phaseAngle_pow]
    have H:=hLim (Sum.inr i)
    rw[hP] at H
    rw[show (d:ℝ)^i.val*A=(d^i.val:ℕ)*A by norm_cast,phaseAngle_pow]
    exact tendsto_nhds_unique hAL.2.2.2.2 H

end GeneralMultibrot.ActualNormalizedFilledEnd

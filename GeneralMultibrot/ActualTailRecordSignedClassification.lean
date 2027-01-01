/- Exact hard/ordinary record classification for any genuine next
satellite link. The normalized target phase is taken in the actual
designated-root component chart; hard cases already have the whole
physical closed-wake diameter bound. Ordinary cases remain explicit
and are NOT silently claimed. -/
module
public import GeneralMultibrot.ActualRecordSignedClassification
public import GeneralMultibrot.ActualUniformSignedHardTailLimb
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open UnboundedActualDelayChain UnboundedActualTailDelay ActualNormalizedAttachmentMark
open ActualSatelliteClosedLimb ActualDynamicalRayOrder ActualDynamicalBoettcher
open ParameterRaysCore UnramifiedRaySwitch ActualParameterShiftedModel ActualParamRayExterior
variable [Deg:CuspDegree]
set_option maxHeartbeats 3000000

theorem actual_tail_record_hard_or_ordinary {pBase:ℕ}{cBase:ℂ}(hcBase:IsCenter Deg.d cBase pBase) (E:ExteriorData Deg.d)
    (hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)
    {Φ:ℂ→ℂ}(hΦ:ExtMap Deg.hd Φ)
    {b θ:ℝ}(hθ:0<θ)(hθ1:θ<1)(hb:θ<b):
    ∃ C:ℝ,0<C∧∃ Qmin:ℕ,∀ Q p k:ℕ,Qmin≤Q→k≤Q→
      let q:=⌊(Q:ℝ)^(θ/2)⌋₊
      ∀ a c c':ℂ,Tail Deg.d Q pBase cBase p a→Link Deg.d p k a c→Link Deg.d (p*k) Q c c'→
      ∃ (A:HyperbolicMultiplierChart Deg.d (p*k) c) (F:ℂ→ℂ) (ζ r z:ℂ),
      A.ψ 0=c∧ContinuousOn F (closedBall (0:ℂ) 1)∧EqOn F A.ψ (ball 0 1)∧
      InjOn F (closedBall (0:ℂ) 1)∧F '' closedBall 0 1=closure (connectedComponentIn (hyperbolicLocus Deg.d) c)∧
      F 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) a)∧
      (∃ z₀:ℂ,ExactPeriodicPoint Deg.d (F 1) z₀ p∧IsPrimitiveRoot (cycleMultiplier Deg.d (F 1) z₀ p) k)∧
      ‖ζ‖=1∧F ζ=r∧ExactPeriodicPoint Deg.d r z (p*k)∧
      ζ^(Deg.d-1)=cycleMultiplier Deg.d r z (p*k)∧
      IsPrimitiveRoot (cycleMultiplier Deg.d r z (p*k)) Q∧r∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c')∧
      ((Q:ℝ)^(-b)≤‖ζ-1‖ ∨ (k:ℝ)≤(Q:ℝ)^θ ∨
        ∃ α β:ℝ,α<β∧β<α+1∧PeriodicLanded E r (phaseAngle α)∧PeriodicLanded E r (phaseAngle β)∧
          c'∈Wake E α β r (parameterStrip E (1,(α+β)/2))∧
          let N:=Limb E α β r (parameterStrip E (1,(α+β)/2))
          ∀ x∈N,∀ y∈N,‖x-y‖≤C*‖deriv A.ψ 0‖/(q:ℝ)) := by
  obtain ⟨C,hC,QH,hHard⟩:=actual_uniform_signed_hard_tail_limbs hcBase E hE hΦ hθ hθ1
  obtain ⟨QS,hSplit⟩:=actual_normalized_record_split Deg.hd hθ hb
  let Qmin:=max 2 (max QH QS)
  refine ⟨C,hC,Qmin,?_⟩
  intro Q p k hQ hkQ q a c c' hChain hLink hNext
  have hQ2:2≤Q:=(le_max_left _ _).trans hQ
  have hQH:QH≤Q:=(le_max_left _ _).trans ((le_max_right _ _).trans hQ)
  have hQS:QS≤Q:=(le_max_right _ _).trans ((le_max_right _ _).trans hQ)
  obtain ⟨A,F,hA0,hF,hFE,hFI,hFImg,hAnc,hFM⟩:=actual_link_normalized_child_chart Deg.hd hLink
  obtain ⟨r,z,hrC,hrC',hz,hPrim⟩:=actual_link_root_data hNext
  obtain ⟨ζ,hζ,hFζ,hPow⟩:=actual_normalized_satellite_attachment Deg.hd hQ2 (actual_center_mem_locus Deg.hd hLink.hb)
    A hF hFE hFImg hrC hz hPrim
  refine ⟨A,F,ζ,r,z,hA0,hF,hFE,hFI,hFImg,hAnc,hFM,hζ,hFζ,hz,hPow,hPrim,hrC',?_⟩
  have hPrimζ:IsPrimitiveRoot (ζ^(Deg.d-1)) Q:=hPow.symm ▸ hPrim
  rcases hSplit Q k hQS hQ2 ζ hζ hPrimζ with hFar|hSmall|hNear
  · exact Or.inl hFar
  · exact Or.inr (Or.inl hSmall.2)
  · obtain ⟨_,_,hq2,hqk,τ,hτ0,hτB,hτphase,hτpow,_⟩:=hNear
    obtain ⟨A',F',hA'0,hF',hF'E,hF'I,hF'Img,hAnc',hF'M,hH⟩:=hHard Q p k hQH hkQ hqk a c hChain hLink
    obtain ⟨hEq,hDer⟩:=actual_marked_closed_multiplier_chart_unique Deg.hd hLink.hk E hE hLink.hb A A' rfl F F'
      hA0 hA'0 hF hF' hFE hF'E hFI hF'I hFImg hF'Img hFM hF'M
    have hτne:τ≠0:=abs_pos.1 hτ0
    have hFτ:F' (phaseAngle (τ/((Deg.d-1:ℕ):ℝ)))=r:=by
      rw [←hτphase,←hEq (mem_closedBall_zero_iff.2 hζ.le)]
      exact hFζ
    have hz':ExactPeriodicPoint Deg.d (F' (phaseAngle (τ/((Deg.d-1:ℕ):ℝ)))) z (p*k):=hFτ.symm ▸ hz
    have hPrim':IsPrimitiveRoot (cycleMultiplier Deg.d (F' (phaseAngle (τ/((Deg.d-1:ℕ):ℝ)))) z (p*k)) Q:=hFτ.symm ▸ hPrim
    have hr':F' (phaseAngle (τ/((Deg.d-1:ℕ):ℝ)))∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c'):=hFτ.symm ▸ hrC'
    have hh:=hH τ hτne hτB Q hQ2 c' hNext.hb z hz' hPrim' hr'
    rw [hFτ,←hDer] at hh
    exact Or.inr (Or.inr hh)

end GeneralMultibrot.ActualSibling21

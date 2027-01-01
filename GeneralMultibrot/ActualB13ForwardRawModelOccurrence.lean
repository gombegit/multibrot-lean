/- Source-only. One existing original registry occurrence supplies
the two EXACT normalized forward-rank endpoints and powered model
phase. There is no global invariance of Q under return iteration:
its equality at these endpoints is forced by the transported ray
in the SAME finite registry and landing uniqueness. -/
module
public import GeneralMultibrot.ActualB13ForwardRawOccurrence
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5000000

theorem actual_forward_raw_model_occurrence
    {d N n i M:ℕ}{hd:2≤d}{a b a₀ b₀:ℂ}
    (hN:0<N)(hi:i<n)
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    (ha₀:a₀∈multibrotSet d)(hb₀:b₀∈multibrotSet d)
    {Ka:LittleReturn d a N}(Kb:LittleReturn d b N)
    {ι:Type}(R:ι→OriginalRawRankBand hd a Ka)(S:OriginalForwardRankSeed hd a Ka)
    (G:OriginalGridRegistry R S M)(j₀ jᵢ:ι)
    (hM₀:(R j₀).m=N*n-(N-1))
    (hMᵢ:(R jᵢ).m=N*n-(N*(i+1)-1))
    (hY:(R jᵢ).y=(R j₀).y)
    {L:Set ℂ}(hF₀:(R j₀).F=(criticalIter d a)^[N] '' L)
    (hFᵢ:(R jᵢ).F=(criticalIter d a)^[N*(i+1)] '' L)
    (Ja Jb Q:ℂ≃ₜℂ){Va Vb:Set ℂ}
    (hVA:IsOpen Va)(hVB:IsOpen Vb)
    (hKA:littleFill Ka⊆Va)(hKB:littleFill Kb⊆Vb)
    (hConjA:∀z∈Va,Ja ((criticalIter d a)^[N] z)=criticalIter d a₀ (Ja z))
    (hConjB:∀z∈Vb,Jb ((criticalIter d b)^[N] z)=criticalIter d b₀ (Jb z))
    (hImgA:Ja '' littleFill Ka=filledJuliaSet d a₀)
    (hImgB:Jb '' littleFill Kb=filledJuliaSet d b₀)
    (Ba:OriginalGridIndex R M→ℝ)
    (hLim:∀k,Tendsto (fun t:ℝ=>globalPhi d hd a₀
      (Ja (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (G.A k)) t)))
      (𝓝[>]0) (𝓝 (phaseAngle (Ba k))))
    (hRay:∀k:OriginalGridIndex R M,∀t:ℝ,0<t→
      Q (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (G.A k)) t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (G.A k)) t)
    {u z x y:ℂ}{A:ℝ}
    (hPair:(u,z)∈(R j₀).pairs)(hz':Q z∈littleFill Kb)
    (hX:Ja z=x)(hY':Jb (Q z)=y)
    (hRight:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b u) (𝓝[>]0) (𝓝 (Q z)))
    (hLandA:A∈landingAngles d hd a₀ x)
    (hLandB:A∈landingAngles d hd b₀ y)
    (hLimA:Tendsto (fun t:ℝ=>globalPhi d hd a₀
      (Ja (rayPt (fun p=>globalChi d hd p.1 p.2) a u t))) (𝓝[>]0) (𝓝 (phaseAngle A)))
    (hLimB:Tendsto (fun t:ℝ=>globalPhi d hd b₀
      (Jb (rayPt (fun p=>globalChi d hd p.1 p.2) b u t))) (𝓝[>]0) (𝓝 (phaseAngle A))):
    ∃k:OriginalGridIndex R M,
      Ja (G.x k)=(criticalIter d a₀)^[i] x∧
      Jb (Q (G.x k))=(criticalIter d b₀)^[i] y∧
      phaseAngle ((d:ℝ)^i*A)=phaseAngle (Ba k):=by
  let u':ℂ:=u^(d^(N*i))
  let z':ℂ:=(criticalIter d a)^[N*i] z
  let w':ℂ:=(criticalIter d b)^[N*i] (Q z)
  have hP':(u',z')∈(R jᵢ).pairs:=
    actual_every_raw_pair_forward_occurs hN hi ha (R j₀) (R jᵢ) hM₀ hMᵢ hY hF₀ hFᵢ hPair
  have hz:z∈littleFill Ka:=(R j₀).hSub hPair.2.1
  have hA:=actual_hybrid_forward_ray_dictionary hd hN ha ha₀ Ka Ja hVA hKA hConjA hImgA hz
    hPair.1 (norm_phaseAngle A) hPair.2.2 (by rw[hX];exact hLandA) hLimA i
  have hB:=actual_hybrid_forward_ray_dictionary hd hN hb hb₀ Kb Jb hVB hKB hConjB hImgB hz'
    hPair.1 (norm_phaseAngle A) hRight (by rw[hY'];exact hLandB) hLimB i
  have hAeq:Ja z'=(criticalIter d a₀)^[i] x:=by
    simpa only[z',Function.iterate_mul,hX] using hA.2.1
  have hBeq:Jb w'=(criticalIter d b₀)^[i] y:=by
    simpa only[w',Function.iterate_mul,hY'] using hB.2.1
  let k:OriginalGridIndex R M:=Sum.inl ⟨jᵢ,⟨(u',z'),hP'⟩⟩
  have hkX:G.x k=z':=G.rawVertex jᵢ ⟨_,hP'⟩
  have hkA:phaseAngle (G.A k)=u':=G.rawPhase jᵢ ⟨_,hP'⟩
  have hQR:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b u') (𝓝[>]0) (𝓝 (Q z')):=by
    have hT:=(Q.continuous.continuousAt.tendsto.comp (G.hLand k))
    rw[hkX] at hT
    refine hT.congr' ?_
    filter_upwards[self_mem_nhdsWithin] with t ht
    rw[←hkA]
    exact hRay k t ht
  have hW:Q z'=w':=tendsto_nhds_unique hQR (by
    simpa only[u',w',Function.iterate_mul] using hB.2.2.1)
  have hPhase:phaseAngle ((d:ℝ)^i*A)=(phaseAngle A)^(d^i):=by
    rw[show (d:ℝ)^i*A=(d^i:ℕ)*A by norm_cast,phaseAngle_pow]
  have hT:=hLim k
  rw[hkA] at hT
  have hPh:phaseAngle ((d:ℝ)^i*A)=phaseAngle (Ba k):=by
    rw[hPhase]
    exact tendsto_nhds_unique hA.2.2.2.2 hT
  exact ⟨k,by rw[hkX];exact hAeq,by rw[hkX,hW,hBeq],hPh⟩

end GeneralMultibrot.ActualNormalizedFilledEnd

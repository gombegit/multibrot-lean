/- On the literal same two global hybrid charts and their
same genuine exterior logarithms, choose a finite common
one-turn representative family for the whole raw occurrence
list. Real order is proved in the actual physical model
exterior, not silently inherited from circular phases. -/
module
public import GeneralMultibrot.ActualB13SingleTurnRankRepresentatives
public import GeneralMultibrot.ActualB13HybridRealAccessOrder
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2300000

theorem actual_choose_actual_one_turn_pair {d:ℕ}(hd:2≤d)
    {a b a₀ b₀:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    (ha₀:a₀∈multibrotSet d)(hb₀:b₀∈multibrotSet d)
    {K K':Set ℂ}(hK:K⊆filledJuliaSet d a)(hK':K'⊆filledJuliaSet d b)
    (Ja Jb:ℂ≃ₜℂ)(hIa:Ja '' K=filledJuliaSet d a₀)(hIb:Jb '' K'=filledJuliaSet d b₀)
    {La Lb:ℂ→ℂ}(hLa:ContinuousOn La exteriorLogHalf)(hLb:ContinuousOn Lb exteriorLogHalf)
    (hEa:∀z∈exteriorLogHalf,exp (La z)=globalPhi d hd a₀ (Ja (globalChi d hd a (exp z))))
    (hEb:∀z∈exteriorLogHalf,exp (Lb z)=globalPhi d hd b₀ (Jb (globalChi d hd b (exp z))))
    (hDa:∀z∈exteriorLogHalf,La (z+2*(Real.pi:ℂ)*I)=La z+2*(Real.pi:ℂ)*I)
    (hDb:∀z∈exteriorLogHalf,Lb (z+2*(Real.pi:ℂ)*I)=Lb z+2*(Real.pi:ℂ)*I)
    (hPa:∀z∈exteriorLogHalf,0<(La z).re)(hPb:∀z∈exteriorLogHalf,0<(Lb z).re)
    {ba bb:ℂ}(hFarA:Tendsto (fun z=>La z-z) (comap re atTop) (𝓝 ba))
    (hFarB:Tendsto (fun z=>Lb z-z) (comap re atTop) (𝓝 bb))
    {ι:Type*}(i₀:ι)(A Ba Bb:ι→ℝ)
    (hPhase:∀i,phaseAngle (Ba i)=phaseAngle (Bb i))
    (hLima:∀i,Tendsto (fun t:ℝ=>La ((t:ℂ)+(2*Real.pi*A i:ℝ)*I))
      (𝓝[>]0) (𝓝 ((2*Real.pi*Ba i:ℝ)*I)))
    (hLimb:∀i,Tendsto (fun t:ℝ=>Lb ((t:ℂ)+(2*Real.pi*A i:ℝ)*I))
      (𝓝[>]0) (𝓝 ((2*Real.pi*Bb i:ℝ)*I))):
    let X:=range (phaseAngle∘Ba)
    let u₀:X:=⟨phaseAngle (Ba i₀),⟨i₀,rfl⟩⟩
    ∃rep:X→ι,∃k:X→ℤ,
      (∀u:X,phaseAngle (Ba (rep u))=u.val)∧
      (∀u:X,Ba (rep u)+k u∈Ico (Ba (rep u₀)+k u₀) (Ba (rep u₀)+k u₀+1))∧
      (∀u:X,Bb (rep u)+k u∈Ico (Bb (rep u₀)+k u₀) (Bb (rep u₀)+k u₀+1))∧
      ∀i:ι,∃u:X,phaseAngle (Ba (rep u))=phaseAngle (Ba i):=by
  intro X u₀
  obtain ⟨rep,k,Ar,Bra,Brb,hRep,hShift,hA,hAi,hBi,hCi,hPh,hLimA,hLimB⟩:=
    actual_single_turn_rank_representatives i₀ A Ba Bb hPhase hDa hDb hLima hLimb
  have hOneA:=actual_hybrid_real_access_one_turn hd ha ha₀ hK Ja hIa hLa hEa hDa hPa hFarA
    u₀ Ar Bra hA hAi hBi hLimA
  have hOneB:=actual_hybrid_real_access_one_turn hd hb hb₀ hK' Jb hIb hLb hEb hDb hPb hFarB
    u₀ Ar Brb hA hAi hCi hLimB
  have hBra:Bra=(fun u:X=>Ba (rep u)+k u):=funext fun u=>(hShift u).2.1
  have hBrb:Brb=(fun u:X=>Bb (rep u)+k u):=funext fun u=>(hShift u).2.2
  refine ⟨rep,k,hRep,?_,?_,?_⟩
  · simpa only[hBra] using hOneA
  · simpa only[hBrb] using hOneB
  · intro i
    exact ⟨⟨phaseAngle (Ba i),⟨i,rfl⟩⟩,hRep _⟩

end GeneralMultibrot.ActualNormalizedFilledEnd

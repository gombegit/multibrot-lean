/- Exact normalized rank comparison from the SAME true original
finite QC map and original fixed charts, after the genuine
common circular phase dictionary has been aligned. One actual
high exterior patch, then one genuine physical QC twist, fix
all chosen finite data in Extra and recover EVERY raw rank
occurrence with arbitrary unwrapped numerical labels. -/
module
public import GeneralMultibrot.ActualB13FixedNormalizedExteriorRankPatch
public import GeneralMultibrot.ActualB13AllRawOccurrencesAtFixedDeck
public import GeneralMultibrot.ActualB13ChooseActualOneTurnPair
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4000000

theorem actual_fixed_normalized_calibrated_rank_patch {d n M:ℕ}(hd:2≤d)(hn:0<n)
    {a b a₀ b₀:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    (ha₀:a₀∈multibrotSet d)(hb₀:b₀∈multibrotSet d)
    {K K':Set ℂ}(hK:K⊆filledJuliaSet d a)(hK':K'⊆filledJuliaSet d b)
    (Ja Jb Q:ℂ≃ₜℂ)(hIa:Ja '' K=filledJuliaSet d a₀)(hIb:Jb '' K'=filledJuliaSet d b₀)
    {βa βb βQ:NoWanderingDomains.BeltramiCoeff}
    (hJa:NoWanderingDomains.IsQCAnalytic Ja βa)(hJb:NoWanderingDomains.IsQCAnalytic Jb βb)
    (hQqc:NoWanderingDomains.IsQCAnalytic Q βQ)
    {Ccap:ℝ}(hCcap:1≤Ccap)(D:FixedRankPatchControl hd a b a₀ b₀ Ja Jb Ccap)
    (hMa:∀k:ℕ,Ja (criticalOrbit d a (n*k))=criticalOrbit d a₀ k)
    (hMb:∀k:ℕ,Jb (criticalOrbit d b (n*k))=criticalOrbit d b₀ k)
    (hQ:∀k∈Icc (1:ℕ) M,Q (criticalOrbit d a (n*k))=criticalOrbit d b (n*k))
    {R₀:ℝ}(hR₀:0<R₀)(hR₀1:R₀≤1)
    (hOuter:∀t≥R₀,∀θ:ℝ,Q (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))
    {La Lb:ℂ→ℂ}(hLa:ContinuousOn La exteriorLogHalf)(hLb:ContinuousOn Lb exteriorLogHalf)
    (hEa:∀z∈exteriorLogHalf,exp (La z)=globalPhi d hd a₀ (Ja (globalChi d hd a (exp z))))
    (hEb:∀z∈exteriorLogHalf,exp (Lb z)=globalPhi d hd b₀ (Jb (globalChi d hd b (exp z))))
    (hPa:∀z∈exteriorLogHalf,0<(La z).re)(hPb:∀z∈exteriorLogHalf,0<(Lb z).re)
    {ι:Type*}[Finite ι](x y:ι→ℂ)(A Ba Bb:ι→ℝ)
    (hA:∀i,A i∈landingAngles d hd a (x i))(hA':∀i,A i∈landingAngles d hd b (y i))
    (hSafe:∀i,x i∉positivePostcritical d a)(hSafe':∀i,y i∉positivePostcritical d b)
    (hRays:∀i,∀t:ℝ,0<t→Q (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (A i)) t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (A i)) t)
    (hBa:∀i,Ba i∈landingAngles d hd a₀ (Ja (x i)))
    (hBb:∀i,Bb i∈landingAngles d hd b₀ (Jb (y i)))
    (hLima:∀i,Tendsto (fun t:ℝ=>La ((t:ℂ)+(2*Real.pi*A i:ℝ)*I)) (𝓝[>]0)
      (𝓝 ((2*Real.pi*Ba i:ℝ)*I)))
    (hLimb:∀i,Tendsto (fun t:ℝ=>Lb ((t:ℂ)+(2*Real.pi*A i:ℝ)*I)) (𝓝[>]0)
      (𝓝 ((2*Real.pi*Bb i:ℝ)*I)))
    (ra rb Ca Cb:ι→ℝ)(hra:∀i,0<ra i)(hrb:∀i,0<rb i)(hCa:∀i,0≤Ca i)(hCb:∀i,0≤Cb i)
    (haCone:∀i,∀t∈Ioo 0 (ra i),‖La ((t:ℂ)+(2*Real.pi*A i:ℝ)*I)-(2*Real.pi*Ba i:ℝ)*I‖≤
      Ca i*(La ((t:ℂ)+(2*Real.pi*A i:ℝ)*I)).re)
    (hbCone:∀i,∀t∈Ioo 0 (rb i),‖Lb ((t:ℂ)+(2*Real.pi*A i:ℝ)*I)-(2*Real.pi*Bb i:ℝ)*I‖≤
      Cb i*(Lb ((t:ℂ)+(2*Real.pi*A i:ℝ)*I)).re)
    (hCaps:∀i j,Lnd (finitePostcritical d b₀ M)ᶜ
      ((Jb∘Q∘Ja.symm)∘directPhysicalRankCap hd a₀ (Ja (x i)) (Ja (x j)) (Ba i) (Ba j) 1)
      (directPhysicalRankCap hd b₀ (Jb (y i)) (Jb (y j)) (Bb i) (Bb j) 1))
    (hDa:∀z∈exteriorLogHalf,La (z+2*(Real.pi:ℂ)*I)=La z+2*(Real.pi:ℂ)*I)
    (hDb:∀z∈exteriorLogHalf,Lb (z+2*(Real.pi:ℂ)*I)=Lb z+2*(Real.pi:ℂ)*I)
    {ba bb:ℂ}(hFarA:Tendsto (fun z=>La z-z) (comap re atTop) (𝓝 ba))
    (hFarB:Tendsto (fun z=>Lb z-z) (comap re atTop) (𝓝 bb))
    (i₀:ι)(hPhase:∀i,phaseAngle (Ba i)=phaseAngle (Bb i))
    (hx:∀i,x i∈K)(hy:∀i,y i∈K'):
    ∃F:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic F β ∧ EqOn F (Jb∘Q∘Ja.symm) (Ja '' physicalGreenCap d a D.W)∧
      (∀j∈Icc (1:ℕ) M,F (criticalOrbit d a₀ j)=criticalOrbit d b₀ j)∧
      (∀t≥D.δ,∀θ:ℝ,F (directPhysicalStrip hd a₀ (t,θ))=directPhysicalStrip hd b₀ (t,θ))∧
        (∀i,∀U:ℝ,phaseAngle U=phaseAngle (Ba i)→Lnd (finitePostcritical d b₀ M)ᶜ
          (F∘highPhysicalArm hd a₀ (Ja (x i)) D.δ 0 U)
          (highPhysicalArm hd b₀ (Jb (y i)) D.δ 0 U))∧
        ∀i j,∀U V s s':ℝ,phaseAngle U=phaseAngle (Ba i)→phaseAngle V=phaseAngle (Ba j)→
          0<s→0<s'→Lnd (finitePostcritical d b₀ M)ᶜ
          (F∘directPhysicalRankCap hd a₀ (Ja (x i)) (Ja (x j)) U V s)
          (directPhysicalRankCap hd b₀ (Jb (y i)) (Jb (y j)) U V s'):=by
  classical
  obtain ⟨F,β,hF,hFix,hMk,hHigh,ka,kb,hArm,hCap⟩:=
    actual_fixed_normalized_exterior_rank_patch hd hn ha hb ha₀ hb₀ hK hK' Ja Jb Q hIa hIb hJa hJb hQqc
      hCcap D hMa hMb hQ hR₀ hR₀1 hOuter hLa hLb hEa hEb hPa hPb x y A Ba Bb hx hy hA hA' hSafe hSafe'
      hRays hBa hBb hLima hLimb ra rb Ca Cb hra hrb hCa hCb haCone hbCone hCaps
  let X:=range (phaseAngle∘Ba)
  let u₀:X:=⟨phaseAngle (Ba i₀),⟨i₀,rfl⟩⟩
  letI:Fintype X:=(finite_range (phaseAngle∘Ba)).fintype
  obtain ⟨rep,k,hRep,hOneA,hOneB,hCover⟩:=
    actual_choose_actual_one_turn_pair hd ha hb ha₀ hb₀ hK hK' Ja Jb hIa hIb hLa hLb hEa hEb hDa hDb
      hPa hPb hFarA hFarB i₀ A Ba Bb hPhase hLima hLimb
  have hSa(i:ι):Ja (x i)∉positivePostcritical d a₀:=(actual_model_return_marks_avoid hn Ja hMa).1 _ (hSafe i)
  have hSb(i:ι):Jb (y i)∉positivePostcritical d b₀:=(actual_model_return_marks_avoid hn Jb hMb).1 _ (hSafe' i)
  have hY(i:ι):Jb (y i)∈filledJuliaSet d b₀:=hIb ▸ mem_image_of_mem Jb (hy i)
  have hOuter1:∀t≥(1:ℝ),∀θ:ℝ,Q (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ):=
    fun t ht θ=>hOuter t (hR₀1.trans ht) θ
  have hImage:(Jb∘Q∘Ja.symm) '' (Ja '' physicalGreenCap d a D.W)=Jb '' physicalGreenCap d b D.W:=
    (actual_fixed_hybrid_compact_image_pair hd ha hb Ja Jb D.hW).2.2 Q hOuter1
  have hTarget:F '' (Ja '' physicalGreenCap d a D.W)⊆Jb '' physicalGreenCap d b D.W:=by
    rintro _ ⟨z,hz,rfl⟩
    rw[hFix hz,←hImage]
    exact ⟨z,hz,rfl⟩
  obtain ⟨F',β',hF',hFix',hMk',hHi,hArm',hCaps'⟩:=
    actual_all_raw_occurrences_after_fixed_common_deck hd ha₀ hb₀ F hF hMk D.hδ hHigh u₀
      (Ja∘x) (Jb∘y) Ba Bb hPhase hBa hBb hSa hSb hY rep k hOneA hOneB hCover ka kb hArm hTarget
      D.hTwLow D.hTwHigh D.hTwδ D.twist
  exact ⟨F',β',hF',hFix'.trans hFix,hMk',hHi,hArm',hCaps'⟩

end GeneralMultibrot.ActualNormalizedFilledEnd

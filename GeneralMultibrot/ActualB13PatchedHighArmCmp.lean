/- The actual patched normalized comparison transports the
complete family of high arms. Each side receives ONE genuine
outer-connector deck adjustment, the same for every marked
ray. All actual local conical limits and the literal retained
physical path comparison are preserved. -/
module
public import GeneralMultibrot.ActualB13HybridHighArmLog
public import GeneralMultibrot.ActualB13ConnectorAttachedArm
public import GeneralMultibrot.ActualB13SelectedModelOrbitTransfer
public import GeneralMultibrot.ActualB13FiniteCapChains
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2800000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "cat"=>ActualB13LandedPathClass.join

theorem actual_patched_high_arm_comparison {d M:ℕ}(hd:2≤d)
    {a b a₀ b₀:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    (ha₀:a₀∈multibrotSet d)(hb₀:b₀∈multibrotSet d)
    {K K':Set ℂ}(hK:K⊆filledJuliaSet d a)(hK':K'⊆filledJuliaSet d b)
    (Ja Jb F:ℂ≃ₜℂ)(hIa:Ja '' K=filledJuliaSet d a₀)(hIb:Jb '' K'=filledJuliaSet d b₀)
    (hF:MapsTo F (finitePostcritical d a₀ M)ᶜ (finitePostcritical d b₀ M)ᶜ)
    {La Lb:ℂ→ℂ}(hLa:ContinuousOn La exteriorLogHalf)(hLb:ContinuousOn Lb exteriorLogHalf)
    (hEa:∀z∈exteriorLogHalf,exp (La z)=globalPhi d hd a₀ (Ja (globalChi d hd a (exp z))))
    (hEb:∀z∈exteriorLogHalf,exp (Lb z)=globalPhi d hd b₀ (Jb (globalChi d hd b (exp z))))
    (hPa:∀z∈exteriorLogHalf,0<(La z).re)(hPb:∀z∈exteriorLogHalf,0<(Lb z).re)
    {ι:Type*}(x y:ι→ℂ)(A Ba Bb:ι→ℝ)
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
    {H H' A₀ A₀':ℝ}(hH:0<H)(hH':0<H')
    {Γa Γb:ℝ→ℂ}
    (hΓa:FullPath (filledJuliaSet d a₀)ᶜ (directPhysicalStrip hd a₀ (H',A₀'))
      (Ja (directPhysicalStrip hd a (H,A₀))) Γa)
    (hΓb:FullPath (filledJuliaSet d b₀)ᶜ (directPhysicalStrip hd b₀ (H',A₀'))
      (Jb (directPhysicalStrip hd b (H,A₀))) Γb)
    (hEqΓ:EqOn (F∘Γa) Γb I₁)
    (hEqP:∀i,EqOn (F∘Ja∘highPhysicalArm hd a (x i) H A₀ (A i))
      (Jb∘highPhysicalArm hd b (y i) H A₀ (A i)) I₁):
    ∃ka kb:ℤ,∀i,
      Lnd (finitePostcritical d b₀ M)ᶜ
        (F∘highPhysicalArm hd a₀ (Ja (x i)) H' A₀' (Ba i+ka))
        (highPhysicalArm hd b₀ (Jb (y i)) H' A₀' (Bb i+kb)):=by
  let Z:ℂ:=(H:ℂ)+(2*Real.pi*A₀:ℝ)*I
  let Z':ℂ:=(H':ℂ)+(2*Real.pi*A₀':ℝ)*I
  have hZ:Z∈exteriorLogHalf:=by change 0<Z.re;simpa[Z,add_re,mul_re] using hH
  have hZ':0<Z'.re:=by simpa[Z',add_re,mul_re] using hH'
  have hZa:directPhysicalStrip hd a (H,A₀)=globalChi d hd a (exp Z):=by
    simp only[Z,exp_add,←ofReal_exp,directPhysicalStrip,rayPt,phaseAngle]
  have hZb:directPhysicalStrip hd b (H,A₀)=globalChi d hd b (exp Z):=by
    simp only[Z,exp_add,←ofReal_exp,directPhysicalStrip,rayPt,phaseAngle]
  have hZ'a:directPhysicalStrip hd a₀ (H',A₀')=globalChi d hd a₀ (exp Z'):=by
    simp only[Z',exp_add,←ofReal_exp,directPhysicalStrip,rayPt,phaseAngle]
  have hZ'b:directPhysicalStrip hd b₀ (H',A₀')=globalChi d hd b₀ (exp Z'):=by
    simp only[Z',exp_add,←ofReal_exp,directPhysicalStrip,rayPt,phaseAngle]
  let Ea:=ActualCanonicalExteriorPair.actual_global_exterior_pair hd ha₀
  let Eb:=ActualCanonicalExteriorPair.actual_global_exterior_pair hd hb₀
  have hEnda:Γa 1=globalChi d hd a₀ (exp (La Z)):=by
    rw[hEa _ hZ,←hZa,←hΓa.2.2.2,Ea.right _ (hΓa.2.1 oI)]
  have hEndb:Γb 1=globalChi d hd b₀ (exp (Lb Z)):=by
    rw[hEb _ hZ,←hZb,←hΓb.2.2.2,Eb.right _ (hΓb.2.1 oI)]
  obtain ⟨Ua,ka,hUa,hUPa,hUa0,hUa1⟩:=actual_exterior_connector_log hd ha₀ hΓa.1 hΓa.2.1 hZ'
    (hPa _ hZ) (hΓa.2.2.1.trans hZ'a) hEnda
  obtain ⟨Ub,kb,hUb,hUPb,hUb0,hUb1⟩:=actual_exterior_connector_log hd hb₀ hΓb.1 hΓb.2.1 hZ'
    (hPb _ hZ) (hΓb.2.2.1.trans hZ'b) hEndb
  refine ⟨ka,kb,?_⟩
  intro i
  obtain ⟨Ga,hGa,hGa0,hGa1,hGPa,hGCa,hEqGa⟩:=actual_hybrid_high_arm_log hd ha ha₀ hK Ja hIa hLa hEa hPa
    (x:=x i) (H:=H) (A₀:=A₀) hH (hra i) (hCa i) (hLima i) (haCone i)
  obtain ⟨Gb,hGb,hGb0,hGb1,hGPb,hGCb,hEqGb⟩:=actual_hybrid_high_arm_log hd hb hb₀ hK' Jb hIb hLb hEb hPb
    (x:=y i) (H:=H) (A₀:=A₀) hH (hrb i) (hCb i) (hLimb i) (hbCone i)
  have hAa:=actual_connector_attached_high_arm hd ha₀ hH' (hBa i)
    hUa hUPa hUa0 hUa1 hGa hGa0 hGa1 hGPa hEqGa (hCa i) hGCa
  have hAb:=actual_connector_attached_high_arm hd hb₀ hH' (hBb i)
    hUb hUPb hUb0 hUb1 hGb hGb0 hGb1 hGPb hEqGb (hCb i) hGCb
  have Ha':=hAa.mono (compl_subset_compl.2 (finitePostcritical_subset_positive d a₀ M))
  have Hb':=hAb.mono (compl_subset_compl.2 (finitePostcritical_subset_positive d b₀ M))
  have Hc:=Ha'.comp F.continuous hF
  have hP:EqOn (F∘cat Γa (Ja∘highPhysicalArm hd a (x i) H A₀ (A i)))
      (cat Γb (Jb∘highPhysicalArm hd b (y i) H A₀ (A i))) I₁:=by
    intro t ht
    by_cases e:t≤1/2
    · simp only[ActualB13LandedPathClass.join,if_pos e,Function.comp_def]
      exact hEqΓ (show 2*t∈I₁ from ⟨by linarith[ht.1],by linarith⟩)
    · simp only[ActualB13LandedPathClass.join,if_neg e,Function.comp_def]
      exact hEqP i (show 2*t-1∈I₁ from ⟨by linarith[not_le.1 e],by linarith[ht.2]⟩)
  exact (Hc.congr hP (fun _ _=>rfl)).symm.trans Hb'

end GeneralMultibrot.ActualNormalizedFilledEnd

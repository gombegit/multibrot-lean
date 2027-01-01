/- The identical physical band and cutoff on a large operating Tan
and its literal restricted Tan give the same output germ, despite
independent principal solves. This identifies the actual moving-family
rank on the larger operating space with D₂ composed with restriction.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveAdjacentProjectionIdentities
@[expose] public section
noncomputable section
open Set Filter Topology Function Metric Complex MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveTwoBandActualCompatibility
open GeneralMultibrot.ActualPrimitiveCofinalNestedIdentities
namespace GeneralMultibrot.ActualPrimitiveSameBandProjectionRestriction
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_same_band_projection_restriction
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    {X U:Set ℂ}(hUX:U⊆X){q₀:Tan d X}
    {a' a h b c e:ℝ}(ha':0<a')(haa:a'<a)(hac:a<c/(d:ℝ))
    (hbc:b<c)(hce:c/(d:ℝ)<e)(heb:e<b)
    {χ:ℂ→ℝ}(hLow:∀z,matedGreen d y H z≤a'→χ z=0)
    (hHigh:∀z,c≤matedGreen d y H z→χ z=0)
    (A:Projection d y H X q₀ a' a h b c e χ)
    {p₀:Tan d U}(hp₀:p₀=tanRestrict hUX q₀)
    (B:Projection d y H U p₀ a' a h b c e χ):
    ∀ᶠ q in 𝓝 q₀,B.proj (tanRestrict hUX q)=A.proj q:=by
  subst p₀
  let W:=cap d y H e
  let ρ:=tanRestrict (d:=d) hUX
  let q₁:=ρ q₀
  let E:ℝ:=(c/(d:ℝ)+e)/2
  have hE:c/(d:ℝ)<E:=by dsimp[E];linarith
  have hEe:E<e:=by dsimp[E];linarith
  let Ω:={q:Tan d X|q∈ball q₀ A.ε∧ρ q∈ball q₁ B.ε}
  have hΩ:Ω∈𝓝 q₀:=Eventually.and (show ∀ᶠ q in 𝓝 q₀, q ∈ ball q₀ A.ε from ball_mem_nhds _ A.εpos)
    (ρ.continuous.continuousAt.tendsto.eventually_mem (ball_mem_nhds q₁ B.εpos))
  apply actual_cofinal_nested_identity hΩ
  intro p hp hpLim
  let p':ℕ→Tan d U:=fun j=>ρ (p j)
  have hp₁:∀j,p j∈ball q₀ A.ε:=fun j=>(hp j).1
  have hp₂:∀j,p' j∈ball q₁ B.ε:=fun j=>(hp j).2
  have hp'Lim:Tendsto p' atTop (𝓝 q₁):=ρ.continuous.continuousAt.tendsto.comp hpLim
  obtain ⟨hM₁,hΦ₁,hΦ₁I,hJ₁,hJ₁I⟩:=A.seq p hp₁ hpLim
  obtain ⟨hM₂,hΦ₂,hΦ₂I,hJ₂,hJ₂I⟩:=B.seq p' hp₂ hp'Lim
  have hRet₁:∀j z,A.J (p j) z∈W→
      fn (A.proj (p j)) (A.J (p j) z)=A.J (p j) (criticalIter d y z):=by
    intro j z hz
    rw[A.ret _ (hp₁ j) _ (subset_closure hz),(A.J (p j)).symm_apply_apply]
  have hRet₂:∀j z,B.J (p' j) z∈W→
      fn (B.proj (p' j)) (B.J (p' j) z)=B.J (p' j) (criticalIter d y z):=by
    intro j z hz
    rw[B.ret _ (hp₂ j) _ (subset_closure hz),(B.J (p' j)).symm_apply_apply]
  have hMatch₂:∀j z,matedGreen d y H z∈Icc a' c→
      ∀w∈closedBall z B.r,fn (p' j) w=fn q₀ z→w=B.M (p' j,z):=by
    intro j z hz w hw heq
    have hzU:z∈U:=B.disk z hz (mem_closedBall_self (le_of_lt B.rpos))
    have hq:fn q₁ z=fn q₀ z:=fn_tanRestrict_eq hUX q₀ (subset_closure hzU)
    exact ((B.matching _ (hp₂ j) z hz).2.2 w hw (heq.trans hq.symm))
  have hResult:=actual_two_band_actual_compatibility hd hy hH hH0 ha' haa
    (show a<max c c/(d:ℝ) by rw[max_self];exact hac) hbc hbc
    (show max c c/(d:ℝ)<E by rw[max_self];exact hE) hEe
    (show E<min b b by rw[min_self];exact hEe.trans heb) B.rpos
    (fun j=>A.Φqc _ (hp₁ j)) (fun j=>B.Φqc _ (hp₂ j))
    (fun j=>A.Jqc _ (hp₁ j)) (fun j=>B.Jqc _ (hp₂ j))
    (fun j=>A.Jzero _ (hp₁ j)) (fun j=>B.Jzero _ (hp₂ j))
    (fun j=>A.hybrid _ (hp₁ j)) (fun j=>B.hybrid _ (hp₂ j))
    hJ₁ hJ₂ hJ₂I hΦ₁ hΦ₂I
    (fun j _ hz=>(fn_tanRestrict_eq hUX (p j) (subset_closure hz)).symm)
    B.disk (fun j z hz=>(A.matching _ (hp₁ j) z hz).2.1) hMatch₂ hM₁
    (fun j=>A.Φeq _ (hp₁ j)) (fun j=>B.Φeq _ (hp₂ j))
    (fun z hz=>⟨hLow z hz,hLow z hz⟩) (fun _ _=>rfl)
    hHigh hHigh (fun j=>A.Leq _ (hp₁ j)) (fun j=>B.Leq _ (hp₂ j))
    (fun j=>A.Lhol _ (hp₁ j)) (fun j=>B.Lhol _ (hp₂ j)) hRet₁ hRet₂
  exact hResult.mono fun j hj=>hj.symm

theorem actual_same_band_residual_derivative
    {d:ℕ}{X U W:Set ℂ}(hUX:U⊆X)(hWU:W⊆U)
    {q₀:Tan d X}
    (A:Tan d X→Tan d W)(B:Tan d U→Tan d W)
    (hA:DifferentiableAt ℂ A q₀)(hB:DifferentiableAt ℂ B (tanRestrict hUX q₀))
    (hSame:∀ᶠ q in 𝓝 q₀,B (tanRestrict hUX q)=A q):
    (fderiv ℂ (fun q=>tanRestrict hWU q-B q) (tanRestrict hUX q₀)).comp
      (tanRestrict hUX)=fderiv ℂ (fun q=>tanRestrict (hWU.trans hUX) q-A q) q₀:=by
  let ρ:=tanRestrict (d:=d) hUX
  let ν:=tanRestrict (d:=d) hWU
  let σ:=tanRestrict (d:=d) (hWU.trans hUX)
  let R:=fun q=>ν q-B q
  let S:=fun q=>σ q-A q
  have hR:HasFDerivAt R (fderiv ℂ R (ρ q₀)) (ρ q₀):=
    (ν.differentiableAt.sub hB).hasFDerivAt
  have hS:HasFDerivAt S (fderiv ℂ S q₀) q₀:=
    (σ.differentiableAt.sub hA).hasFDerivAt
  have hEq:R∘ρ=ᶠ[𝓝 q₀]S:=by
    filter_upwards[hSame] with q hq
    change ν (ρ q)-B (ρ q)=σ q-A q
    have hr:ν (ρ q)=σ q:=congrFun (congrArg DFunLike.coe (tanRestrict_comp hWU hUX)) q
    rw[hr,hq]
  exact (hR.comp _ ρ.hasFDerivAt).unique (hS.congr_of_eventuallyEq hEq)

end GeneralMultibrot.ActualPrimitiveSameBandProjectionRestriction

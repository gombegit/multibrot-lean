/- A tiny canonical fixed leaf produces a genuine same-label perturbation
of the larger physical frame. Reseaming that actual frame gives the
preselected quantitative hybrid room, not the tiny projector's possibly
small collar. This is the analytic-germ class inclusion needed by old
reverse-radius charts. -/
module
public import GeneralMultibrot.ActualPrimitiveRecenteredRelativeUniformFrame
public import GeneralMultibrot.ActualPrimitiveFrameCoreFill
public import GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
public import GeneralMultibrot.ActualPrimitiveUniformFramedConnectedLabel
public import GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Function
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.FramedUnicriticalGerm GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveRecenteredRelativeUniformFrame
open GeneralMultibrot.ActualPrimitiveFrameCoreFill GeneralMultibrot.ActualPrimitiveFrameCoreComplete
open GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
open GeneralMultibrot.ActualPrimitiveUniformFramedConnectedLabel
namespace GeneralMultibrot.ActualPrimitiveTinyFixedLargerFrameRoom
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem actual_tiny_fixed_larger_frame_room
    {d:ℕ}(hd:2≤d){X V:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)
    (hVX:V⊆X){q₀:Tan d X}
    (L:Frame d (fn q₀))(hUX:closure L.U⊆X)
    {r₀ ρ₀ σ b₀ M₀:ℝ}(hr₀:0<r₀)(hr₀1:r₀<1)
    (hρ0:0≤ρ₀)(hσ0:(1:ℝ)/2<σ)(hσ1:σ<1)(hσρ:ρ₀<σ^d)
    (hb₀:0<b₀)(hM₀:0<M₀)
    (hBound:∀z∈closure L.U,‖L.target.ψ z‖≤ρ₀)
    (hSource:b₀≤‖deriv L.source.φ 0‖)
    (hTarget:∀α∈closedBall (0:ℂ) (1/2),‖deriv L.target.φ α‖≤M₀)
    {y:ℂ}(hy:y∈multibrotSet d)(hy0:y≠0){H:ℂ≃ₜℂ}
    {a' a h b c e:ℝ}(he:0<e)
    (hc:0<c)
    {χ:ℂ→ℝ}(P:Projection d y H V (tanRestrict hVX q₀) a' a h b c e χ)
    (hWcap:cap d y H e⊆L.source.φ ''closedBall (0:ℂ) r₀)
    {Δ ξ:ℝ}(hUniform:∀{F:ℂ→ℂ}(M:Frame d F)(hZero:(0:ℂ)∈fill M)
      (hCut:∀z∈closure M.U,‖M.target.ψ z‖≤(1+ρ₀/σ^d)/2)
      (hRat:‖deriv M.target.φ 0‖≤(4*M₀/b₀)*‖deriv M.source.φ 0‖)
      (J₀:ℂ≃ₜℂ)(β₀:BeltramiCoeff)(hJ₀:IsQCAnalytic J₀ β₀)(hJ₀0:J₀ 0=0)
      (hJ₀Img:J₀ ''fill M=filledJuliaSet d y)
      {O:Set ℂ}(hO:IsOpen O)(hKO:fill M⊆O)
      (hConj₀:∀z∈O,J₀ (F z)=criticalIter d y (J₀ z))
      (hAE₀:∀ᵐ z:ℂ,z∈fill M→DifferentiableAt ℂ J₀ z),
      ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
        J ''fill M=filledJuliaSet d y∧
        (∀ᵐ z:ℂ,z∈fill M→DifferentiableAt ℂ J z)∧
        (∀z,greenPotential d y (J z)<ξ→J (F z)=criticalIter d y (J z))):
    ∀ᶠ q in 𝓝 q₀,
      let p:=tanRestrict hVX q
      P.proj p=tanRestrict P.sub p→
      ∃K:Set ℂ,IsCompact K∧IsPreconnected K∧(0:ℂ)∈K∧
        K⊆cap d y H e∧MapsTo (fn q) K K∧
        ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
          J ''K=filledJuliaSet d y∧
          (∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ J z)∧
          (∀z,greenPotential d y (J z)<ξ→J (fn q z)=criticalIter d y (J z)):=by
  let ρ:=tanRestrict (d:=d) hVX
  have hRadius:∀ᶠ q in 𝓝 q₀,ρ q∈ball (ρ q₀) P.ε:=
    ρ.continuous.continuousAt.tendsto.eventually_mem (ball_mem_nhds _ P.εpos)
  have hNew:=actual_recentered_relative_uniform_proper_frame hd hX hX0 L hUX
    hr₀ hr₀1 hρ0 hσ0 hσ1 hσρ hb₀ hM₀ hBound hSource hTarget
  filter_upwards[hRadius,hNew] with q hBall hM
  dsimp only
  intro hFixed
  obtain ⟨M,hMU,hMV,hRoom,hRat,hCut⟩:=hM
  let J₀:=P.J (ρ q)
  let K:=J₀ ''filledJuliaSet d y
  let W:=cap d y H e
  have hK:IsCompact K:=(isCompact_filledJuliaSet hd y).image J₀.continuous
  have hKc:IsPreconnected K:=(connected_filledJulia_and_boundary hd hy).1.isPreconnected.image _ J₀.continuous.continuousOn
  have hKf:IsPreconnected Kᶜ:=by
    rw[show Kᶜ=J₀ ''(filledJuliaSet d y)ᶜ from (J₀.image_compl _).symm]
    exact (filledJuliaSet_compl_connected hd y).isPreconnected.image _ J₀.continuous.continuousOn
  have hJ00:J₀ 0=0:=P.Jzero _ hBall
  have hK0:(0:ℂ)∈K:=hJ00 ▸ mem_image_of_mem J₀ ((mem_multibrotSet_iff_zero_mem_filled d y).1 hy)
  have hHeight:0<(c/(d:ℝ)+e)/2:=by positivity
  have hKW:K⊆W:=by
    apply (image_mono ?_).trans (P.inner _ hBall)
    intro z hz
    change greenPotential d y z ≤ (c/(d:ℝ)+e)/2
    rw[greenPotential_zero_of_mem_filled hd hz]
    exact hHeight.le
  have hKMu:K⊆M.U:=hKW.trans (hWcap.trans hRoom)
  have hWo:IsOpen W:=(actual_mated_open_cap hd hy H he).1
  have hConj:∀z∈W,J₀.symm (fn q z)=criticalIter d y (J₀.symm z):=by
    intro z hz
    apply J₀.injective
    rw[J₀.apply_symm_apply,←fn_tanRestrict_eq hVX q (subset_closure (P.sub hz)),
      ←fn_tanRestrict_eq P.sub (ρ q) (subset_closure hz),←hFixed,P.ret _ hBall _ (subset_closure hz)]
  have hConjK:∀z∈K,J₀.symm (fn q z)=criticalIter d y (J₀.symm z):=
    fun z hz=>hConj z (hKW hz)
  have hJMap:J₀.symm ''K=filledJuliaSet d y:=by
    change J₀.symm ''(J₀ ''filledJuliaSet d y)=_
    rw[image_image];simp
  obtain ⟨γ,hJQC,hJAE⟩:=actual_inverse_hybrid_AE_full_core
    (P.Jqc _ hBall) (rfl:J₀ ''filledJuliaSet d y=K) (P.hybrid _ hBall)
  have hJI0:J₀.symm 0=0:=J₀.injective (by rw[J₀.apply_symm_apply,hJ00])
  have hKn:K.Nontrivial:=by
    have h0M:(0:ℂ)∈filledJuliaSet d y:=(mem_multibrotSet_iff_zero_mem_filled d y).1 hy
    have hyM:y∈filledJuliaSet d y:=by
      have hF:criticalIter d y 0∈filledJuliaSet d y:=by
        change (0:ℂ) ∈ criticalIter d y ⁻¹' filledJuliaSet d y
        rw [preimage_filledJuliaSet hd y]
        exact h0M
      simpa[criticalIter,zero_pow (by omega:d≠0)] using hF
    exact ⟨J₀ y,mem_image_of_mem _ hyM,J₀ 0,mem_image_of_mem _ h0M,fun he=>hy0 (J₀.injective he)⟩
  have hFill:fill M=K:=actual_frame_hybrid_core_fill hd M hK hKc hKf hKn hKMu hK0
    hJI0 hJMap hConjK
  obtain ⟨J,β,hJ,hJK,hJ0,hMap,hAE,hRet⟩:=hUniform M (hFill.symm ▸ hK0) hCut hRat J₀.symm γ hJQC hJI0
    (hFill.symm ▸ hJMap) hWo (hFill.symm ▸ hKW) hConj (hFill.symm ▸ hJAE)
  have hInv:MapsTo (fn q) K K:=(actual_frame_hybrid_core_complete hd M hKMu hK0 hJI0 hJMap hConjK).1
  exact ⟨K,hK,hKc,hK0,hKW,hInv,J,β,hJ,hJK,hJ0,hFill ▸ hMap,hFill ▸ hAE,hRet⟩
end GeneralMultibrot.ActualPrimitiveTinyFixedLargerFrameRoom

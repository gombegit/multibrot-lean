/- One degree-only choice of quantitative limits and cap floor precedes
both original linked/marked frames and every recovered weak frame.
The finite atlas is fixed at each nonzero corridor class independently
of physical sample parameters, renormalization periods, and Copy labels. -/
module
public import GeneralMultibrot.ActualPrimitiveUniversalCopyCorridorJetAtlasOperatingRadius
public import GeneralMultibrot.ActualPrimitiveUniversalCopyCorridorJetAtlas
public import GeneralMultibrot.ActualPrimitiveCopyCorridorJetAtlasWeakLimitCommonFrame
public import GeneralMultibrot.ActualPrimitiveOriginalCopyLinkedCorridorFrameProvider
public import GeneralMultibrot.ActualPrimitiveOriginalCopyCanonicalCorridorFrameProvider
public import GeneralMultibrot.ActualPrimitiveCopyCorridorAtlasPhysicalTransfer
public import GeneralMultibrot.ActualPrimitiveWeakLimitCopyDegreeOnlyRecovery
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveCenterRadius GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveWeakModelChart GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveWeakLimitCopyDegreeOnlyRecovery
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
open GeneralMultibrot.ActualPrimitiveCommonCopyCorridorFrameAtlas GeneralMultibrot.ActualPrimitiveRecoveredFrameBoundsInherited
open GeneralMultibrot.ActualPrimitiveDegreeOnlyRecoveredFrameLimit GeneralMultibrot.ActualPrimitiveCopyCorridorAtlasPhysicalTransfer
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitiveUniversalCopyCorridorJetAtlas
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetAtlasWeakLimitCommonFrame
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveOriginalCopyLinkedCorridorFrameProvider
open GeneralMultibrot.ActualPrimitiveOriginalCopyCanonicalCorridorFrameProvider
open GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.ActualPrimitiveDHNormalizedModelUnique
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualPrimitiveUniversalCopyCorridorJetAtlasOperatingRadius
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetRadiusShrink
namespace GeneralMultibrot.ActualPrimitiveCommonDegreeCopyCorridorJetAtlasCommonFrame
set_option maxHeartbeats 5000000

theorem actual_common_degree_copy_corridor_jet_atlas_with_common_frame {d:ℕ}(hd:2≤d):
    ∃ b B C' ρ' floor:ℝ,0<b∧0<B∧0<C'∧0≤ρ'∧ρ'<1∧0<floor∧
    (∀{Ymodel:Set ℂ}{n:ℕ}(hp:2≤n+1){c a σ:ℂ}(hσ:σ^(d-1)=(d:ℂ)^n)(hc:c∈multibrotSet d)
      (R:MarkedReturnData d (n+1) c)
      (hSep:∀i<n+1,∀j<n+1,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L)
        ((criticalIter d c)^[j] ''littleFill R.L))
      (hLink:∀U:Set ℂ,IsOpen U→littleFill R.L⊆U→Linked d (n+1) c U a)
      (Copy:PrimitiveCopyMember (p:=n+1) hd a)
      {m:ℂ}(hm:m∈Ymodel)
      (H:ℂ≃ₜℂ)(βH:BeltramiCoeff)(hH:IsQCAnalytic H βH)(hH0:H 0=0)
      (hHmap:H ''littleFill R.L=filledJuliaSet d m)
      {U:Set ℂ}(hU:IsOpen U)(hKU:littleFill R.L⊆U)
      (hHconj:∀z∈U,H ((criticalIter d c)^[n+1] z)=criticalIter d m (H z))
      (hHhy:∀ᵐ z:ℂ,z∈littleFill R.L→DifferentiableAt ℂ H z),
      ∃T:CorridorFrame d Ymodel b B C' ρ',∃R':MarkedReturnData d (n+1) c,
        let α:=(scalePolynomial d n σ).eval c
        α≠0∧T.P=actualReturn d n σ c∧T.a=m∧
        T.L.U=(fun z:ℂ=>α*z) ''R'.L.U∧T.L.V=(fun z:ℂ=>α*z) ''R'.L.V∧
        fill T.L=(fun z:ℂ=>α*z) ''littleFill R'.L∧littleFill R'.L=littleFill R.L∧
        R'.L.V⊆ball (0:ℂ) 8∧
        (∀i,0 < i → i<n+1→Disjoint ((criticalIter d c)^[i] ''R'.L.U) R'.L.V)∧
        (∀U:Set ℂ,IsOpen U→littleFill R'.L⊆U→Linked d (n+1) c U a))∧
    (∀{Ymodel:Set ℂ}{n:ℕ}(hp:2≤n+1){c a σ y:ℂ}(hσ:σ^(d-1)=(d:ℂ)^n)(hc:c∈multibrotSet d)
      (R:MarkedReturnData d (n+1) c)
      (hSep:∀i<n+1,∀j<n+1,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L)
        ((criticalIter d c)^[j] ''littleFill R.L))
      (hLink:∀U:Set ℂ,IsOpen U→littleFill R.L⊆U→Linked d (n+1) c U a)
      (Copy:PrimitiveCopyMember (p:=n+1) hd a)
      (hy:y∈criticalIter d c ''littleFill R.L)(hRep:1<‖cycleMultiplier d c y (n+1)‖)
      {A:ℝ}(hA:A∈landingAngles d hd c y)(hAP:(phaseAngle A)^(d^(n+1))=phaseAngle A)
      (M:GlobalMarkedModel (y:=y) hd R A)(hM:M.a∈Ymodel),
      ∃T:CorridorFrame d Ymodel b B C' ρ',∃R':MarkedReturnData d (n+1) c,
        let α:=(scalePolynomial d n σ).eval c
        α≠0∧T.P=actualReturn d n σ c∧T.a=M.a∧
        T.L.U=(fun z:ℂ=>α*z) ''R'.L.U∧T.L.V=(fun z:ℂ=>α*z) ''R'.L.V∧
        fill T.L=(fun z:ℂ=>α*z) ''littleFill R'.L∧littleFill R'.L=littleFill R.L∧
        R'.L.V⊆ball (0:ℂ) 8∧
        (∀i,0 < i → i<n+1→Disjoint ((criticalIter d c)^[i] ''R'.L.U) R'.L.V)∧
        (∀U:Set ℂ,IsOpen U→littleFill R'.L⊆U→Linked d (n+1) c U a))∧
    (∀{Ymodel:Set ℂ}(hY:IsCompact Ymodel)(hYM:Ymodel⊆multibrotSet d)
      (hClass:∀u∈Ymodel,u∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d u b=b∧‖(d:ℂ)*b^(d-1)‖<1)
      (y:ℂ)(hy0:y≠0)(Good:CopyCorridorRoomChart d hd→Prop)
      (hRadius:∀X:CopyCorridorRoomChart d hd,X.a=y→
        (deriv X.frame.source.φ 0)^d=X.frame.ω*deriv X.frame.target.φ 0→∃r:ℝ,∃hr:0<r,∃hle:r≤X.model.R,Good (shrinkCopyCorridorChart X r hr hle)),
      ∃ε>0,∃T:Finset {X:JetChart d hd//X.a=y∧floor<X.cap∧Good X.toCopyCorridorRoomChart},
        (∀j:CorridorFrame d Ymodel b B C' ρ',dist j.a y<ε→∃X∈T,JetCorridorFits j.L X.val)∧
        (∀ (hy:y∈Ymodel) {G₀ G:ℂ→ℂ}{K₀ U₀:Set ℂ}(X:ModelChart G₀ K₀ U₀)
    {Lcap:ℝ}{Up:Set ℂ}(hUp:IsOpen Up)(hG:ContinuousOn G Up)
    (h0:(0:ℂ)∈Up)(hβ:G 0≠0)
    {K:Set ℂ}(hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)
    (hKn:K.Nontrivial)(hK0:(0:ℂ)∈K)(hK1:(1:ℂ)∈K)
    (hKUp:((fun z:ℂ=>G 0*z) ''K)⊆Up)(hKQ:MapsTo G ((fun z:ℂ=>G 0*z) ''K) X.Q)
    {O:Set ℂ}(hO:IsOpen O)(hKO:((fun z:ℂ=>G 0*z) ''K)⊆O)(hOUp:O⊆Up)
    (H:ℂ≃ₜℂ)(β:BeltramiCoeff)(hH:IsQCAnalytic H β)(hH0:H 0=0)
    (hHImg:H ''((fun z:ℂ=>G 0*z) ''K)=filledJuliaSet d y)
    (hConj:∀z∈O,H (G z)=criticalIter d y (H z))
    (hAE:∀ᵐ z:ℂ,z∈((fun z:ℂ=>G 0*z) ''K)→DifferentiableAt ℂ H z)
    {n:ℕ→ℕ}(hp:∀j,3≤n j+1){c σ a:ℕ→ℂ}
    (hσ:∀j,σ j^(d-1)=(d:ℂ)^(n j))
    (hCopy:∀ᶠ j in atTop,Nonempty (PrimitiveCopyMember (p:=n j+1) hd (a j)))
    (hc:∀j,c j∈closure (X.openClass d (n j+1) (coeffScale d (n j) (σ j)) Lcap Up (a j)))
    (hConv:TendstoLocallyUniformlyOn (fun j=>actualReturn d (n j) (σ j) (c j)) G atTop Up),
    ∃Y∈T,∃s:ℕ→ℕ,Tendsto s atTop atTop∧∃l:Ultrafilter ℕ,(l:Filter ℕ)≤atTop∧
      ∃F:CorridorFrame d Ymodel b B C' ρ',
        F.a=y∧fill F.L=(fun z:ℂ=>G 0*z) ''K∧
        EqOn F.P G (F.L.U∩Up)∧F.J=H∧
        JetCorridorFits F.L Y.val∧
        TendstoLocallyUniformlyOn (fun j=>actualReturn d (n (s j)) (σ (s j)) (c (s j))) F.P l F.L.U∧
      ∀ᶠ j in l,c (s j)∈Y.val.model.openClass d (n (s j)+1) (coeffScale d (n (s j)) (σ (s j)))
        Y.val.cap Y.val.Up (a (s j))∧jetError Y.val (actualReturn d (n (s j)) (σ (s j)) (c (s j)))<1)):=by
  obtain ⟨lo,Hi,ρ,r,Bcrit,C,hlo,hHi,hρ,hρ1,hr,hr1,hBcrit,hC,hRecover⟩:=
    actual_weak_copy_class_limit_reenters_corridor_jet_atlas_with_common_frame hd
  obtain ⟨b₁,B₁,C₁,ρ₁,hb₁,hB₁,hC₁,hρ₁,hρ₁',hLinked⟩:=
    actual_uniform_original_copy_linked_corridor_frames hd
  obtain ⟨b₂,B₂,C₂,ρ₂,hb₂,hB₂,hC₂,hρ₂,hρ₂',hMarked⟩:=
    actual_uniform_original_copy_canonical_corridor_frames hd
  let b:=min lo (min b₁ b₂)
  let B:=max Hi (max B₁ B₂)
  let C':=max Bcrit (max C₁ C₂)
  let ρ':=max ρ (max ρ₁ ρ₂)
  let floor:=2*(max 1 C*Bcrit)
  have hb:0<b:=lt_min hlo (lt_min hb₁ hb₂)
  have hB:0<B:=hHi.trans_le (le_max_left _ _)
  have hC':0<C':=hBcrit.trans_le (le_max_left _ _)
  have hρ' : 0≤ρ':=hρ.le.trans (le_max_left _ _)
  have hρ'1:ρ'<1:=max_lt hρ1 (max_lt hρ₁' hρ₂')
  have hfloor:0<floor:=mul_pos (by norm_num) (mul_pos (zero_lt_one.trans_le (le_max_left _ _)) hBcrit)
  refine ⟨b,B,C',ρ',floor,hb,hB,hC',hρ',hρ'1,hfloor,?_,?_,?_⟩
  · exact hLinked ((min_le_right _ _).trans (min_le_left _ _))
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact hMarked ((min_le_right _ _).trans (min_le_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))
  · intro Ymodel hY hYM hClass y hy0 Good hRadius
    obtain ⟨ε,hε,S,hAtlas⟩:=actual_universal_copy_local_corridor_jet_atlas_operating_radius hd
      hb hB hC'.le hρ' hρ'1 hY hYM hClass floor y hy0 Good hRadius
    refine ⟨ε,hε,S,hAtlas,?_⟩
    -- The recovery proof operates on the same selected chart, forgetting
    -- only its Good witness, then recovering that witness from image membership.
    classical
    let forget:{X:JetChart d hd//X.a=y∧floor<X.cap∧Good X.toCopyCorridorRoomChart}→
      {X:JetChart d hd//X.a=y∧floor<X.cap}:=fun X=>⟨X.val,X.property.1,X.property.2.1⟩
    let T:=S.image forget
    have hAT:∀j:CorridorFrame d Ymodel b B C' ρ',dist j.a y<ε→∃X∈T,JetCorridorFits j.L X.val:=by
      intro j hj
      obtain ⟨X,hX,hFit⟩:=hAtlas j hj
      exact ⟨forget X,Finset.mem_image_of_mem _ hX,hFit⟩
    intro hy G₀ G K₀ U₀ X Lcap Up hUp hG h0 hβ K hK hKc hKf hKn hK0 hK1 hKUp hKQ O hO hKO hOUp H β hH hH0 hHImg hConj hAE n hp c σ a hσ hCopy hc hConv
    obtain ⟨Z,hZT,s,hs,l,hl,hReenter⟩:=hRecover
      (min_le_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
      hy hε T hAT X hUp hG h0 hβ hK hKc hKf hKn hK0 hK1 hKUp hKQ hO hKO hOUp H β hH hH0 hHImg hConj hAE hp hσ hCopy hc hConv
    obtain ⟨Y,hYS,rfl⟩:=Finset.mem_image.1 hZT
    exact ⟨Y,hYS,s,hs,l,hl,hReenter⟩
end GeneralMultibrot.ActualPrimitiveCommonDegreeCopyCorridorJetAtlasCommonFrame

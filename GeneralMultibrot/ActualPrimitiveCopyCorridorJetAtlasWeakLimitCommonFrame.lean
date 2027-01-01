/- Joint atlas transfer at a genuine same-class weak limit. This is the
missing geometric implication for a class-zero sequence on an OO
frontier: actual corrected recovery of that weak limit produces a
frame in the *preselected universal atlas*, and actual original sample
parameters re-enter its strict class cofinally. No scalar class-zero
criterion is asserted here; the genuine local hybrid is an input. -/
module
public import GeneralMultibrot.ActualPrimitiveUniversalCopyCorridorJetAtlas
public import GeneralMultibrot.ActualPrimitiveRecoveredFrameChartTransfer
public import GeneralMultibrot.ActualPrimitiveFiniteJetFrontierSeparation
public import GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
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
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveFiniteJetFrontierSeparation
open GeneralMultibrot.ActualPrimitiveRecoveredFrameChartTransfer GeneralMultibrot.ActualPrimitiveFilterFrameConvergence
namespace GeneralMultibrot.ActualPrimitiveCopyCorridorJetAtlasWeakLimitCommonFrame
set_option maxHeartbeats 5000000

theorem actual_weak_copy_class_limit_reenters_corridor_jet_atlas_with_common_frame {d:ℕ}(hd:2≤d)
    :
    ∃lo Hi ρ r Bcrit C:ℝ,0<lo∧0<Hi∧0<ρ∧ρ<1∧0<r∧r<1∧0<Bcrit∧0<C∧
    ∀{b B C' ρ':ℝ}(hb:b≤lo)(hB:Hi≤B)(hC:Bcrit≤C')(hρ':ρ≤ρ')
    {Ymodel:Set ℂ}{y:ℂ}(hy:y∈Ymodel){ε:ℝ}(hε:0<ε)
    (T:Finset {X:JetChart d hd//X.a=y∧2*(max 1 C*Bcrit)<X.cap})
    (hAtlas:∀j:CorridorFrame d Ymodel b B C' ρ',dist j.a y<ε→∃X∈T,JetCorridorFits j.L X.val)
    {G₀ G:ℂ→ℂ}{K₀ U₀:Set ℂ}(X:ModelChart G₀ K₀ U₀)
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
        Y.val.cap Y.val.Up (a (s j))∧jetError Y.val (actualReturn d (n (s j)) (σ (s j)) (c (s j)))<1:=by
  obtain ⟨lo,Hi,ρ,r,Bcrit,C,hlo,hHi,hρ,hρ1,hr,hr1,hBcrit,hC,hRecover⟩:=
    actual_weak_limit_copy_degree_only_recovery hd
  refine ⟨lo,Hi,ρ,r,Bcrit,C,hlo,hHi,hρ,hρ1,hr,hr1,hBcrit,hC,?_⟩
  intro b B C' ρ' hb hB hC' hρ' Ymodel y hy ε hε T hAtlas G₀ G K₀ U₀ X Lcap Up hUp hG h0 hβ
    K hK hKc hKf hKn hK0 hK1 hKUp hKQ O hO hKO hOUp H β hH hH0 hHImg hConj hAE n hp c σ a hσ hCopy hc hConv
  let Jn:ℂ≃ₜℂ:=(Homeomorph.mulLeft₀ (G 0) hβ).trans H
  have hJn0:Jn 0=0:=by change H (G 0*0)=0;rw[mul_zero,hH0]
  have hJn:Jn ''K=filledJuliaSet d y:=by
    change (H∘(fun z:ℂ=>G 0*z)) ''K=_
    rw[Set.image_comp,hHImg]
  have hConjn:∀z∈K,Jn (G (G 0*z)/G 0)=criticalIter d y (Jn z):=by
    intro z hz
    change H (G 0*(G (G 0*z)/G 0))=criticalIter d y (H (G 0*z))
    rw[show G 0*(G (G 0*z)/G 0)=G (G 0*z) by field_simp]
    exact hConj _ (hKO (mem_image_of_mem _ hz))
  obtain ⟨s,hs,hAs,hcs,S,l,hl,P,L,hf,hg,hω,hJet,hCap,hFill,hEq⟩:=
    hRecover X hUp hG h0 hβ hK hKc hKf hKn hK0 hK1 hKUp hKQ hJn0 hJn hConjn hp hσ hCopy hc hConv
  have hL0:(0:ℂ)∈fill L:=by rw[hFill];exact ⟨0,hK0,mul_zero _⟩
  obtain ⟨hfL,hfH,hgL,hgH,hCrit,hNest,_⟩:=actual_recovered_frame_inherits_uniform_bounds hρ1 S l L hf hg hω
  have hEqO:EqOn P G (L.U∩O):=fun z hz=>hEq ⟨hz.1,hOUp hz.2⟩
  have hLO:fill L⊆O:=hFill.symm ▸ hKO
  have hHmap:H ''fill L=filledJuliaSet d y:=by rw[hFill];exact hHImg
  have hAE':∀ᵐ z:ℂ,z∈fill L→DifferentiableAt ℂ H z:=by rw[hFill];exact hAE
  let F:CorridorFrame d Ymodel b B C' ρ':=⟨P,L,hL0,hb.trans hfL,hfH.trans hB,hb.trans hgL,hgH.trans hB,
    hCrit.trans hC',hNest.trans (image_mono (closedBall_subset_closedBall hρ')),hJet,y,hy,H,β,hH,hH0,hHmap,
    L.U∩O,L.Uopen.inter hO,subset_inter (fill_sub_source L) hLO,
    fun z hz=>by rw[hEqO hz];exact hConj z hz.2,hAE'⟩
  obtain ⟨Y,hYT,hY⟩:=hAtlas F (by change dist y y<ε;rw[dist_self];exact hε)
  have hOO:=actual_copy_corridor_recovered_fit_reenters_OO hd S hAs (fun j=>rfl) hcs L hL0 hf hg hω
      Y.val.toCopyCorridorRoomChart Y.property.2 hY.1
  obtain ⟨_,_,hF,_⟩:=actual_filter_return_limit_on_retained_source
    (F:=fun j=>actualReturn d (n (s j)) (σ (s j)) (c (s j)))
    (show 0<d by omega) (fun j=>(S j).fDiff) (fun j=>(S j).fInj)
    L.source.φd L.source.φb.injOn hf L.target.φd hg L.phase hω
    (fun j=>(S j).power)
  rw[L.source.φb.image_eq] at hF
  have hEqP:EqOn (fun z:ℂ=>L.target.φ (L.ω*(invFunOn L.source.φ (ball 0 1) z)^d)) P L.U:=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=L.source.φb.surjOn hz
    dsimp only
    rw[L.source.φb.injOn.leftInvOn_invFunOn hw,L.power _ hw]
  have hConvP:TendstoLocallyUniformlyOn
      (fun j=>actualReturn d (n (s j)) (σ (s j)) (c (s j))) P l L.U:=hF.congr_right hEqP
  have hEach(k:Fin (Y.val.jetCount+1)):
      Tendsto (fun j=>‖(jetScale Y.val:ℂ)*(iteratedDeriv k.val (actualReturn d (n (s j)) (σ (s j)) (c (s j))) 0-
        iteratedDeriv k.val Y.val.G 0)‖^2) l
        (𝓝 (‖(jetScale Y.val:ℂ)*(iteratedDeriv k.val P 0-iteratedDeriv k.val Y.val.G 0)‖^2)):=by
    have hD:=actual_iterated_jet_locally_uniform (l:Filter ℕ) L.Uopen
      (Eventually.of_forall fun j=>(actual_return_holomorphic d (n (s j)) (σ (s j)) (c (s j))).differentiableOn) hConvP k.val
    exact (((hD.tendsto_at (fill_sub_source L hL0)).sub tendsto_const_nhds).const_mul (jetScale Y.val:ℂ)).norm.pow 2
  have hSum:Tendsto (fun j=>jetError Y.val (actualReturn d (n (s j)) (σ (s j)) (c (s j)))) l (𝓝 (jetError Y.val P)):=by
    dsimp[jetError]
    exact tendsto_finsetSum Finset.univ (fun k _=>hEach k)
  exact ⟨Y,hYT,s,hs,l,hl,F,rfl,hFill,hEq,rfl,hY,hConvP,hOO.and (hSum.eventually_lt_const hY.2)⟩
end GeneralMultibrot.ActualPrimitiveCopyCorridorJetAtlasWeakLimitCommonFrame

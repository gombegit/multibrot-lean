/- Proper nontriviality survives the genuine corrected regular cover and actual radial trim. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoProperLiftClasses
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.ActualPrimitivePseudoProperLiftClasses GeneralMultibrot.ActualPrimitivePseudoRegularCover
namespace GeneralMultibrot.ActualPrimitivePseudoProjectedNontrivial
set_option autoImplicit false
set_option maxHeartbeats 2500000
theorem covering_reflects_ptriv {X Y:Type}[TopologicalSpace X][T2Space X][CompactlyCoherentSpace X][TopologicalSpace Y]
    {π:X→Y}(cov:IsCoveringMap π){β:J→X}(hβ:Continuous β)(hT:PTriv (π∘β)):PTriv β:=by
  intro K hK
  obtain ⟨δ,⟨F,hF,hF0,hF1⟩,hAvoid⟩:=hT (π '' K) (hK.image cov.continuous)
  obtain ⟨G,hG,hG0,hGE⟩:=actual_proper_cover_homotopy_lift cov hβ hF hF0
  refine ⟨fun t=>G (1,t),⟨G,hG,hG0,fun _=>rfl⟩,?_⟩
  intro t ht
  exact hAvoid t ⟨G (1,t),ht,(hGE 1 t).trans (hF1 t)⟩

/-- A proper projection transports the genuine homotopy equivalence
of source classes into the actual target proper homotopy class. -/
theorem proper_map_phom {X Y:Type}[TopologicalSpace X][TopologicalSpace Y]
    {π:X→Y}(hp:IsProperMap π){α β:J→X}(hh:PHom α β):PHom (π∘α) (π∘β):=by
  obtain ⟨F,hF,hF0,hF1⟩:=hh
  exact ⟨π∘F,hp.comp hF,fun t=>congrArg π (hF0 t),fun t=>congrArg π (hF1 t)⟩

variable {d n:ℕ}{c:ℂ}{φ:ℂ≃ₜℂ}

/-- Genuine projected thin path remains nontrivial through the true
polynomial regular cover and the physical trim-homeomorphism. -/
theorem actual_pseudo_projected_marked_nontrivial (hd:2≤d){β₀:NoWanderingDomains.BeltramiCoeff}(hQC:NoWanderingDomains.IsQCAnalytic φ β₀)(hφ0:φ 0=0)(V:Set ℂ)(hV:V⊆(actualPseudoValues (criticalIter d c∘φ) n)ᶜ)
    {Y:Type}[TopologicalSpace Y](E:V≃ₜY)
    (β:J→pseudoSource (d:=d) (c:=c) (φ:=φ) (n:=n) V)(hβ:Continuous β)(hNon:¬PTriv β):
    ¬PTriv (E ∘ pseudoProjection (d:=d) (c:=c) (φ:=φ) (n:=n) V ∘ β):=by
  intro ht
  have hT:PTriv (pseudoProjection (d:=d) (c:=c) (φ:=φ) (n:=n) V∘β):=by
    intro K hK
    obtain ⟨γ,hγ,hAvoid⟩:=ht (E '' K) (hK.image E.continuous)
    refine ⟨E.symm∘γ,?_,?_⟩
    · have h:=proper_map_phom E.symm.isProperMap hγ
      simpa only[Function.comp_def,Homeomorph.symm_apply_apply] using h
    · intro t ht
      exact hAvoid t ⟨E.symm (γ t),ht,E.apply_symm_apply _⟩
  exact hNon (covering_reflects_ptriv ((actual_pseudo_regular_cover (by omega:0<d) hQC hφ0 n).mono hV).isCoveringMap_restrictPreimage hβ hT)


end GeneralMultibrot.ActualPrimitivePseudoProjectedNontrivial

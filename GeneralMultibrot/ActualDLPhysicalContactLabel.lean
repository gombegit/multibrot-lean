/-
Physical endpoint labels for the actual completed DL5 lift.
For an added attachment component use the literal anchored inverse
of the true clipped sector; its mark is unique on the physical
obstacle. Ideal endpoints are the actual real coordinates of the
same continued lift.
-/
module
public import GeneralMultibrot.ActualDLOrientedMixedSide
public import GeneralMultibrot.ActualDLMixedStripEndpointLift

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1100000
local notation "Ipar" => Ioo (0:ℝ) 1

theorem actual_physical_contact_label {U K T:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(A:RingCoordinates U K)
    (R:ReflectedOrdinaryEnd A.theta A.P A.h)
    (hRegions:∀z∈T\K,∃D:PhysicalAttachment T K (U\K),z∈D.B)
    {w:ℂ}(hw:w∈S A.h)(hTw:A.P w∈T\K):
    ∃x:ℝ,MixedContactLabel (T:=T) A R x w:=by
  obtain ⟨B,hB⟩:=hRegions _ hTw
  obtain ⟨D,_,_,hD⟩:=actual_lifted_attachment_exists A.exteriorPair hK
    (hU.sdiff hK.isClosed) (fun z hz=>hz.2) A.chart.af R A.fibers B hw ⟨hB,hTw⟩
  exact ⟨D.mark,Or.inr ⟨D,hw,hTw,hD,rfl⟩⟩

theorem actual_mixed_contact_label_unique {U K T:Set ℂ}
    (A:RingCoordinates U K)(R:ReflectedOrdinaryEnd A.theta A.P A.h)
    {x y:ℝ}{w:ℂ}(hx:MixedContactLabel (T:=T) A R x w)
    (hy:MixedContactLabel (T:=T) A R y w):x=y:=by
  rcases hx with hx|⟨D,hw,hTw,hD,hx⟩
  · rcases hy with hy|⟨D,hw,hTw,hD,hy⟩
    · exact Complex.ofReal_injective (hx.symm.trans hy)
    · rw [hx] at hw
      exact False.elim (by simpa [S] using hw)
  · rcases hy with hy|⟨D',hw',hTw',hD',hy⟩
    · rw [hy] at hw
      exact False.elim (by simpa [S] using hw)
    · rw [←hx,←hy]
      exact actual_lifted_attachment_on_obstacle_unique A.chart.af D D' hD hD' hTw

/-- The true completed smooth lift of a source path has uniquely
determined real attachment labels on its two ends, whether ideal
or actual inside the ambient covering domain. -/
theorem actual_labelled_mixed_path {U K T:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(hTU:T⊆U)(A:RingCoordinates U K)
    (R:ReflectedOrdinaryEnd A.theta A.P A.h)
    (hRegions:∀z∈T\K,∃D:PhysicalAttachment T K (U\K),z∈D.B)
    {p q:ℂ}(Γ:Path p q)(hp:p∈T)(hq:q∈T)
    (Γd:DifferentiableOn ℝ Γ.extend Ipar)
    (hΓ:∀t∈Ioo (0:I) 1,Γ t∈U\K):
    ∃g:ℝ→ℂ,Continuous g∧DifferentiableOn ℝ g Ipar∧MapsTo g Ipar (S A.h)∧
      (∀t∈Ipar,A.P (g t)=Γ.extend t)∧
      ∃x y:ℝ,MixedContactLabel (T:=T) A R x (g 0)∧
        MixedContactLabel (T:=T) A R y (g 1):=by
  obtain ⟨g,gc,gd,gm,ge,hpK,hpU,hqK,hqU⟩:=
    actual_mixed_completed_strip_lift hU hK A R Γ (hTU hp) (hTU hq) Γd hΓ
  have h0:∃x:ℝ,MixedContactLabel (T:=T) A R x (g 0):=by
    by_cases h:p∈K
    · obtain ⟨x,hx⟩:=hpK h
      exact ⟨x,Or.inl hx⟩
    · obtain ⟨hz,he⟩:=hpU h
      exact actual_physical_contact_label hU hK A R hRegions hz (he.symm ▸ ⟨hp,h⟩)
  have h1:∃y:ℝ,MixedContactLabel (T:=T) A R y (g 1):=by
    by_cases h:q∈K
    · obtain ⟨y,hy⟩:=hqK h
      exact ⟨y,Or.inl hy⟩
    · obtain ⟨hz,he⟩:=hqU h
      exact actual_physical_contact_label hU hK A R hRegions hz (he.symm ▸ ⟨hq,h⟩)
  obtain ⟨x,hx⟩:=h0
  obtain ⟨y,hy⟩:=h1
  exact ⟨g,gc,gd,gm,ge,x,y,hx,hy⟩

end GeneralMultibrot.ActualDLRealAttachment

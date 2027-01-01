/- A contact mark in a smaller actual attached obstacle E has
the SAME real label in a larger obstacle T, at the same lifted
physical point. This is needed for the spiral H4 endpoint:
the actual lifted periodic base approaches the inflated bush E,
not necessarily the fat tree T. -/
module
public import GeneralMultibrot.ActualDLNestedCompletedContact
public import GeneralMultibrot.ActualDLSpiralTranslatedSelection
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1700000
local notation "Ipar" => Ioo (0:ℝ) 1

theorem actual_nested_obstacle_lifted_mark_unique {E T K Y:Set ℂ}{θ P:ℂ→ℂ}{h:ℝ}{N:Filter ℂ}
    (hET:E⊆T)(A:AF Y N P h){R:ReflectedOrdinaryEnd θ P h}
    (D:LiftedAttachment E K Y θ P h R)(D':LiftedAttachment T K Y θ P h R)
    {w:ℂ}(hw:w∈D.region)(hw':w∈D'.region)(hEw:P w∈E\K):
    D.mark=D'.mark:=by
  obtain ⟨hy₁,hL₁⟩:=D.region_project hw
  obtain ⟨hy₂,hL₂⟩:=D'.region_project hw'
  let Z:=connectedComponentIn (E\K) (P w)
  let Z':=connectedComponentIn (T\K) (P w)
  have hTw:P w∈T\K:=⟨hET hEw.1,hEw.2⟩
  obtain ⟨hZB,hpZ⟩:=D.sector.components (P w) ⟨hy₁,hEw⟩
  obtain ⟨hZB',_⟩:=D'.sector.components (P w) ⟨hy₂,hTw⟩
  have hZZ':Z⊆Z':=connectedComponentIn_mono _ (sdiff_subset_sdiff_left hET)
  have hZB'':Z⊆D'.sector.B:=hZZ'.trans hZB'
  have he:D.sector.p=D'.sector.p:=D'.sector.unique _ (closure_mono hZB'' hpZ) D.sector.contact
  have hEq:∀y∈Z,D.L y=D'.L y:=A.uniq isPreconnected_connectedComponentIn
    (D.cont.mono hZB) (D'.cont.mono hZB'')
    (fun y hy=>D.maps (hZB hy)) (fun y hy=>(D.proj _ (hZB hy)).trans (D'.proj _ (hZB'' hy)).symm)
    (mem_connectedComponentIn hEw) (hL₁.trans hL₂.symm)
  haveI hNB:NeBot (𝓝[Z] D.sector.p):=mem_closure_iff_nhdsWithin_neBot.mp hpZ
  have hLim₁:Tendsto D.L (𝓝[Z] D.sector.p) (𝓝 (D.mark:ℂ)):=
    (D.realLimit.mono_left (nhdsWithin_mono _ hZB)).mono_right nhdsWithin_le_nhds
  have hLim₂:Tendsto D'.L (𝓝[Z] D.sector.p) (𝓝 (D'.mark:ℂ)):=by
    rw[he]
    exact (D'.realLimit.mono_left (nhdsWithin_mono _ hZB'')).mono_right nhdsWithin_le_nhds
  have hEqF:D.L=ᶠ[𝓝[Z] D.sector.p]D'.L:=by
    filter_upwards [self_mem_nhdsWithin] with y hy using hEq y hy
  exact Complex.ofReal_injective (tendsto_nhds_unique (hLim₁.congr' hEqF) hLim₂)

theorem actual_nested_mixed_contact_extension {U K E T:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(hET:E⊆T)
    (A:RingCoordinates U K)(RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    (hRegions:∀z∈T\K,∃D:PhysicalAttachment T K (U\K),z∈D.B)
    {x:ℝ}{z:ℂ}(h:MixedContactLabel (T:=E) A RA x z):
    MixedContactLabel (T:=T) A RA x z:=by
  rcases h with he|⟨D,hz,hP,hD,hMark⟩
  · exact Or.inl he
  · have hP':A.P z∈T\K:=⟨hET hP.1,hP.2⟩
    obtain ⟨y,hy⟩:=actual_physical_contact_label hU hK A RA hRegions hz hP'
    rcases hy with he|⟨D',hz',hP'',hD',hMark'⟩
    · have hf:False:=by rw[he] at hz;simpa [S] using hz.1
      exact hf.elim
    · have he:=actual_nested_obstacle_lifted_mark_unique hET A.chart.af D D' hD hD' hP
      exact Or.inr ⟨D',hz',hP'',hD',he.symm.trans hMark⟩

def SpiralCompletedPrefix.enlarge {U K E T:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(hET:E⊆T)
    {A:RingCoordinates U K}{RA:ReflectedOrdinaryEnd A.theta A.P A.h}
    (hRegions:∀z∈T\K,∃D:PhysicalAttachment T K (U\K),z∈D.B)
    {γ:Curve Ipar ℂ}(P:SpiralCompletedPrefix (T:=E) A RA γ):
    SpiralCompletedPrefix (T:=T) A RA γ:=
  { g:=P.g,gc:=P.gc,gd:=P.gd,gm:=P.gm,simple:=P.simple,curve:=P.curve
    Γ:=P.Γ,Γc:=P.Γc,physical:=P.physical,beginPt:=hET P.beginPt,end':=hET P.end'
    x:=P.x,y:=P.y,first:=actual_nested_mixed_contact_extension hU hK hET A RA hRegions P.first
    last:=actual_nested_mixed_contact_extension hU hK hET A RA hRegions P.last }

end GeneralMultibrot.ActualDLRealAttachment

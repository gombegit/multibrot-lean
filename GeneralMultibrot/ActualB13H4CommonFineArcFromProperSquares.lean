/-  One true common fine arc from the already fixed registry
reference and exact proper squares of every measured raw gap.
The actual finite marked low system gives the converse from
proper homotopy to analytic Arc.Eqv; same endpoint labels alone
are never used for class identification. -/
module
public import GeneralMultibrot.ActualPhaseAStarPathClassification
public import GeneralMultibrot.ActualB13H4FineArcFromTwoNamedPinnedEnds
public import GeneralMultibrot.ActualALGlobalGateArcEqv
public import GeneralMultibrot.ActualALWholeArcEqvPin
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalDeckStrip (UniversalEnd)
open GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualALGlobalGateArcEqv
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.ActualPhaseAStarPathClassification
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4200000

theorem actual_H4_common_fine_arc_from_proper_squares
    {ι:Type}{κ Λ:Type*}{Y Y':Set ℂ}{K:ι→Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y N P h)(HL:LowSystem HS)(hY:IsOpen Y)(HT:Sys Y' N' Q k)
    (b:Arc Q k)(e f:ι)(hEf:e≠f){F:ℂ→ℂ}{θe θf:ℂ→ℂ}
    (Ue:UniversalEnd Y (𝓝ˢ (K e)) θe (P e) (h e))
    (Uf:UniversalEnd Y (𝓝ˢ (K f)) θf (P f) (h f))
    (C₁:MarkedCoverIso (P e) (Q b.e) F (h e) (k b.e))
    (C₂:MarkedCoverIso (P f) (Q b.f) F (h f) (k b.f))
    (hFm:MapsTo F Y Y')(hFc:IsCoveringMap hFm.restrict)
    (β:C(I,ℂ))(hβ0:β 0∈K e)(hβ1:β 1∈K f)
    (hβ:∀t∈Ioo (0:I) 1,β t∈Y)
    (ζ:ProperIdealPath (k b.e) 0 (k b.e) univ b.J)
    (hζ:∀t∈Ioo (0:I) 1,F (β t)=Q b.e (ζ.path t))
    (γ:Λ→C(I,ℂ))(hγ0:∀x,γ x 0∈K e)(hγ1:∀x,γ x 1∈K f)
    (hγ:∀x,∀t∈Ioo (0:I) 1,γ x t∈Y)
    (hα:∀x,∃α:ProperIdealPath (k b.e) 0 (k b.e) univ b.J,
      ∀t∈Ioo (0:I) 1,F (γ x t)=Q b.e (α.path t))
    (hSquare:∀x,∃H:I×↥(Ioo (0:ℝ) 1)→Y,IsProperMap H∧
      (∀r:↥(Ioo (0:ℝ) 1),(H (0,r):ℂ)=γ x ⟨r.val,r.property.1.le,r.property.2.le⟩)∧
      ∀r:↥(Ioo (0:ℝ) 1),(H (1,r):ℂ)=β ⟨r.val,r.property.1.le,r.property.2.le⟩):
    ∃a:Arc P h,∃he:a.e=e,∃hf:a.f=f,
      ∃L:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e),
      ∃M:MarkedCoverIso (P a.f) (Q b.f) F (h a.f) (k b.f),
      (∀z∈S (h a.e),b.T (L.T z)=M.T (a.T z))∧
      ∃ζa:ProperIdealPath (h a.e) 0 (h a.e) univ a.J,
      (∀t∈Ioo (0:I) 1,L.T (ζa.path t)=ζ.path t)∧
      (∀t∈Ioo (0:I) 1,P a.e (ζa.path t)=β t)∧
      ∀x,∃αa:ProperIdealPath (h a.e) 0 (h a.e) univ a.J,
        ∀t∈Ioo (0:I) 1,P a.e (αa.path t)=γ x t:=by
  obtain ⟨a,he,hf,L,M,hLM,ζa,hζLift,hζProj⟩:=
    actual_H4_fine_arc_from_two_named_pinned_ends HS HT b e f hEf Ue Uf C₁ C₂ hFm hFc ζ β hβ0 hβ1 hβ hζ
  refine ⟨a,he,hf,L,M,hLM,ζa,hζLift,hζProj,fun x=>?_⟩
  obtain ⟨α,hRet⟩:=hα x
  obtain ⟨ax,hxe,hxf,Lx,Mx,hLMx,αx,hαL,hαP⟩:=
    actual_H4_fine_arc_from_two_named_pinned_ends HS HT b e f hEf Ue Uf C₁ C₂ hFm hFc
      α (γ x) (hγ0 x) (hγ1 x) (hγ x) hRet
  let U:=actual_global_marked_path_of_proper HS ax αx
  let V:=actual_global_marked_path_of_proper HS a ζa
  obtain ⟨H,hH,hH0,hH1⟩:=hSquare x
  have hHom:PHom U.path V.path:=by
    refine ⟨H,hH,fun r=>Subtype.ext ?_,fun r=>Subtype.ext ?_⟩
    · exact (hH0 r).trans (hαP _ r.property).symm
    · exact (hH1 r).trans (hζProj _ r.property).symm
  have hArc:ax.Eqv a:=actual_homotopy_eqv HS HL hY U V hHom
  obtain ⟨αa,hαa⟩:=actual_AL_pin_whole_arc_equiv HS a ax hArc.symm αx
  exact ⟨αa,fun t ht=>(hαa t ht).trans (hαP t ht)⟩

end GeneralMultibrot.ActualNormalizedFilledEnd

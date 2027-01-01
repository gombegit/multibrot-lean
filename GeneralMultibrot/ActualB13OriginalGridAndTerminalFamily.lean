/- ONE original actual QC comparison, chosen for precisely
the complete old ray dictionary and the full finite extra
rank family, provides the actual paired terminal cells and
literal g/h paths. The enlarged finite construction graph
does not subdivide the older terminal cells: those use the
exact old subgraph, which the same Q also carries. The
compact selected source trace is retained for the later
normalized exterior patch and deck correction. -/
module
public import GeneralMultibrot.ActualB13OriginalSelectedGridCmp
public import GeneralMultibrot.ActualB13ActualPairedTerminalFamily
@[expose] public section
noncomputable section
open Set Topology Filter Metric Function Complex
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualAKLSMarkedRayLift GeneralMultibrot.ActualDividingPeriodicPhases
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000
local notation "I₁"=>Icc (0:ℝ) 1

theorem actual_original_grid_and_terminal_family {d N Q₀:ℕ}(hd:2≤d)(hN:0<N)(hQ₀:0<Q₀)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (A:TrackedReturn d hd a N)(B:TrackedReturn d hd b N)
    (Ca:ModelChart A)(Cb:ModelChart B)(Ja Jb:ℂ≃ₜℂ)
    (hJa:∀z,Ja z=Ca.J z)(hJb:∀z,Jb z=Cb.J z)
    {bound:ℕ}{Ba Bb:ℝ}(Ta:Tower hd Ca.a bound Ba)(Tb:Tower hd Cb.a bound Bb)(n:ℕ)
    (hp:Ta.p (n+1)=Tb.p (n+1))
    {ι κ:Type}[Finite ι][Finite κ]
    (Ma:TrueFiniteRelativeMarks A Ca ι)(Mb:TrueFiniteRelativeMarks B Cb κ)
    (hι:Nonempty ι)(hκ:Nonempty κ)(hPh:range Ma.phase=range Mb.phase)
    (hMa:range Ma.qa=⋃x∈marks d Ca.a Ta.p₀ Ta.q Ta.y Ta.X₀ (n+1),phases d hd Ca.a x)
    (hMb:range Mb.qa=⋃x∈marks d Cb.a Tb.p₀ Tb.q Tb.y Tb.X₀ (n+1),phases d hd Cb.a x)
    (hOld:range Ma.phase⊆eventualPhaseSet d 0 Q₀)
    {ιExtra:Type*}[Fintype ιExtra](u:ιExtra→ℂ)(m q:ιExtra→ℕ)(hq:∀i,0<q i)
    (hExtra:∀i,u i∈pulledPhases d (m i) (dividingPhases d hd a (q i)))
    {R:ℝ}(hR:0<R)(hR1:R≤1):
    let M:=Ta.p (n+1)
    ∃Q:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic Q β∧
      (∀θ:ℂ,‖θ‖=1→∀t≥R,Q (rayPt (fun p=>globalChi d hd p.1 p.2) a θ t)=
        rayPt (fun p=>globalChi d hd p.1 p.2) b θ t)∧
      exactRayMark d hd a b (range Ma.phase) Q∧exactRayMark d hd a b (range u) Q∧
      (∀j∈Icc (1:ℕ) M,Q (criticalOrbit d a (N*j))=criticalOrbit d b (N*j))∧
      let F₀:=Ja.symm.trans (Q.trans Jb)
      ∃C D:Fin M→Set ℂ,∃z:Fin M→ℂ,∃Dchart:∀i,DiskCoordinates (D i) (z i),
        (∀i,z i∈D i)∧(∀i,Jb (z i)=criticalOrbit d Cb.a (i.val+1))∧
        (∀i,F₀ '' C i=Jb '' D i)∧
        (∀i,(Jb '' D i)∩finitePostcritical d Cb.a M⊆{Jb (z i)})∧
        ∃g h:ℝ→ℂ,
          LandedPath (horizonPunctures d Ca.a M)ᶜ ((Ta.cell (n+2)).y) (criticalOrbit d Ca.a 1) g∧
          LandedPath (horizonPunctures d Cb.a M)ᶜ ((Tb.cell (n+2)).y) (criticalOrbit d Cb.a 1) h∧
          (∀i:Fin M,MapsTo ((criticalIter d Ca.a)^[i.val]∘g) I₁ (C i))∧
          (∀i:Fin M,MapsTo ((criticalIter d Cb.a)^[i.val]∘h) I₁ (Jb '' D i))∧
          (∀i:Fin M,MapsTo ((criticalIter d Ca.a)^[i.val]∘g) I₁ (towerTerminalCell Ta (n+1) i))∧
          (∀i:Fin M,MapsTo ((criticalIter d Cb.a)^[i.val]∘h) I₁ (towerTerminalCell Tb (n+1) (Fin.cast hp i)))∧
          (∃s>0,s≤1∧(∀i,C i⊆Ja '' {z|greenPotential d a z<s})∧(∀i,D i⊆{z|greenPotential d b z<s}))∧
          ∃Extra:Set ℂ,IsCompact Extra∧∀i:Fin M,((criticalIter d Ca.a)^[i.val]∘g) '' I₁⊆Extra:=by
  intro M
  have hModel:oldPhaseUnion hd Ca.a (marks d Ca.a Ta.p₀ Ta.q Ta.y Ta.X₀ (n+1))⊆range Ma.qa:=by
    rw[hMa];rfl
  obtain ⟨Q,β,hQ,hHigh,hOldRay,hExtraRay,hMark⟩:=actual_original_selected_full_grid_cmp hd hN hQ₀ E hE
    ha hb hCut A Ca Ma hι Ta (n+1) hModel hOld u m q hq hExtra hR
  refine ⟨Q,β,hQ,hHigh,hOldRay,hExtraRay,hMark,?_⟩
  obtain ⟨C,D,z,Dchart,hz,hZ,hCell,hSingle,g,h,hg,hh,hG,hH,hGa,hHb,hLowA,hLowB,hRest⟩:=
    actual_paired_terminal_family_from_original_cells hd hN ha hb A B Ca Cb Ja Jb Q hJa hJb
      Ta Tb n hp Ma Mb hι hκ hPh hMa hMb hMark hR le_rfl hHigh hOldRay
  exact ⟨C,D,z,Dchart,hz,hZ,hCell,hSingle,g,h,hg,hh,hG,hH,hGa,hHb,⟨R,hR,hR1,hLowA,hLowB⟩,hRest⟩

end GeneralMultibrot.ActualNormalizedFilledEnd

/- Finiteness of the genuine orbit puzzle pieces at each fixed depth.
Use finite real samples of the actual pulled phase set and the true
canonical graph component sample theorem; no symbolic puzzle model. -/
module
public import GeneralMultibrot.ActualMultiNonreturnValueBranches
public import GeneralMultibrot.ActualFiniteOrbitPieceFamily
public import GeneralMultibrot.ActualFiniteAngleSamples
public import GeneralMultibrot.ActualNonreturnValueBranches
public import GeneralMultibrot.ActualFinitePuzzleSampleCompleteness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.RepellingAccessibility
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualCommonYoccozItinerary
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualPuzzleHeightIndependence GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualFinitePuzzleSampleCompleteness GeneralMultibrot.ActualNonreturnValueBranches
open GeneralMultibrot.ActualFiniteAngleSamples GeneralMultibrot.ActualCriticalPairPuzzleItinerary
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualRelativeFirstKingdom
open GeneralMultibrot.ActualFiniteOrbitPieceFamily GeneralMultibrot.ActualMultiNonreturnValueBranches
open GeneralMultibrot.ActualMultiStarGeometry GeneralMultibrot.ActualMultiStarEscape
open GeneralMultibrot.ActualDividingPeriodicPhases
namespace GeneralMultibrot.ActualFiniteMultiOrbitPieceFamily
set_option maxHeartbeats 1900000

theorem actual_finite_multiOrbitPiece_family {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c:ℂ}(hc:c∈RepellingInfinite d)
    {R:ℝ}(hR:0<R)(n:ℕ):(range (multiOrbitPiece hd c Q R n)).Finite:=by
  classical
  let Θ:=dividingPhases d hd c Q
  have hΘEv:Θ⊆eventualPhaseSet d 0 Q:=fun _ h=>h.1
  let A:=pulledPhases d n Θ
  have hA:A.Finite:=pulledPhases_finite hd (dividing_finite hd hQ c)
  letI:Fintype A:=hA.fintype
  let k:=Fintype.card A
  let e:A≃Fin k:=Fintype.equivFin A
  let u:Fin k→ℂ:=fun i=>e.symm i
  have hRange:range u=A:=by
    ext v
    constructor
    · rintro ⟨i,rfl⟩;exact (e.symm i).2
    · intro hv
      exact ⟨e ⟨v,hv⟩,by simp [u]⟩
  have hu:∀i,u i∈eventualPhaseSet d n Q:=fun i=>(pulledPhases_eventual hΘEv) ((e.symm i).2)
  have hU:∀i,‖u i‖=1:=fun i=>(hu i).1
  have hL:∀i,∃z:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (u i)) (𝓝[>]0) (𝓝 z):=
    fun i=>pulled_dividing_lands hd hc.1 n ((e.symm i).2)
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let P:ℕ→Set ℂ:=multiOrbitPiece hd c Q R n
  let C:ℕ→Set ℂ:=fun j=>connectedComponentIn (canonicalGraph χ u c)ᶜ (criticalOrbit d c j)
  obtain ⟨B,hB,hSam⟩:=finite_phase_interval_samples hA
  have hCfinite:(range C).Finite:=((hB.image (fun t=>canonicalPiece χ u (phaseAngle t) c))).subset (by
    rintro _ ⟨j,rfl⟩
    have hzK:=criticalOrbit_in_filled_of_connected hd hc.1 j
    have hzOff:=actual_criticalOrbit_off_canonicalGraph hd hQ hc hu j
    obtain ⟨s,hs,hsU,hzS⟩:=actual_canonical_puzzle_component_has_sample hd hQ hc hu hzK hzOff
    have hsA:s∉A:=by rw [←hRange];rintro ⟨i,hi⟩;exact hsU i hi.symm
    obtain ⟨x,hx,y,hy,hArc⟩:=hSam s hs hsA
    have hArc':∀t∈uIcc x y,phaseAngle t∉range u:=by rw [hRange];exact hArc
    have hSame:=actual_canonical_phase_interval_same hd hc.1 u hU hL hArc'
    rw [hx] at hSame
    have hEq:canonicalPiece χ u s c=C j:=connectedComponentIn_eq hzS
    exact ⟨y,hy,hSame.symm.trans hEq⟩)
  have hInc(i j:ℕ):criticalOrbit d c j∈P i↔criticalOrbit d c j∈C i:=by
    simpa only [P,C,multiOrbitPiece,multiPiece,multiRegion,hRange,A,Θ] using actual_critical_piece_region_eq_canonical hd hQ hc hu hL
      (by positivity:0<R/(d:ℝ)^n) i j
  let f:range P→Set ℂ:=fun S=>C (Classical.choose S.2)
  have hFsub:range f⊆range C:=by rintro _ ⟨S,rfl⟩;exact mem_range_self _
  have hFfin:(range f).Finite:=hCfinite.subset hFsub
  have hFi:Injective f:=by
    intro S T hEq
    have hS:P (Classical.choose S.2)=S.val:=Classical.choose_spec S.2
    have hT:P (Classical.choose T.2)=T.val:=Classical.choose_spec T.2
    let i:=Classical.choose S.2
    let j:=Classical.choose T.2
    have hEq':C i=C j:=hEq
    have hj:criticalOrbit d c j∈C j:=mem_connectedComponentIn (actual_criticalOrbit_off_canonicalGraph hd hQ hc hu j)
    have hej:criticalOrbit d c j∈P i:=(hInc i j).2 (hEq'.symm ▸ hj)
    have he:P i=P j:=connectedComponentIn_eq hej
    apply Subtype.ext
    exact hS.symm.trans (he.trans hT)
  haveI:Finite (range f):=hFfin.to_subtype
  let f' : ↥(range P) → ↥(range f) := fun S => ⟨f S,mem_range_self S⟩
  haveI : Finite (range P) := Finite.of_injective f' (fun a b he=>hFi (congrArg Subtype.val he))
  exact finite_coe_iff.mp inferInstance

end GeneralMultibrot.ActualFiniteMultiOrbitPieceFamily

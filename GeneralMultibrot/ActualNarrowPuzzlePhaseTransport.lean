/-
Transport actual canonical narrow critical-orbit membership across
finite-cut indistinguishable repelling-infinite parameters. All
d^n inverse phases of both characteristic endpoints are retained;
the sample selects the marked actual depth-n component.
-/
module
public import GeneralMultibrot.ActualNarrowPuzzleRegion

@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowSampleComponent GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPuzzleHeightIndependence
open GeneralMultibrot.ActualCommonYoccozItinerary GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualCriticalPairPuzzleItinerary GeneralMultibrot.ActualFiniteCutCriticalItinerary
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.RepellingRayGraph
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.RayPullbackLanding
open GeneralMultibrot.ActualEventualLandingMotion
namespace GeneralMultibrot.ActualNarrowPuzzlePhaseTransport
set_option maxHeartbeats 2000000

theorem actual_narrow_sample_off_pulled_phases {d n:ℕ}(hd:2≤d)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)(hAP:(phaseAngle A)^(d^n)=phaseAngle A):
    phaseAngle (narrowAngle d n A B)∉narrowPhases d n A B:=by
  let D:ℝ:=(d:ℝ)^n
  have hD:0<D:=by dsimp [D];positivity
  have hDA:phaseAngle (D*A)=phaseAngle A:=by
    rw [show D=(d^n:ℕ) by simp [D],phaseAngle_pow];exact hAP
  obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 hDA
  have hEq:D*narrowAngle d n A B=(A+B)/2+(j:ℝ):=by
    dsimp [narrowAngle]
    change D*(A+(B-A)/(2*D))=_
    calc
      D*(A+(B-A)/(2*D))=D*A+(B-A)/2:=by rw [mul_add];congr 1;field_simp
      _=(A+B)/2+(j:ℝ):=by rw [hj];ring
  intro h
  have hp:(phaseAngle (narrowAngle d n A B))^(d^n)∈({phaseAngle A,phaseAngle B}:Set ℂ):=h.2
  rw [←phaseAngle_pow,show ((d^n:ℕ):ℝ)=D by simp [D],hEq,phaseAngle_add_int] at hp
  rcases mem_insert_iff.1 hp with h|h
  · exact phaseAngle_ne_of_strict_turn (a:=A) (b:=(A+B)/2) (by linarith) (by linarith) h.symm
  · rw [mem_singleton_iff] at h
    exact phaseAngle_ne_of_strict_turn (a:=(A+B)/2) (b:=B) (by linarith) (by linarith) h

/-- Equality of membership on actual filled points, despite two
different physical equipotential heights and sample heights. -/
theorem actual_narrow_piece_iff_canonical {d n k:ℕ}(hd:2≤d){c:ℂ}
    (hc:c∈multibrotSet d){A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)
    (u:Fin k→ℂ)(hu:range u=narrowPhases d n A B)
    (hL:∀i,∃x:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (u i)) (𝓝[>] 0) (𝓝 x))
    {z:ℂ}(hz:z∈filledJuliaSet d c):
    z∈narrowPuzzle hd c n A B ↔
    z∈canonicalPiece (fun p=>globalChi d hd p.1 p.2) u (phaseAngle (narrowAngle d n A B)) c:=by
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let s:=phaseAngle (narrowAngle d n A B)
  let R:ℝ:=1/(d:ℝ)^n
  have hR:0<R:=by dsimp [R];positivity
  have hR1:R≤1:=by dsimp [R];exact div_le_one_of_le₀ (one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))) (by positivity)
  let x:=rayPt χ c s (R/2)
  let y:=rayPt χ c s (1/2)
  have hS:‖s‖=1:=norm_phaseAngle _
  have hU(i:Fin k):u i∈narrowPhases d n A B:=hu ▸ mem_range_self i
  have hNorm(i:Fin k):‖u i‖=1:=(hU i).1
  have hNe(i:Fin k):s≠u i:=by
    intro he
    apply actual_narrow_sample_off_pulled_phases hd hAB hB1 hAP
    change s∈narrowPhases d n A B
    rw [he];exact hU i
  have hLand(i:Fin k):landingPoint χ c (u i)∈filledJuliaSet d c:=by
    have he:=landing_mem_boundary hd (globalChart d hd) hc (hNorm i) (landingPoint_spec (Classical.choose_spec (hL i)))
    have hh:=frontier_subset_closure he
    rwa [(isClosed_filledJuliaSet hd c).closure_eq] at hh
  have hRayIn(T h:ℝ)(hh:0<h)(hhT:h<T):rayPt χ c s h∈slitRegion hd c u T:=by
    refine ⟨?_,?_,?_⟩
    · rw [ray_green hd (globalChart d hd) hc hS hh];exact hhT
    · intro i he
      exact ray_not_mem_filledJulia hd (globalChart d hd) hc hS hh (he.symm ▸ hLand i)
    · intro i a ha he
      have hPhase:=congrArg (actualExternalPhase hd c) he
      rw [actualExternalPhase_ray hd hc hS hh,actualExternalPhase_ray hd hc (hNorm i) ha] at hPhase
      exact hNe i hPhase
  have hxR:x∈slitRegion hd c u R:=hRayIn R (R/2) (half_pos hR) (half_lt_self hR)
  have hy1:y∈slitRegion hd c u 1:=hRayIn 1 (1/2) (by norm_num) (by norm_num)
  let I:=rayPt χ c s '' Icc (R/2) (1/2)
  have hIc:IsPreconnected I:=isPreconnected_Icc.image _
    ((continuousOn_ray hd (globalChart d hd) hc hS).mono (fun _ h=>(half_pos hR).trans_le h.1))
  have hI:I⊆slitRegion hd c u 1:=by
    rintro _ ⟨r,hr,rfl⟩
    exact hRayIn 1 r ((half_pos hR).trans_le hr.1) (hr.2.trans_lt (by norm_num))
  have hxI:x∈I:=⟨R/2,⟨le_rfl,by linarith⟩,rfl⟩
  have hyI:y∈I:=⟨1/2,⟨by linarith,le_rfl⟩,rfl⟩
  have hyx:y∈connectedComponentIn (slitRegion hd c u 1) x:=hIc.subset_connectedComponentIn hxI hI hyI
  have hxG:greenPotential d c x=R/2:=ray_green hd (globalChart d hd) hc hS (half_pos hR)
  have hzG:greenPotential d c z=0:=greenPotential_zero_of_mem_filled hd hz
  have hComp: z∈connectedComponentIn (slitRegion hd c u R) x ↔
      z∈connectedComponentIn (slitRegion hd c u 1) x:=by
    constructor
    · exact actual_slit_component_transfer_below_half hd hc hNorm hLand one_pos (by rw [hxG];linarith)
        (by rw [hzG];norm_num)
    · exact actual_slit_component_transfer_below_half hd hc hNorm hLand hR (by rw [hxG])
        (by rw [hzG];positivity)
  have hXEq:narrowSample hd c n A B=x:=by
    unfold narrowSample x s R
    rw [physicalStrip_eq_angle_ray];congr 1;field_simp
  have hPuz:puzzleRegion hd c (narrowPhases d n A B) R=slitRegion hd c u R:=by
    rw [←hu];exact puzzleRegion_eq_slit_range hd u hL R
  have hH:=actual_height_graph_component_eq_slit hd hc hNorm one_pos hy1
  rw [heightGraph_one] at hH
  change z∈connectedComponentIn (puzzleRegion hd c (narrowPhases d n A B) R)
    (narrowSample hd c n A B)↔ z∈connectedComponentIn (canonicalGraph χ u c)ᶜ y
  rw [hPuz,hXEq,hH,←connectedComponentIn_eq hyx]
  exact hComp

theorem actual_narrow_critical_orbit_common {d n:ℕ}(hd:2≤d)(hn:0<n)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)(hBP:(phaseAngle B)^(d^n)=phaseAngle B)
    (j:ℕ):
    criticalOrbit d a j∈narrowPuzzle hd a n A B ↔
      criticalOrbit d b j∈narrowPuzzle hd b n A B:=by
  classical
  let P:=narrowPhases d n A B
  have hP:P.Finite:=pulledPhases_finite hd ((finite_singleton (phaseAngle B)).insert (phaseAngle A))
  letI:Fintype P:=hP.fintype
  let k:=Fintype.card P
  let e:P≃Fin k:=Fintype.equivFin P
  let u:Fin k→ℂ:=fun i=>e.symm i
  have hRange:range u=P:=by
    ext v
    constructor
    · rintro ⟨i,rfl⟩;exact (e.symm i).2
    · intro hv;exact ⟨e ⟨v,hv⟩,by simp [u]⟩
  have hQ:({phaseAngle A,phaseAngle B}:Set ℂ)⊆eventualPhaseSet d 0 n:=by
    intro v hv
    rcases mem_insert_iff.1 hv with rfl|hv
    · exact ⟨norm_phaseAngle _,by simpa using hAP⟩
    · rw [mem_singleton_iff.1 hv];exact ⟨norm_phaseAngle _,by simpa using hBP⟩
  have hU(i:Fin k):u i∈eventualPhaseSet d n n:=pulledPhases_eventual hQ (e.symm i).2
  have hInj:Injective u:=Subtype.val_injective.comp e.symm.injective
  have hLa(i:Fin k):∃w:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (u i)) (𝓝[>] 0) (𝓝 w):=
    by
      obtain ⟨Y,_,_,hYL⟩:=exists_actual_eventual_landing_motion hd hn (hU i)
      let aa:motionDomain d hd n n:=⟨a,eventualForbidden_avoids_repelling hd hn ha⟩
      exact ⟨Y aa,hYL aa ha.1⟩
  have hLb(i:Fin k):∃w:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b (u i)) (𝓝[>] 0) (𝓝 w):=
    by
      obtain ⟨Y,_,_,hYL⟩:=exists_actual_eventual_landing_motion hd hn (hU i)
      let bb:motionDomain d hd n n:=⟨b,eventualForbidden_avoids_repelling hd hn hb⟩
      exact ⟨Y bb,hYL bb hb.1⟩
  let s:=phaseAngle (narrowAngle d n A B)
  have hSNe(i:Fin k):s≠u i:=by
    intro he
    apply actual_narrow_sample_off_pulled_phases hd hAB hB1 hAP
    change s∈narrowPhases d n A B
    rw [he];exact (e.symm i).2
  exact (actual_narrow_piece_iff_canonical hd ha.1 hAB hB1 hAP u hRange hLa (criticalOrbit_in_filled_of_connected hd ha.1 j)).trans
    ((actual_critical_piece_position_of_indistinguishable hd hn hU hInj (norm_phaseAngle _) hSNe ha hb hCut).trans
      (actual_narrow_piece_iff_canonical hd hb.1 hAB hB1 hAP u hRange hLb (criticalOrbit_in_filled_of_connected hd hb.1 j)).symm)

end GeneralMultibrot.ActualNarrowPuzzlePhaseTransport

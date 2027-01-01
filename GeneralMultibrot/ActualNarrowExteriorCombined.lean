/- Actual finite-horizon exterior comparison and physical narrow sample transport. -/
module
public import GeneralMultibrot.ActualExteriorCriticalItinerary
public import GeneralMultibrot.ActualFiniteCutExteriorSample
public import GeneralMultibrot.ActualNarrowPuzzlePhaseTransport
@[expose] public section

noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualEventualLandingMotion
open GeneralMultibrot.ActualExteriorCriticalItinerary GeneralMultibrot.ActualFiniteCutExteriorSample
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.PeriodicParameterExclusion GeneralMultibrot.RepellingRayGraph
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualRationalFibers
namespace GeneralMultibrot.ActualFiniteCutExteriorHorizon

theorem actual_eventualForbidden_mono {d m M n:ℕ}(hd:2≤d)(hm:m≤M):
    eventualForbidden d hd m n⊆eventualForbidden d hd M n:=by
  intro c hc
  rcases hc with h|h
  · left
    rcases h with h|h
    · exact Or.inl h
    · right
      obtain ⟨j,hj⟩:=mem_iUnion.1 h
      let j' : Fin (M+1):=⟨j.val,by omega⟩
      exact mem_iUnion.2 ⟨j',hj⟩
  · right
    obtain ⟨u,hu⟩:=mem_iUnion.1 h
    let v:eventualPhaseSet d M n:=⟨u,eventualPhaseSet_of_early_periodicity hm u.2.1 u.2.2⟩
    exact mem_iUnion.2 ⟨v,hu⟩

/-- A single true parameter phase works simultaneously for every
positive critical iterate up to J and every requested test sector. -/
theorem actual_exterior_sample_for_critical_horizon {d m n k J:ℕ}
    (hd:2≤d)(hn:0<n)
    {u:Fin k→ℂ}(hu:∀i,u i∈eventualPhaseSet d m n)(hInj:Injective u)
    {a:ℂ}(ha:a∈multibrotSet d)
    (haOff:a∉eventualForbidden d hd (J+m+n) n):
    ∃ b v:ℂ,b∈connectedComponentIn (eventualForbidden d hd (J+m+n) n)ᶜ a ∧
      ‖v‖=1 ∧ b∈phaseParameters d (fun p=>globalPhi d hd p.1 p.2) v ∧
      ∀ j:ℕ,0<j→j≤J→∀ s:ℂ,‖s‖=1→(∀i,s≠u i)→
        (∀ i,v^(d^(j-1))≠u i) ∧
        (criticalOrbit d a j∈canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s a↔
          rayPt (fun p=>globalChi d hd p.1 p.2) a (v^(d^(j-1))) (1/2)
            ∈canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s a):=by
  obtain ⟨b,v,hb,hv,hPhase⟩:=actual_forbidden_component_meets_phase_parameter hd hn haOff
  refine ⟨b,v,hb,hv,hPhase,?_⟩
  intro j hj hjJ s hs hSu
  have hMon: eventualForbidden d hd (j+m+n) n⊆eventualForbidden d hd (J+m+n) n :=
    actual_eventualForbidden_mono hd (by omega)
  have haU:a∈motionDomain d hd (j+m+n) n:=fun h=>haOff (hMon h)
  have hbU:b∈connectedComponentIn (eventualForbidden d hd (j+m+n) n)ᶜ a:=
    connectedComponentIn_mono _ (compl_subset_compl.2 hMon) hb
  exact actual_critical_piece_of_exterior_comparison hd hn hj hu hInj hs hSu ha haU hbU hv hPhase

end GeneralMultibrot.ActualFiniteCutExteriorHorizon


noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.ActualNarrowPuzzlePhaseTransport GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualNarrowSampleComponent GeneralMultibrot.ActualPuzzleHeightIndependence
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.DynamicalRays GeneralMultibrot.RepellingRayGraph GeneralMultibrot.RayPullbackLanding
open GeneralMultibrot.ActualFiniteCutCriticalItinerary GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualCommonYoccozItinerary GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualEventualLandingMotion
namespace GeneralMultibrot.ActualNarrowHighSampleTransport
set_option maxHeartbeats 2200000

theorem actual_high_sample_iff_narrow_sample {d n k:ℕ}(hd:2≤d){c:ℂ}
    (hc:c∈multibrotSet d){A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)
    (u:Fin k→ℂ)(hu:range u=narrowPhases d n A B)
    (hL:∀i,∃x:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (u i)) (𝓝[>] 0) (𝓝 x))
    {v:ℂ}(hv:‖v‖=1)(hvOff:∀i,v≠u i):
    rayPt (fun p=>globalChi d hd p.1 p.2) c v (1/2)∈
      canonicalPiece (fun p=>globalChi d hd p.1 p.2) u (phaseAngle (narrowAngle d n A B)) c ↔
    rayPt (fun p=>globalChi d hd p.1 p.2) c v ((1/(d:ℝ)^n)/2)∈narrowPuzzle hd c n A B:=by
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let s:=phaseAngle (narrowAngle d n A B)
  let R:ℝ:=1/(d:ℝ)^n
  have hR:0<R:=by dsimp [R];positivity
  have hR1:R≤1:=by dsimp [R];exact div_le_one_of_le₀ (one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))) (by positivity)
  let x:=rayPt χ c s (R/2)
  let y:=rayPt χ c s (1/2)
  let x' := rayPt χ c v (R/2)
  let y' := rayPt χ c v (1/2)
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
  have hRayIn {w:ℂ}(hw:‖w‖=1)(hwOff:∀i,w≠u i)(T h:ℝ)(hh:0<h)(hhT:h<T):
      rayPt χ c w h∈slitRegion hd c u T:=by
    refine ⟨?_,?_,?_⟩
    · rw [ray_green hd (globalChart d hd) hc hw hh];exact hhT
    · intro i he
      exact ray_not_mem_filledJulia hd (globalChart d hd) hc hw hh (he.symm ▸ hLand i)
    · intro i a ha he
      have hPhase:=congrArg (actualExternalPhase hd c) he
      rw [actualExternalPhase_ray hd hc hw hh,actualExternalPhase_ray hd hc (hNorm i) ha] at hPhase
      exact hwOff i hPhase
  have hRayComp {w:ℂ}(hw:‖w‖=1)(hwOff:∀i,w≠u i):
      rayPt χ c w (1/2)∈connectedComponentIn (slitRegion hd c u 1) (rayPt χ c w (R/2)):=by
    let I:=rayPt χ c w '' Icc (R/2) (1/2)
    have hIc:IsPreconnected I:=isPreconnected_Icc.image _
      ((continuousOn_ray hd (globalChart d hd) hc hw).mono (fun _ h=>(half_pos hR).trans_le h.1))
    have hI:I⊆slitRegion hd c u 1:=by
      rintro _ ⟨r,hr,rfl⟩
      exact hRayIn hw hwOff 1 r ((half_pos hR).trans_le hr.1) (hr.2.trans_lt (by norm_num))
    have hxI:rayPt χ c w (R/2)∈I:=⟨R/2,⟨le_rfl,by linarith⟩,rfl⟩
    have hyI:rayPt χ c w (1/2)∈I:=⟨1/2,⟨by linarith,le_rfl⟩,rfl⟩
    exact hIc.subset_connectedComponentIn hxI hI hyI
  have hyx:y∈connectedComponentIn (slitRegion hd c u 1) x:=hRayComp hS hNe
  have hy'x':y'∈connectedComponentIn (slitRegion hd c u 1) x':=hRayComp hv hvOff
  have hxG:greenPotential d c x=R/2:=ray_green hd (globalChart d hd) hc hS (half_pos hR)
  have hx'G:greenPotential d c x'=R/2:=ray_green hd (globalChart d hd) hc hv (half_pos hR)
  have hComp:x'∈connectedComponentIn (slitRegion hd c u R) x↔
      x'∈connectedComponentIn (slitRegion hd c u 1) x:=by
    exact ⟨actual_slit_component_transfer_below_half hd hc hNorm hLand one_pos (by rw [hxG];linarith)
      (by rw [hx'G];linarith),
      actual_slit_component_transfer_below_half hd hc hNorm hLand hR (by rw [hxG]) (by rw [hx'G])⟩
  have hXstart:narrowSample hd c n A B=x:=by
    unfold narrowSample x s R
    rw [physicalStrip_eq_angle_ray];congr 1;field_simp
  have hPuz:puzzleRegion hd c (narrowPhases d n A B) R=slitRegion hd c u R:=by
    rw [←hu];exact puzzleRegion_eq_slit_range hd u hL R
  have hy1:y∈slitRegion hd c u 1:=hRayIn hS hNe 1 (1/2) (by norm_num) (by norm_num)
  have hH:=actual_height_graph_component_eq_slit hd hc hNorm one_pos hy1
  rw [heightGraph_one] at hH
  change y'∈connectedComponentIn (canonicalGraph χ u c)ᶜ y↔
    x'∈connectedComponentIn (puzzleRegion hd c (narrowPhases d n A B) R) (narrowSample hd c n A B)
  rw [hH,←connectedComponentIn_eq hyx,hPuz,hXstart,hComp]
  constructor
  · intro hy'
    rw [connectedComponentIn_eq hy',←connectedComponentIn_eq hy'x']
    exact mem_connectedComponentIn (hRayIn hv hvOff 1 (R/2) (half_pos hR) (by linarith))
  · intro hx'
    rw [connectedComponentIn_eq hx']
    exact hy'x'

end GeneralMultibrot.ActualNarrowHighSampleTransport

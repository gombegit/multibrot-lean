/-
Private general-degree Multibrot. Initial one-star Phase A cell
system from genuine first pure-satellite child phase and complete
raw strip data. All q cells are actual complete components, their
true contact is the common dividing fixed point, and their actual
attachment marking begins injectively at that point.
-/
module
public import GeneralMultibrot.ActualPhaseAOneRefinement
public import GeneralMultibrot.ActualSharedChildGapMark

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualMarkedStripCellRefinement
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualAdjacentStarCellRefinement GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualSatelliteTwoSidedChild GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualRegularAttachmentSides
open GeneralMultibrot.ActualGlobalGateCount GeneralMultibrot.ActualHybridAttachmentInjection
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
noncomputable section
namespace GeneralMultibrot.ActualPhaseABase
set_option maxHeartbeats 2000000

/-- The complete first actual dividing star gives the true initial
finite refinement system, including all global cells and exact one
adjacent center per cell. No global local connectivity is assumed. -/
theorem actual_first_star_cell_system {d q:ℕ} (hd:2≤d) (hq:2≤q) {c b:ℂ}
    (hc:c∈multibrotSet d) (hp:ExactPeriodicPoint d c b 1) (hRep:1<‖cycleMultiplier d c b 1‖)
    {H:ℝ} (hH:0<H) {L R:Fin q→ℝ}
    (hGap:∀j,NextGap (landingAngles d hd c b) (L j) (R j)∧R j<L j+1)
    (hInj:Injective (fun j=>phaseAngle (L j)))
    (hCov:∀θ∈landingAngles d hd c b,∃j,phaseAngle θ=phaseAngle (L j))
    (hPer:(phaseAngle (L ⟨0,by omega⟩))^(d^q)=phaseAngle (L ⟨0,by omega⟩))
    {C W:Fin q→Set ℂ} {m:Fin q→ℕ} {u:Fin q→ℂ} {A B H':Fin q→ℝ}
    (M:∀j,MarkedStrip hd c (m j) (u j) (A j) (B j) (H' j) (C j) (W j))
    (hCglob:∀j,C j⊆filledJuliaSet d c) (hbC:∀j,b∈C j) (hCcon:∀j,IsPreconnected (C j))
    (hCne:∀j,(C j\{b}).Nonempty)
    (hCside:∀j,C j\{b}⊆inside hd c b (L j) (R j))
    (r:Fin q→Fin d) (hReserved:∀j,(M j).x (r j)=b) :
    ∃a:Fin q→ℂ,
    let Ω:=fun j=>cell d hd c {b} H (a j)
    (∀j,Ω j=sectorBelow hd c (L j) (R j) H b)∧
    Pairwise (fun i j=>Disjoint (Ω i) (Ω j))∧
    (⋃j,Ω j)=(truncatedCuts d hd c {b} H)ᶜ∧
    ∀j,TauCeti.IsJordanDomain (Ω j)∧C j⊆closure (Ω j)∧{b}∩C j={b}∧
      b∈frontier (Ω j)∧Nonempty (CellMark (M j) {b} (Ω j))∧Nat.card ↥(({b}:Set ℂ)∩frontier (Ω j))=1 := by
  classical
  let S:=fun j=>sectorBelow hd c (L j) (R j) H b
  have hPunc(j:Fin q):C j\{b}⊆S j:=by
    intro z hz
    exact ⟨hCside j hz,by change greenPotential d c z<H;rw [greenPotential_zero_of_mem_filled hd (hCglob j hz.1)];exact hH⟩
  have hSn(j:Fin q):(S j).Nonempty:=(hCne j).mono (hPunc j)
  choose a ha using hSn
  let Ω:=fun j=>cell d hd c {b} H (a j)
  have hEq(j:Fin q):Ω j=S j:=actual_adjacent_single_star_cell hd hc hH (hGap j).1 (hGap j).2 (ha j)
  have hDis:Pairwise (fun i j=>Disjoint (Ω i) (Ω j)):=by
    intro i j hij
    rw [hEq i,hEq j]
    have hLI:Tendsto (fun t=>physicalStrip hd c (t,L i)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact (hGap i).1.1
    have hRI:Tendsto (fun t=>physicalStrip hd c (t,R i)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact (hGap i).1.2.1
    have hNe:phaseAngle (L i)≠phaseAngle (L j):=fun e=>hij (hInj e)
    have hOther:=other_adjacent_gap_in_opposite_side hd hc (hGap i).1 (hGap i).2 (hGap j).1 (hGap j).2 hNe
    obtain ⟨_,_,hD,_,_,_⟩:=dynamical_ray_pair_two_components hd hc (hGap i).1.2.2.1 (hGap i).2 hLI hRI
    exact hD.mono (fun z hz=>hz.1) (fun z hz=>hOther hz.1)
  have hCovAll:(⋃j,Ω j)=(truncatedCuts d hd c {b} H)ᶜ:=by
    ext z;constructor
    · intro hz;obtain ⟨j,hzj⟩:=mem_iUnion.1 hz
      exact connectedComponentIn_subset _ _ hzj
    · intro hz
      have hzNo:z∉star d hd c b:=fun h=>hz (Or.inl (mem_iUnion₂.2 ⟨b,rfl,h⟩))
      have hzH:greenPotential d c z<H:=lt_of_not_ge (fun h=>hz (Or.inr h))
      let j0:Fin q:=⟨0,by omega⟩
      have hNe:phaseAngle (L j0)≠phaseAngle (R j0):=phaseAngle_ne_of_strict_turn (hGap j0).1.2.2.1 (hGap j0).2
      obtain ⟨P,Q,hPQ,hQ1,hzP⟩:=actual_point_inside_adjacent_star_sector hd (show 0<q by omega) hc hp hRep
        (hGap j0).1.1 (hGap j0).1.2.1 hNe hPer hzNo
      obtain ⟨j,hPhase⟩:=hCov P hPQ.1
      obtain ⟨k,hk⟩:=phaseAngle_eq_iff.mp hPhase
      have hG':NextGap (landingAngles d hd c b) P (R j+k):=by
        rw [hk];exact nextGap_shift (fun x hx l=>landingAngles_add_int hx l) (hGap j).1 k
      have hQ:Q=R j+k:=actual_gap_right_unique hPQ hG'
      have hSide:inside hd c b P Q=inside hd c b (L j) (R j):=by rw [hk,hQ];exact inside_shift hd c b (L j) (R j) k
      change z∈inside hd c b P Q at hzP
      have hzS:z∈S j:=by
        refine ⟨?_,hzH⟩
        change z∈inside hd c b (L j) (R j)
        rwa [←hSide]
      exact mem_iUnion.2 ⟨j,(hEq j).symm ▸ hzS⟩
  refine ⟨a,hEq,hDis,hCovAll,?_⟩
  intro j
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,L j)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact (hGap j).1.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,R j)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact (hGap j).1.2.1
  have hJ:TauCeti.IsJordanDomain (Ω j):=by
    rw [hEq j];exact actual_truncated_sector_jordan_domain hd hc hH (hGap j).1.2.2.1 (hGap j).2 hAL hBL
  have hbCl:b∈closure (S j):=closure_mono (hPunc j) (closure_puncture_of_connected_nontrivial (hCcon j) (hbC j) (hCne j))
  have hCl:C j⊆closure (Ω j):=by
    rw [hEq j]
    intro z hz
    by_cases e:z=b
    · exact e.symm ▸ hbCl
    · exact subset_closure (hPunc j ⟨hz,e⟩)
  have hbF:b∈frontier (Ω j):=by
    rw [hJ.isOpen.frontier_eq]
    refine ⟨hCl (hbC j),?_⟩
    intro h
    have hMark:b∈star d hd c b:=star_center_mem ((full_phases_finite_nonempty hd hc hp hRep).2)
    exact connectedComponentIn_subset _ _ h (Or.inl (mem_iUnion₂.2 ⟨b,rfl,hMark⟩))
  have hContact:({b}:Set ℂ)∩C j={b}:=by rw [inter_eq_left];exact singleton_subset_iff.mpr (hbC j)
  have hCard:Nat.card ↥(({b}:Set ℂ)∩frontier (Ω j))=1:=by
    have hEqS:({b}:Set ℂ)∩frontier (Ω j)={b}:=by rw [inter_eq_left];exact singleton_subset_iff.mpr hbF
    rw [hEqS];simp
  exact ⟨hJ,hCl,hContact,hbF,actual_single_star_cell_mark (M j) (hReserved j),hCard⟩

end GeneralMultibrot.ActualPhaseABase

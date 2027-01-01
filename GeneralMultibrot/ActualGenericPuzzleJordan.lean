/-
The actual finite preperiodic-star puzzle cells admit the same Jordan
crosscut refinement as periodic stars. No periodicity is assumed
at the vertices: finite exact phase sets and lattice gaps suffice.
-/
module
public import GeneralMultibrot.ActualPairedFavoriteNest
public import GeneralMultibrot.ActualStarCrosscutJordan
public import GeneralMultibrot.ActualAdjacentStarCellRefinement
public import GeneralMultibrot.ActualPuzzlePreperiodicStars

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualStarCellIntersection
open GeneralMultibrot.ActualStarCellRefinement GeneralMultibrot.ActualSingleCellRefinement
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualSectorJordanApproach GeneralMultibrot.ActualJordanCrosscutCells
open GeneralMultibrot.PrimitiveExteriorSeparation
open GeneralMultibrot.ActualFixedSectorComplements GeneralMultibrot.ActualCFreeGapPullback
noncomputable section
open GeneralMultibrot.ActualStarCrosscutJordan GeneralMultibrot.ActualAdjacentStarCellRefinement
open GeneralMultibrot.ActualConnectedPieceGap GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualCommonYoccozItinerary
open GeneralMultibrot.ActualPuzzlePreperiodicStars GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.UnboundedEquipotentialRiemann GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.PullbackTailPersistence
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualFiniteLandingPortrait
namespace GeneralMultibrot.ActualGenericPuzzleJordan
set_option maxHeartbeats 6000000

/-- True finite completed-star cuts are closed independently of
whether their actual vertices are periodic or strictly preperiodic. -/
theorem actual_finite_star_cuts_closed {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d)
    {X:Set ℂ} (hX:X.Finite) (hPh:∀x∈X,(phases d hd c x).Finite) (H:ℝ):
    IsClosed (truncatedCuts d hd c X H):=by
  rw [truncatedCuts]
  exact (hX.isClosed_biUnion (fun x hx=>star_isClosed hd hc (hPh x hx))).union (outer_isClosed hd c H)

theorem actual_old_host_pair_inter_preconnected_closed {d:ℕ} (hd:2≤d) {c b a:ℂ}
    (hc:c∈multibrotSet d) {H:ℝ} (hH:0 < H)
    {X:Set ℂ} (hClosed:IsClosed (truncatedCuts d hd c X H))
    (hbX:b∉X) {A B:ℝ} (hAB:A < B) (hB1:B < A+1)
    (hA:A∈landingAngles d hd c b) (hB:B∈landingAngles d hd c b) :
    IsPreconnected (cell d hd c X H a∩inside hd c b A B) := by
  let Ω:=cell d hd c X H a
  let U:=inside hd c b A B
  let S:=truncatedCuts d hd c X H
  let G:=cut hd c b A B
  let T:=G∪outer d c H
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hB
  have hT:IsClosed T:=(actual_closed_pair_line hd hc hAL hBL).1.union (outer_isClosed hd c H)
  have hS:IsClosed S:=hClosed
  have hDis:Disjoint (oldCuts d hd c X) G:=by
    apply disjoint_left.2
    intro z hz hzG
    obtain ⟨x,hx,hzx⟩:=mem_iUnion₂.1 hz
    have hGsub:G⊆star d hd c b:=union_subset (ray_sub_star hd hA) (ray_sub_star hd hB)
    exact disjoint_left.1 (star_disjoint hd hc (show x≠b from fun e=>hbX (e ▸ hx))) hzx (hGsub hzG)
  have hST:S∩T=outer d c H:=by
    change (oldCuts d hd c X∪outer d c H)∩(G∪outer d c H)=outer d c H
    rw [←inter_union_distrib_right,disjoint_iff_inter_eq_empty.1 hDis,empty_union]
  have hΩH:Ω⊆{z|greenPotential d c z < H}:=by
    intro z hz
    change greenPotential d c z < H
    by_contra! h
    exact connectedComponentIn_subset _ _ hz (Or.inr (show z∈outer d c H from h))
  rcases (Ω∩U).eq_empty_or_nonempty with h|⟨z,hz⟩
  · rw [show cell d hd c X H a∩inside hd c b A B=∅ from h]
    exact isPreconnected_empty
  · have hzBelow:z∈sectorBelow hd c A B H b:=⟨hz.2,hΩH hz.1⟩
    have hCompS:Ω=connectedComponentIn Sᶜ z:=connectedComponentIn_eq hz.1
    have hCompT:=actual_pair_component_below hd hc hH hAB hB1 hAL hBL hzBelow
    have hEq:connectedComponentIn (S∪T)ᶜ z=Ω∩U:=by
      ext w
      rw [component_union_iff hS hT (by rw [hST];exact outer_preconnected hd hc hH)
        (by rw [hST];exact outer_unbounded hd hc hH),←hCompS,hCompT]
      change w∈Ω∧w∈U∧greenPotential d c w < H↔w∈Ω∩U
      exact ⟨fun h=>⟨h.1,h.2.1⟩,fun h=>⟨h.1,h.2,hΩH h.1⟩⟩
    change IsPreconnected (Ω∩U)
    rw [←hEq];exact isPreconnected_connectedComponentIn

theorem actual_old_jordan_host_splits_closed {d:ℕ} (hd:2≤d) {c b a:ℂ}
    (hc:c∈multibrotSet d) {H:ℝ} (hH:0 < H)
    {X:Set ℂ} (hClosed:IsClosed (truncatedCuts d hd c X H))
    (hbX:b∉X) (hbΩ:b∈cell d hd c X H a)
    (hJordan:TauCeti.IsJordanDomain (cell d hd c X H a))
    {A B:ℝ} (hAB:A < B) (hB1:B < A+1)
    (hA:A∈landingAngles d hd c b) (hB:B∈landingAngles d hd c b) :
    TauCeti.IsJordanDomain (cell d hd c X H a∩sectorBelow hd c A B H b) ∧
      TauCeti.IsJordanDomain (cell d hd c X H a∩{z|z∈outside hd c b A B∧greenPotential d c z < H}) := by
  let Ω:=cell d hd c X H a
  let U:=inside hd c b A B
  let V:=outside hd c b A B
  let G:=cut hd c b A B
  let p:=physicalStrip hd c (H,A)
  let q:=physicalStrip hd c (H,B)
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hB
  obtain ⟨γ,hγ,hRange⟩:=actual_truncated_pair_path hd hc hH hAB hB1 hAL hBL
  have hΩH:Ω⊆{z|greenPotential d c z < H}:=by
    intro z hz
    change greenPotential d c z < H
    by_contra! h
    exact connectedComponentIn_subset _ _ hz (Or.inr (show z∈outer d c H from h))
  have hPh:(phases d hd c b).Nonempty:=⟨phaseAngle A,⟨norm_phaseAngle _,hA⟩⟩
  have hStar:star d hd c b∩{z|greenPotential d c z < H}⊆Ω:=by
    have e:=new_star_in_its_old_cell hd hc hbX hPh hH
    have he:Ω=cell d hd c X H b:=connectedComponentIn_eq hbΩ
    exact Eq.mpr (congrArg (fun T:Set ℂ=>star d hd c b∩{z|greenPotential d c z < H}⊆T) he) e
  have hAin:completedRay hd c A b '' Ico 0 H⊆Ω:=by
    rintro z ⟨t,ht,rfl⟩
    exact hStar ⟨ray_sub_star hd hA ⟨t,ht.1,rfl⟩,by
      change greenPotential d c (completedRay hd c A b t)<H
      rw [completedRay_green hd hc hAL _ ht.1];exact ht.2⟩
  have hBin:completedRay hd c B b '' Ico 0 H⊆Ω:=by
    rintro z ⟨t,ht,rfl⟩
    exact hStar ⟨ray_sub_star hd hB ⟨t,ht.1,rfl⟩,by
      change greenPotential d c (completedRay hd c B b t)<H
      rw [completedRay_green hd hc hBL _ ht.1];exact ht.2⟩
  have hHp:H∈closure (Ico 0 H):=by rw [closure_Ico hH.ne];exact right_mem_Icc.2 hH.le
  have hpCl:p∈closure Ω:=by
    have e:=closure_mono hAin (image_closure_subset_closure_image (completedRay_continuous hd hc hAL)
      (mem_image_of_mem (completedRay hd c A b) hHp))
    simpa [p,completedRay,extendLanding,hH] using e
  have hqCl:q∈closure Ω:=by
    have e:=closure_mono hBin (image_closure_subset_closure_image (completedRay_continuous hd hc hBL)
      (mem_image_of_mem (completedRay hd c B b) hHp))
    simpa [q,completedRay,extendLanding,hH] using e
  have hpNot:p∉Ω:=fun h=>by
    have e:=hΩH h
    change greenPotential d c (physicalStrip hd c (H,A))<H at e
    rw [physicalStrip_green hd hc hH] at e
    exact (lt_irrefl _) e
  have hqNot:q∉Ω:=fun h=>by
    have e:=hΩH h
    change greenPotential d c (physicalStrip hd c (H,B))<H at e
    rw [physicalStrip_green hd hc hH] at e
    exact (lt_irrefl _) e
  have hpF:p∈frontier Ω:=by rw [hJordan.isOpen.frontier_eq];exact ⟨hpCl,hpNot⟩
  have hqF:q∈frontier Ω:=by rw [hJordan.isOpen.frontier_eq];exact ⟨hqCl,hqNot⟩
  have hpq:p≠q:=by
    intro he
    obtain ⟨_,j,hj⟩:=(physicalStrip_fibers hd hc hH hH).mp he
    exact no_integer_turn hAB hB1 j hj
  have hγCl:range γ⊆closure Ω:=by
    rw [hRange]
    rintro z (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · rcases ht.2.lt_or_eq with h|h
      · exact subset_closure (hAin ⟨t,⟨ht.1,h⟩,rfl⟩)
      · subst t;simpa [p,completedRay,extendLanding,hH] using hpCl
    · rcases ht.2.lt_or_eq with h|h
      · exact subset_closure (hBin ⟨t,⟨ht.1,h⟩,rfl⟩)
      · subst t;simpa [q,completedRay,extendLanding,hH] using hqCl
  have hγF:range γ∩frontier Ω={p,q}:=by
    ext z;constructor
    · rintro ⟨hz,hzF⟩
      rw [hRange] at hz
      rw [hJordan.isOpen.frontier_eq] at hzF
      rcases hz with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
      · rcases ht.2.lt_or_eq with h|h
        · exact (hzF.2 (hAin ⟨t,⟨ht.1,h⟩,rfl⟩)).elim
        · subst t;exact Or.inl (by simp [p,completedRay,extendLanding,hH])
      · rcases ht.2.lt_or_eq with h|h
        · exact (hzF.2 (hBin ⟨t,⟨ht.1,h⟩,rfl⟩)).elim
        · subst t;exact Or.inr (by simp [q,completedRay,extendLanding,hH])
    · intro hz
      rcases mem_insert_iff.1 hz with rfl|h
      · exact ⟨⟨0,γ.source⟩,hpF⟩
      · have e:z=q:=h
        subst z
        exact ⟨⟨1,γ.target⟩,hqF⟩
  obtain ⟨hUo,hVo,hUV,hCover,_,_⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hPart:(Ω∩U)∪(Ω∩V)=Ω\range γ:=by
    rw [←inter_union_distrib_left]
    change Ω∩(U∪V)=_
    change U∪V=Gᶜ at hCover
    rw [hCover]
    ext z;constructor
    · rintro ⟨hz,hzG⟩
      refine ⟨hz,?_⟩
      intro h
      exact hzG (by
        rw [hRange] at h
        rcases h with ⟨t,ht,he⟩|⟨t,ht,he⟩
        · exact Or.inl ⟨t,ht.1,he⟩
        · exact Or.inr ⟨t,ht.1,he⟩)
    · rintro ⟨hz,hzR⟩
      refine ⟨hz,?_⟩
      intro hzG
      have hzg:=hΩH hz
      change greenPotential d c z < H at hzg
      change z∈actualClosedRay hd c A b∪actualClosedRay hd c B b at hzG
      apply hzR
      rw [hRange]
      rcases hzG with ⟨t,ht,he⟩|⟨t,ht,he⟩
      · rw [←he,completedRay_green hd hc hAL _ ht] at hzg
        exact Or.inl ⟨t,⟨ht,hzg.le⟩,he⟩
      · rw [←he,completedRay_green hd hc hBL _ ht] at hzg
        exact Or.inr ⟨t,⟨ht,hzg.le⟩,he⟩
  have hUc:=actual_old_host_pair_inter_preconnected_closed (a:=a) hd hc hH hClosed hbX hAB hB1 hA hB
  have hA1:A+1∈landingAngles d hd c b:=by simpa using landingAngles_add_int hA 1
  have hVc:=actual_old_host_pair_inter_preconnected_closed (a:=a) hd hc hH hClosed hbX hB1 (show A+1 < B+1 by linarith) hB hA1
  rw [show inside hd c b B (A+1)=outside hd c b A B from opposite_sector_eq hd c b A B] at hVc
  have hJ:=jordan_crosscut_two_cells hJordan hpF hqF hpq γ hγ hγCl hγF
    (hJordan.isOpen.inter hUo) (hJordan.isOpen.inter hVo) hUc hVc
    (hUV.mono inter_subset_right inter_subset_right) hPart
  have hEqU:Ω∩U=Ω∩sectorBelow hd c A B H b:=by
    ext z;exact ⟨fun h=>⟨h.1,h.2,hΩH h.1⟩,fun h=>⟨h.1,h.2.1⟩⟩
  have hEqV:Ω∩V=Ω∩{z|z∈outside hd c b A B∧greenPotential d c z < H}:=by
    ext z;exact ⟨fun h=>⟨h.1,h.2,hΩH h.1⟩,fun h=>⟨h.1,h.2.1⟩⟩
  exact ⟨hEqU ▸ hJ.1,hEqV ▸ hJ.2⟩

theorem actual_insert_cell_eq_closed {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {X : Set ℂ} {x : ℂ} (hx : x∉X)
    {H : ℝ} (hH : 0 < H) (hClosed:IsClosed (truncatedCuts d hd c X H))
    (hNewClosed:IsClosed (truncatedCuts d hd c {x} H)) (a : ℂ) :
    cell d hd c (insert x X) H a =
      cell d hd c X H a ∩ cell d hd c {x} H a := by
  let S := truncatedCuts d hd c X H
  let T := truncatedCuts d hd c {x} H
  let O := outer d c H
  have hSingle : oldCuts d hd c {x}=star d hd c x := by simp [oldCuts]
  have hT : T=star d hd c x∪O := by unfold T truncatedCuts;rw [hSingle]
  have hXx : Disjoint (oldCuts d hd c X) (star d hd c x) := by
    apply Set.disjoint_left.2
    intro z hzX hzx
    obtain ⟨y,hy,hzy⟩ := mem_iUnion₂.1 hzX
    exact Set.disjoint_left.1 (star_disjoint hd hc (show y≠x from fun he=>hx (by rwa [←he]))) hzy hzx
  have hI : S∩T=O := by
    rw [hT];change (oldCuts d hd c X∪O)∩(star d hd c x∪O)=O
    rw [←inter_union_distrib_right,disjoint_iff_inter_eq_empty.1 hXx,empty_union]
  have hST : truncatedCuts d hd c (insert x X) H=S∪T := by
    rw [hT]
    ext z
    change (z∈oldCuts d hd c (insert x X)∨z∈O) ↔
      (z∈oldCuts d hd c X∨z∈O)∨z∈star d hd c x∨z∈O
    simp only [oldCuts,mem_iUnion,mem_insert_iff]
    constructor
    · rintro (⟨y,(rfl|hy),hz⟩|h)
      · exact Or.inr (Or.inl hz)
      · exact Or.inl (Or.inl ⟨y,hy,hz⟩)
      · exact Or.inl (Or.inr h)
    · rintro ((⟨y,hy,hz⟩|h)|(hz|h))
      · exact Or.inl ⟨y,Or.inr hy,hz⟩
      · exact Or.inr h
      · exact Or.inl ⟨x,Or.inl rfl,hz⟩
      · exact Or.inr h
  have hSc : IsClosed S := hClosed
  have hTc : IsClosed T := hNewClosed
  ext b
  change b∈connectedComponentIn (truncatedCuts d hd c (insert x X) H)ᶜ a ↔
    b∈connectedComponentIn Sᶜ a ∧ b∈connectedComponentIn Tᶜ a
  rw [hST]
  apply component_union_iff hSc hTc
  · rw [hI];exact outer_preconnected hd hc hH
  · rw [hI];exact outer_unbounded hd hc hH

theorem actual_point_inside_finite_lattice_star_sector {d:ℕ} (hd:2≤d)
    {c b z:ℂ} (hc:c∈multibrotSet d) (hFin:(phases d hd c b).Finite)
    {D:ℝ} (hD:0 < D) (hLat:∀x∈landingAngles d hd c b,∃j:ℤ,x=(j:ℝ)/D)
    {a0 b0:ℝ} (ha0:a0∈landingAngles d hd c b) (hb0:b0∈landingAngles d hd c b)
    (hne:phaseAngle a0≠phaseAngle b0)
    (hz:z∉star d hd c b) :
    ∃ A B:ℝ,NextGap (landingAngles d hd c b) A B ∧ B < A+1 ∧
      z∈connectedComponentIn (actualClosedRay hd c A b∪actualClosedRay hd c B b)ᶜ
        (physicalStrip hd c (1,(A+B)/2)) := by
  let Θ:=landingAngles d hd c b
  let G:=star d hd c b
  let C:=connectedComponentIn Gᶜ z
  have hLine:CutTopology.Line (filledJuliaSet d c) G b:=
    ⟨star_isClosed hd hc hFin,star_filled_inter hd hc ⟨phaseAngle a0,⟨norm_phaseAngle _,ha0⟩⟩⟩
  obtain ⟨w,hw,hwK⟩:=one_point_cut_component_meets_outside (isCompact_filledJuliaSet hd c) hLine hz
  have hwG:0 < greenPotential d c w:=greenPotential_pos_of_not_mem_filled hd hwK
  obtain ⟨v,hv,_,he⟩:=physicalStrip_onto hd hc hwG
  have hvΘ:v.2∉Θ:=by
    intro h
    apply connectedComponentIn_subset _ _ hw
    have he':w=rayPt (chi d hd) c (phaseAngle v.2) v.1:=he.symm.trans (physicalStrip_eq_angle_ray hd c v.2 v.1)
    exact mem_iUnion₂.2 ⟨phaseAngle v.2,⟨norm_phaseAngle _,h⟩,Or.inr ⟨v.1,hv,he'.symm⟩⟩
  obtain ⟨A,B,hAB,hB1,hvθ⟩:=angle_between_consecutive hD hLat
    (fun x hx j=>landingAngles_add_int hx j) ha0 hb0 hne hvΘ
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hAB.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hAB.2.1
  let G':=actualClosedRay hd c A b∪actualClosedRay hd c B b
  let U:=connectedComponentIn G'ᶜ (physicalStrip hd c (1,(A+B)/2))
  obtain ⟨_,_,_,_,hEU,_⟩:=dynamical_ray_pair_two_components hd hc hAB.2.2.1 hB1 hAL hBL
  have hwU:w∈U:=hEU ⟨v,⟨hv,hvθ⟩,he⟩
  have hG':G'⊆G:=union_subset (ray_sub_star hd hAB.1) (ray_sub_star hd hAB.2.1)
  have hCsub:C⊆G'ᶜ:=fun x hx h=>connectedComponentIn_subset _ _ hx (hG' h)
  have hCU:C⊆U:=by
    have h:=isPreconnected_connectedComponentIn.subset_connectedComponentIn hw hCsub
    have e:U=connectedComponentIn G'ᶜ w:=connectedComponentIn_eq hwU
    exact Eq.mpr (congrArg (fun Z:Set ℂ=>C⊆Z) e) h
  exact ⟨A,B,hAB,hB1,hCU (mem_connectedComponentIn hz)⟩




/-- The actual positive equipotential interior is a Jordan domain. -/
theorem actual_green_cap_jordan {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d) {H:ℝ} (hH:0 < H):
    TauCeti.IsJordanDomain {z:ℂ|greenPotential d c z < H}:=by
  obtain ⟨hO,hSC,hB⟩:=actual_green_sublevel_properties hd hc hH
  let C:=globalChart d hd
  let S:=sphere (0:ℂ) (Real.exp H)
  have h0:greenPotential d c 0=0:=greenPotential_zero_of_mem hd hc
  have hR:MapsTo (fun w:ℂ=>(c,w)) S (DynamicalBoettcherGlobal.dynamicalRound d):=by
    intro w hw
    have hN:‖w‖=Real.exp H:=by simpa [S,mem_sphere,dist_zero_right] using hw
    change Real.exp (greenPotential d c 0)<‖w‖
    rw [hN,h0];exact Real.exp_lt_exp.mpr hH
  have hCont:=C.chi_cont.comp (continuous_const.prodMk continuous_id).continuousOn hR
  have hInj:InjOn (fun w:ℂ=>globalChi d hd c w) S:=by
    intro u hu v hv he
    have e:=congrArg (fun z:ℂ=>globalPhi d hd c z) he
    rw [show globalPhi d hd c (globalChi d hd c u)=u from C.phi_chi _ (hR hu),
        show globalPhi d hd c (globalChi d hd c v)=v from C.phi_chi _ (hR hv)] at e
    exact e
  have hEq:{z:ℂ|greenPotential d c z=H}=(fun w:ℂ=>globalChi d hd c w) '' S:=by
    ext z
    constructor
    · intro hz
      change greenPotential d c z=H at hz
      have hzD:(c,z)∈DynamicalBoettcherGlobal.dynamicalDomain d:=by change greenPotential d c 0 < greenPotential d c z;rw [h0,hz];exact hH
      have hw:globalPhi d hd c z∈S:=by
        rw [show S=sphere (0:ℂ) (Real.exp H) from rfl,mem_sphere,dist_zero_right,C.phi_norm _ hzD,hz]
      exact ⟨globalPhi d hd c z,hw,C.chi_phi _ hzD⟩
    · rintro ⟨w,hw,rfl⟩
      have hD:=C.chi_maps _ (hR hw)
      have e:=C.phi_norm _ hD
      rw [C.phi_chi _ (hR hw)] at e
      have hN:‖w‖=Real.exp H:=by simpa [S,mem_sphere,dist_zero_right] using hw
      exact Real.exp_injective (e.symm.trans hN)
  refine ⟨hO,hSC.isPathConnected.isConnected,hB,?_⟩
  rw [actual_green_frontier_level hd hc hH,hEq]
  exact (TauCeti.isJordanCurve_sphere (0:ℂ) (Real.exp_pos H)).image hCont hInj

/-- Finite original full-star data, allowing strict preperiodicity. -/
def FiniteLatticeStar {d:ℕ} (hd:2≤d) (c x:ℂ):Prop:=
  (phases d hd c x).Finite∧
  (∃A∈landingAngles d hd c x,∃B∈landingAngles d hd c x,phaseAngle A≠phaseAngle B)∧
  ∃D>0,∀θ∈landingAngles d hd c x,∃j:ℤ,θ=(j:ℝ)/D

/-- Every actual finite-cut component is Jordan, by genuine finite
one-star insertion and true adjacent-sector crosscuts. -/
theorem actual_finite_star_cells_jordan {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d) {H:ℝ} (hH:0 < H)
    {X:Set ℂ} (hX:X.Finite) (hData:∀x∈X,FiniteLatticeStar hd c x) {a:ℂ}
    (ha:a∉truncatedCuts d hd c X H):
    TauCeti.IsJordanDomain (cell d hd c X H a):=by
  classical
  induction X,hX using Set.Finite.induction_on generalizing a with
  | empty =>
    have hEq:(truncatedCuts d hd c ∅ H)ᶜ={z:ℂ|greenPotential d c z < H}:=by
      ext z;simp [truncatedCuts,oldCuts,outer,not_le]
    have hJ:=actual_green_cap_jordan hd hc hH
    have ha':a∈{z:ℂ|greenPotential d c z < H}:=hEq ▸ ha
    have hCell:cell d hd c ∅ H a={z:ℂ|greenPotential d c z < H}:=by
      rw [cell,hEq]
      exact subset_antisymm (connectedComponentIn_subset _ _) (hJ.isConnected.isPreconnected.subset_connectedComponentIn ha' subset_rfl)
    exact hCell.symm ▸ hJ
  | @insert b X hbX hX ih =>
    have hD:∀x∈X,FiniteLatticeStar hd c x:=fun x hx=>hData x (mem_insert_of_mem b hx)
    obtain ⟨hF,⟨A,hA,B,hB,hAB⟩,D,hD0,hLat⟩:=hData b (mem_insert b X)
    have hClosed:=actual_finite_star_cuts_closed hd hc hX (fun x hx=>(hD x hx).1) H
    have hClosedNew:=actual_finite_star_cuts_closed hd hc (finite_singleton b)
      (fun x hx=>(mem_singleton_iff.1 hx).symm ▸ hF) H
    have haOld:a∉truncatedCuts d hd c X H:=by
      intro hz
      rcases hz with hz|hz
      · obtain ⟨x,hx,hzx⟩:=mem_iUnion₂.1 hz
        exact ha (Or.inl (mem_iUnion₂.2 ⟨x,mem_insert_of_mem b hx,hzx⟩))
      · exact ha (Or.inr hz)
    have haStar:a∉star d hd c b:=fun hz=>ha (Or.inl (mem_iUnion₂.2 ⟨b,mem_insert b X,hz⟩))
    have haLow:greenPotential d c a < H:=lt_of_not_ge (fun h=>ha (Or.inr h))
    let Ω:=cell d hd c X H a
    have hΩJ:TauCeti.IsJordanDomain Ω:=ih hD haOld
    have hCell:=actual_insert_cell_eq_closed hd hc hbX hH hClosed hClosedNew a
    have hNewStar:=new_star_in_its_old_cell hd hc hbX ⟨phaseAngle A,⟨norm_phaseAngle _,hA⟩⟩ hH
    by_cases hbΩ:b∈Ω
    · obtain ⟨P,Q,hPQ,hQ1,haU⟩:=actual_point_inside_finite_lattice_star_sector hd hc hF hD0 hLat hA hB hAB haStar
      have haS:a∈sectorBelow hd c P Q H b:=⟨haU,haLow⟩
      have hS:=actual_adjacent_single_star_cell hd hc hH hPQ hQ1 haS
      rw [hCell,hS]
      exact (actual_old_jordan_host_splits_closed hd hc hH hClosed hbX hbΩ hΩJ hPQ.2.2.1 hQ1 hPQ.1 hPQ.2.1).1
    · have hOldLow:Ω⊆{z:ℂ|greenPotential d c z < H}:=by
        intro z hz
        change greenPotential d c z<H
        exact lt_of_not_ge (fun h=>connectedComponentIn_subset _ _ hz (Or.inr (show z∈outer d c H from h)))
      have hNo:Disjoint Ω (star d hd c b):=by
        apply disjoint_left.2
        intro z hzΩ hzStar
        have hzNew:=hNewStar ⟨hzStar,hOldLow hzΩ⟩
        have e:= (connectedComponentIn_eq hzΩ).trans (connectedComponentIn_eq hzNew).symm
        have hbK:b∈filledJuliaSet d c∩star d hd c b:=by
          rw [star_filled_inter hd hc ⟨phaseAngle A,⟨norm_phaseAngle _,hA⟩⟩]
          exact mem_singleton _
        have hBmem:b∈cell d hd c X H b:=hNewStar ⟨hbK.2,by
          change greenPotential d c b < H
          rw [greenPotential_zero_of_mem_filled hd hbK.1]
          exact hH⟩
        have hBN:b∈Ω:=by
          change b∈connectedComponentIn (truncatedCuts d hd c X H)ᶜ a
          rw [e]
          exact hBmem
        exact hbΩ hBN
      have hSubset:Ω⊆(truncatedCuts d hd c {b} H)ᶜ:=by
        intro z hz he
        rcases he with he|he
        · obtain ⟨x,hx,hez⟩:=mem_iUnion₂.1 he
          exact disjoint_left.1 hNo hz ((mem_singleton_iff.1 hx) ▸ hez)
        · exact not_le_of_gt (show greenPotential d c z<H from hOldLow hz) (show H≤greenPotential d c z from he)
      have hSub:Ω⊆cell d hd c {b} H a:=isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn haOld) hSubset
      rw [hCell,inter_eq_left.mpr hSub]
      exact hΩJ

/-- All genuine finite preperiodic full-star cuts of a dividing
repelling fixed mark have Jordan puzzle components. -/
theorem actual_puzzle_components_jordan {d n:ℕ} (hd:2≤d) {c b a:ℂ}
    (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    (hDiv:∃u∈actualLandedPhases d hd c b,∃v∈actualLandedPhases d hd c b,u≠v)
    {H:ℝ} (hH:0 < H) (ha:a∈puzzleRegion hd c (pulledPhases d n (actualLandedPhases d hd c b)) H):
    TauCeti.IsJordanDomain (connectedComponentIn
      (puzzleRegion hd c (pulledPhases d n (actualLandedPhases d hd c b)) H) a):=by
  let X:={x:ℂ|orbitPoint d c x n=b}
  have hFin:X.Finite:=finite_actual_iterate_fiber hd c b n
  have hBFin:=full_phases_finite_nonempty hd hc.1 hb (hc.2.1 b 1 hb.periodic)
  obtain ⟨r,hr,A,B,hG,hB1,hAP,hAM,hCS⟩:=
    ActualUniqueDividingFixedPoint.actual_repelling_dividing_fixed_characteristic hd hc.1 hb.periodic.2
      (hc.2.1 b 1 hb.periodic) hDiv
  have hPeriod:∀v∈phases d hd c b,v^(d^r)=v:=by
    intro v hv
    exact periodic_anchor_forces_every_landing_phase hd hc.1 hb
      (norm_ne_zero_iff.1 ((zero_lt_one.trans (hc.2.1 b 1 hb.periodic)).ne')) (by omega)
      (norm_phaseAngle _) hv.1 hG.1 hv.2 hAP
  have hData:∀x∈X,FiniteLatticeStar hd c x:=by
    intro x hx
    obtain ⟨e,hE⟩:=actual_preimage_full_phases_equiv hd hc hb.periodic.2 hx
    obtain ⟨hf,hn,_⟩:=actual_preimage_full_phases_finite_card hd hc hb.periodic.2 hx hBFin.1 hBFin.2
    have hAu:phaseAngle A∈phases d hd c b:=⟨norm_phaseAngle _,hG.1⟩
    have hBu:phaseAngle B∈phases d hd c b:=⟨norm_phaseAngle _,hG.2.1⟩
    let u:=e.symm ⟨phaseAngle A,hAu⟩
    let v:=e.symm ⟨phaseAngle B,hBu⟩
    have hNe:(u:ℂ)≠(v:ℂ):=by
      intro h
      have h0:u=v:=Subtype.ext h
      have h1:=congrArg e h0
      rw [show e u=⟨phaseAngle A,hAu⟩ by simp [u],show e v=⟨phaseAngle B,hBu⟩ by simp [v]] at h1
      exact phaseAngle_ne_of_strict_turn hG.2.2.1 hB1 (congrArg Subtype.val h1)
    obtain ⟨A',hA'⟩:=exists_real_angle u.2.1
    obtain ⟨B',hB'⟩:=exists_real_angle v.2.1
    have hAL:A'∈landingAngles d hd c x:=by
      change Tendsto (rayPt _ c (phaseAngle A')) _ _
      rw [hA'];exact u.2.2
    have hBL:B'∈landingAngles d hd c x:=by
      change Tendsto (rayPt _ c (phaseAngle B')) _ _
      rw [hB'];exact v.2.2
    let D:ℝ:=(d:ℝ)^n*((d:ℝ)^r-1)
    have hD:0 < D:=mul_pos (by positivity) (sub_pos.mpr (one_lt_pow₀ (by exact_mod_cast (show 1 < d by omega)) (by omega)))
    refine ⟨hf,⟨A',hAL,B',hBL,by rw [hA',hB'];exact hNe⟩,D,hD,?_⟩
    intro θ hθ
    let w:phases d hd c x:=⟨phaseAngle θ,norm_phaseAngle _,hθ⟩
    have hP:=hPeriod (e w) (e w).2
    rw [hE w] at hP
    have hExp:(phaseAngle θ)^(d^n*d^r)=(phaseAngle θ)^(d^n):=by
      rw [←pow_mul] at hP
      exact hP
    rw [←phaseAngle_pow,←phaseAngle_pow] at hExp
    obtain ⟨j,hj⟩:=phaseAngle_eq_iff.mp hExp
    refine ⟨j,(eq_div_iff hD.ne').2 ?_⟩
    dsimp [D] at *
    push_cast at hj
    linear_combination hj
  have hEq:puzzleRegion hd c (pulledPhases d n (actualLandedPhases d hd c b)) H=(truncatedCuts d hd c X H)ᶜ:=by
    rw [puzzleRegion,actual_pulled_portrait_cut_eq_stars hd hc.1 n,truncatedCuts]
    ext z;simp [outer,not_le,and_comm,X]
  rw [hEq] at ha ⊢
  exact actual_finite_star_cells_jordan hd hc.1 hH hFin hData ha

end GeneralMultibrot.ActualGenericPuzzleJordan

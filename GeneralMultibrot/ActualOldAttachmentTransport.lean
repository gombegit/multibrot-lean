/-
Private general-degree Multibrot.
Exact physical old-attachment assignment and transport under a new
dividing cut. Excluded strip sides cannot hide additional old centers
or lose the attachment-side labels when a new star is inserted.
-/
module
public import GeneralMultibrot.ActualRawStripExactSides
public import GeneralMultibrot.ActualNestedRawStripMarks

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualInverseSectorEveryVertex
open GeneralMultibrot.ActualRawStripExactSides
noncomputable section
namespace GeneralMultibrot.ActualOldAttachmentTransport
set_option maxHeartbeats 1800000

def cut {d:ℕ} (hd:2≤d) (c x:ℂ) (A B:ℝ) : Set ℂ :=
  actualClosedRay hd c A x∪actualClosedRay hd c B x

def inside {d:ℕ} (hd:2≤d) (c x:ℂ) (A B:ℝ) : Set ℂ :=
  connectedComponentIn (cut hd c x A B)ᶜ (physicalStrip hd c (1,(A+B)/2))

def outside {d:ℕ} (hd:2≤d) (c x:ℂ) (A B:ℝ) : Set ℂ :=
  connectedComponentIn (cut hd c x A B)ᶜ (physicalStrip hd c (1,(B+A+1)/2))

/-- Material in an old excluded side is constrained to exactly the
same new-cut side as the old attachment vertex, whenever the new
cut vertex is in the old inward side. -/
theorem excluded_attachment_transport {d:ℕ} (hd:2≤d) {c x y:ℂ}
    (hc:c∈multibrotSet d) {A B P Q:ℝ}
    (hAB:A<B) (hB1:B<A+1) (hPQ:P<Q) (hQ1:Q<P+1)
    (hA:A∈landingAngles d hd c x) (hB:B∈landingAngles d hd c x)
    (hP:P∈landingAngles d hd c y) (hQ:Q∈landingAngles d hd c y)
    (hy:y∈inside hd c x A B) :
    outside hd c x A B ⊆connectedComponentIn (cut hd c y P Q)ᶜ x := by
  let Gx:=cut hd c x A B
  let Gy:=cut hd c y P Q
  let I:=inside hd c x A B
  let E:=outside hd c x A B
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hB
  have hPL:Tendsto (fun t=>physicalStrip hd c (t,P)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hP
  have hQL:Tendsto (fun t=>physicalStrip hd c (t,Q)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hQ
  have hx:x∈Gx:=Or.inl ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
  have hyG:y∈Gy:=Or.inl ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
  have hxy:x≠y:=fun e=>connectedComponentIn_subset _ _ hy (e ▸ hx)
  have hDis:Disjoint Gx Gy:=(star_disjoint hd hc hxy).mono
    (union_subset (ray_sub_star hd hA) (ray_sub_star hd hB))
    (union_subset (ray_sub_star hd hP) (ray_sub_star hd hQ))
  have hGyConn:IsPreconnected Gy:=
    (isPreconnected_Ici.image _ (completedRay_continuous hd hc hPL).continuousOn).union y
      ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
      ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
      (isPreconnected_Ici.image _ (completedRay_continuous hd hc hQL).continuousOn)
  have hGyI:Gy⊆I:=by
    have e:=hGyConn.subset_connectedComponentIn hyG
      (show Gy⊆Gxᶜ from fun z hz hzG=>disjoint_left.1 hDis hzG hz)
    have h:I=connectedComponentIn Gxᶜ y:=connectedComponentIn_eq hy
    exact Eq.mpr (congrArg (fun S:Set ℂ=>Gy⊆S) h) e
  obtain ⟨_,_,hIE,_,_,_⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hxE:x∈closure E:=by
    have hA1:A+1∈landingAngles d hd c x:=by simpa using landingAngles_add_int hA 1
    have e:=pair_landing_in_sector_closure hd hc hB1 (by linarith:A+1<B+1) hB hA1
    have he:actualClosedRay hd c (A+1) x=actualClosedRay hd c A x:=by
      rw [closedRay_phase_eq,closedRay_phase_eq,show phaseAngle (A+1)=phaseAngle A by simpa using phaseAngle_add_int A 1]
    rw [he,union_comm,show (B+(A+1))/2=(B+A+1)/2 by ring] at e
    exact e
  have hEsub:insert x E⊆Gyᶜ:=by
    intro z hz h
    rcases mem_insert_iff.1 hz with rfl|hz
    · exact disjoint_left.1 hDis hx h
    · exact disjoint_left.1 hIE (hGyI h) hz
  have hEcon:IsPreconnected (insert x E):=isPreconnected_connectedComponentIn.subset_closure (subset_insert x E) (by
    intro z hz;rcases mem_insert_iff.1 hz with rfl|hz
    · exact hxE
    · exact subset_closure hz)
  exact (subset_insert x E).trans (hEcon.subset_connectedComponentIn (mem_insert x E) hEsub)

/-- A true old adjacent vertex (except the already marked attachment)
belongs to exactly one true excluded strip side, outside the host
attachment side. This is existence/uniqueness of the label, not yet
injectivity across distinct adjacent vertices. -/
theorem old_adjacent_vertex_unique_excluded_side {d k:ℕ} (hd:2≤d)
    {c b a:ℂ} (hc:c∈multibrotSet d) {H:ℝ} (hH:0<H)
    {X Ω W:Set ℂ} (hXK:X⊆filledJuliaSet d c)
    (hXW:X∩closure W={b}) {x:Fin k→ℂ} {L R:Fin k→ℝ}
    (hB:∀i,L i<R i∧R i<L i+1∧L i∈landingAngles d hd c (x i)∧R i∈landingAngles d hd c (x i))
    (hx:∀i,x i∈closure W)
    (hW:W={z|greenPotential d c z<H}∩⋂ i,inside hd c (x i) (L i) (R i))
    (hDis:Pairwise (fun i j=>Disjoint (outside hd c (x i) (L i) (R i)) (outside hd c (x j) (L j) (R j))))
    {j:Fin k} (hb:x j=b) (hΩ:Ω⊆inside hd c (x j) (L j) (R j))
    {y:ℂ} (hy:y∈X∩closure Ω) (hyb:y≠b) :
    ∃! i:Fin k,i≠j∧y∈outside hd c (x i) (L i) (R i) := by
  have hyK:=hXK hy.1
  have hynW:y∉closure W:=by
    intro h
    have e:y∈X∩closure W:=⟨hy.1,h⟩
    rw [hXW] at e
    exact hyb e
  have hyG:greenPotential d c y=0:=greenPotential_zero_of_mem_filled hd hyK
  have hSome:∃i:Fin k,y∉inside hd c (x i) (L i) (R i):=by
    by_contra! h
    apply hynW
    apply subset_closure
    rw [hW]
    exact ⟨by change greenPotential d c y<H;rw [hyG];exact hH,mem_iInter.2 h⟩
  obtain ⟨i,hi⟩:=hSome
  have hSide(i:Fin k): y∈inside hd c (x i) (L i) (R i) ∨
      y∈outside hd c (x i) (L i) (R i):=by
    obtain ⟨hLR,hR1,hL,hR⟩:=hB i
    have hL':Tendsto (fun t=>physicalStrip hd c (t,L i)) (𝓝[>] 0) (𝓝 (x i)):=by simp only [physicalStrip_eq_angle_ray];exact hL
    have hR':Tendsto (fun t=>physicalStrip hd c (t,R i)) (𝓝[>] 0) (𝓝 (x i)):=by simp only [physicalStrip_eq_angle_ray];exact hR
    have hCut:=actual_closed_pair_line hd hc hL' hR'
    have hyCut:y∉cut hd c (x i) (L i) (R i):=by
      intro h
      have e:y∈filledJuliaSet d c∩cut hd c (x i) (L i) (R i):=⟨hyK,h⟩
      change y∈filledJuliaSet d c∩(actualClosedRay hd c (L i) (x i)∪actualClosedRay hd c (R i) (x i)) at e
      rw [hCut.2] at e
      have he:y=x i:=e
      exact hynW (he.symm ▸ hx i)
    have hCover:inside hd c (x i) (L i) (R i)∪outside hd c (x i) (L i) (R i)=(cut hd c (x i) (L i) (R i))ᶜ:=
      (dynamical_ray_pair_two_components hd hc hLR hR1 hL' hR').2.2.2.1
    have e:y∈inside hd c (x i) (L i) (R i)∪outside hd c (x i) (L i) (R i):=by rw [hCover];exact hyCut
    exact e
  have hiE: y∈outside hd c (x i) (L i) (R i):=(hSide i).resolve_left hi
  have hj: y∈inside hd c (x j) (L j) (R j):=by
    obtain ⟨hLR,hR1,hL,hR⟩:=hB j
    have hL':Tendsto (fun t=>physicalStrip hd c (t,L j)) (𝓝[>] 0) (𝓝 (x j)):=by simp only [physicalStrip_eq_angle_ray];exact hL
    have hR':Tendsto (fun t=>physicalStrip hd c (t,R j)) (𝓝[>] 0) (𝓝 (x j)):=by simp only [physicalStrip_eq_angle_ray];exact hR
    obtain ⟨_,hEo,hIE,_,_,_⟩:=dynamical_ray_pair_two_components hd hc hLR hR1 hL' hR'
    have hyI:=closure_mono hΩ hy.2
    exact (hSide j).resolve_right (fun e=>disjoint_left.1 (hIE.closure_left hEo) hyI e)
  have hij:i≠j:=fun e=>hi (e.symm ▸ hj)
  refine ⟨i,⟨hij,hiE⟩,?_⟩
  intro l hl
  by_contra hNe
  exact disjoint_left.1 (hDis hNe) hl.2 hiE

/-- Inclusion in the same new-cut side as the attachment vertex is
an equivalence, for either actual sector. The proof uses the entire
physical excluded side, not just its intrinsic intersection. -/
theorem old_excluded_point_new_side_iff {d:ℕ} (hd:2≤d)
    {c x y z:ℂ} (hc:c∈multibrotSet d) {A B P Q:ℝ}
    (hAB:A<B) (hB1:B<A+1) (hPQ:P<Q) (hQ1:Q<P+1)
    (hA:A∈landingAngles d hd c x) (hB:B∈landingAngles d hd c x)
    (hP:P∈landingAngles d hd c y) (hQ:Q∈landingAngles d hd c y)
    (hy:y∈inside hd c x A B) (hz:z∈outside hd c x A B) :
    (z∈inside hd c y P Q ↔ x∈inside hd c y P Q)∧
      (z∈outside hd c y P Q ↔ x∈outside hd c y P Q) := by
  have hzC:=excluded_attachment_transport hd hc hAB hB1 hPQ hQ1 hA hB hP hQ hy hz
  have hX: x∉cut hd c y P Q:=by
    intro h
    have he:connectedComponentIn (cut hd c y P Q)ᶜ x=∅:=
      connectedComponentIn_eq_empty (fun e=>e h)
    rw [he] at hzC;exact hzC
  have hEq:connectedComponentIn (cut hd c y P Q)ᶜ x=
      connectedComponentIn (cut hd c y P Q)ᶜ z:=connectedComponentIn_eq hzC
  constructor
  · constructor
    · intro h
      have e:inside hd c y P Q=connectedComponentIn (cut hd c y P Q)ᶜ z:=connectedComponentIn_eq h
      rw [e,←hEq];exact mem_connectedComponentIn hX
    · intro h
      have e:inside hd c y P Q=connectedComponentIn (cut hd c y P Q)ᶜ x:=connectedComponentIn_eq h
      rwa [e]
  · constructor
    · intro h
      have e:outside hd c y P Q=connectedComponentIn (cut hd c y P Q)ᶜ z:=connectedComponentIn_eq h
      rw [e,←hEq];exact mem_connectedComponentIn hX
    · intro h
      have e:outside hd c y P Q=connectedComponentIn (cut hd c y P Q)ᶜ x:=connectedComponentIn_eq h
      rwa [e]

end GeneralMultibrot.ActualOldAttachmentTransport

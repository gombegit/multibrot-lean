/-
Private general-degree Multibrot.
Correct nesting of the true characteristic sectors, exclusion of
old periodic vertices from EVERY intermediate raw strip, and absence
of additional incident rays entering a strip. This deliberately does
not invoke a survivor identity at intermediate residues.
-/
module
public import GeneralMultibrot.ActualRawBoundaryPairs
public import GeneralMultibrot.ActualExcludedStripSides
public import GeneralMultibrot.ActualCharacteristicSectorCore
public import GeneralMultibrot.ActualCoLandingPeriod

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualMarkedRayCuts GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualRawBoundaryPairs
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualOldGateArc
open GeneralMultibrot.ActualSectorJordanApproach GeneralMultibrot.ActualInverseSectorEveryVertex
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLandingPhasePeriod
noncomputable section
namespace GeneralMultibrot.ActualNestedRawStripMarks
set_option maxHeartbeats 1800000

/-- Genuine two-cut nesting. New vertex lies inside the old sector,
while old vertex is outside the new sector. The two pairs then cannot
cross, and the whole actual new sector is contained in the old. -/
theorem actual_nested_characteristic_sectors {d:ℕ} (hd:2≤d) {c x y:ℂ}
    (hc:c∈multibrotSet d) {A B P Q:ℝ}
    (hAB:A<B) (hB1:B<A+1) (hPQ:P<Q) (hQ1:Q<P+1)
    (hA:A∈landingAngles d hd c x) (hB:B∈landingAngles d hd c x)
    (hP:P∈landingAngles d hd c y) (hQ:Q∈landingAngles d hd c y)
    (hy:y∈connectedComponentIn (actualClosedRay hd c A x∪actualClosedRay hd c B x)ᶜ
      (physicalStrip hd c (1,(A+B)/2)))
    (hx:x∉connectedComponentIn (actualClosedRay hd c P y∪actualClosedRay hd c Q y)ᶜ
      (physicalStrip hd c (1,(P+Q)/2))) :
    connectedComponentIn (actualClosedRay hd c P y∪actualClosedRay hd c Q y)ᶜ
      (physicalStrip hd c (1,(P+Q)/2))⊆
    connectedComponentIn (actualClosedRay hd c A x∪actualClosedRay hd c B x)ᶜ
      (physicalStrip hd c (1,(A+B)/2)) := by
  let Gx:=actualClosedRay hd c A x∪actualClosedRay hd c B x
  let Gy:=actualClosedRay hd c P y∪actualClosedRay hd c Q y
  let U:=connectedComponentIn Gxᶜ (physicalStrip hd c (1,(A+B)/2))
  let W:=connectedComponentIn Gxᶜ (physicalStrip hd c (1,(B+A+1)/2))
  let S:=connectedComponentIn Gyᶜ (physicalStrip hd c (1,(P+Q)/2))
  let T:=connectedComponentIn Gyᶜ (physicalStrip hd c (1,(Q+P+1)/2))
  have hA':Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hB':Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hB
  have hP':Tendsto (fun t=>physicalStrip hd c (t,P)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hP
  have hQ':Tendsto (fun t=>physicalStrip hd c (t,Q)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hQ
  obtain ⟨hUo,hWo,hUW,hCoverX,_,_⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hA' hB'
  obtain ⟨hSo,hTo,hST,hCoverY,_,_⟩:=dynamical_ray_pair_two_components hd hc hPQ hQ1 hP' hQ'
  have hxG:x∈Gx:=Or.inl ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
  have hyG:y∈Gy:=Or.inl ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
  have hxy:x≠y:=fun he=>connectedComponentIn_subset _ _ hy (he ▸ hxG)
  have hDis:Disjoint Gx Gy:=(star_disjoint hd hc hxy).mono
    (union_subset (ray_sub_star hd hA) (ray_sub_star hd hB))
    (union_subset (ray_sub_star hd hP) (ray_sub_star hd hQ))
  have hGcon (a b:ℝ) {z:ℂ} (ha:Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>] 0) (𝓝 z))
      (hb:Tendsto (fun t=>physicalStrip hd c (t,b)) (𝓝[>] 0) (𝓝 z)):
      IsPreconnected (actualClosedRay hd c a z∪actualClosedRay hd c b z):=
    (isPreconnected_Ici.image _ (completedRay_continuous hd hc ha).continuousOn).union z
      ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
      ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
      (isPreconnected_Ici.image _ (completedRay_continuous hd hc hb).continuousOn)
  have hGyU:Gy⊆U:=by
    have he:=(hGcon P Q hP' hQ').subset_connectedComponentIn hyG
      (show Gy⊆Gxᶜ from fun z hz hzG=>disjoint_left.1 hDis hzG hz)
    have e:U=connectedComponentIn Gxᶜ y:=connectedComponentIn_eq hy
    exact Eq.mpr (congrArg (fun B:Set ℂ=>Gy⊆B) e) he
  have hxT:x∈T:=by
    have hh:x∈S∪T:=by change S∪T=Gyᶜ at hCoverY;rw [hCoverY];exact fun e=>disjoint_left.1 hDis hxG e
    exact hh.resolve_left hx
  have hGxT:Gx⊆T:=by
    have he:=(hGcon A B hA' hB').subset_connectedComponentIn hxG
      (show Gx⊆Gyᶜ from fun z hz hzG=>disjoint_left.1 hDis hz hzG)
    have e:T=connectedComponentIn Gyᶜ x:=connectedComponentIn_eq hxT
    exact Eq.mpr (congrArg (fun B:Set ℂ=>Gx⊆B) e) he
  have hxW:x∈closure W:=by
    have hA1:A+1∈landingAngles d hd c x:=by simpa using landingAngles_add_int hA 1
    have e:=pair_landing_in_sector_closure hd hc hB1 (by linarith: A+1<B+1) hB hA1
    have hAeq:actualClosedRay hd c (A+1) x=actualClosedRay hd c A x:=by
      rw [closedRay_phase_eq,closedRay_phase_eq,show phaseAngle (A+1)=phaseAngle A by simpa using phaseAngle_add_int A 1]
    rw [hAeq,union_comm,show (B+(A+1))/2=(B+A+1)/2 by ring] at e
    exact e
  intro z hz
  by_contra hzU
  have hzGx:z∉Gx:=fun h=>disjoint_left.1 hST hz (hGxT h)
  have hzW:z∈W:=by
    have hh:z∈U∪W:=by change U∪W=Gxᶜ at hCoverX;rw [hCoverX];exact hzGx
    exact hh.resolve_left hzU
  have hWsub:W⊆Gyᶜ:=fun z hz hzG=>disjoint_left.1 hUW (hGyU hzG) hz
  have hWS:W⊆S:=by
    have e:=isPreconnected_connectedComponentIn.subset_connectedComponentIn hzW hWsub
    have e':S=connectedComponentIn Gyᶜ z:=connectedComponentIn_eq hz
    exact Eq.mpr (congrArg (fun B:Set ℂ=>W⊆B) e') e
  exact disjoint_left.1 (hST.closure_left hTo) (closure_mono hWS hxW) hxT

/-- Every old dividing vertex is excluded from the open intermediate
strip whenever the true target characteristic sector excludes the
whole old orbit system. The unique selected old vertex on its closure
is determined by actual injectivity of the return on that system. -/
theorem actual_intermediate_strip_old_vertices {d n:ℕ} (hd:2≤d) {c q a b:ℂ}
    (hc:c∈multibrotSet d) {A B H:ℝ} (hH:0<H)
    (hAB:A<B) (hB1:B<A+1)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 q))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 q))
    {X:Set ℂ} (hXK:X⊆filledJuliaSet d c)
    (hXmap:MapsTo ((criticalIter d c)^[n]) X X)
    (hXi:InjOn ((criticalIter d c)^[n]) X)
    (hOutside:Disjoint X (sectorBelow hd c A B H q))
    (hbX:b∈X)
    (hbW:b∈closure (connectedComponentIn (((criticalIter d c)^[n])⁻¹'
      (sectorBelow hd c A B H q)) a))
    (hbF:(criticalIter d c)^[n] b=q) :
    let W:=connectedComponentIn (((criticalIter d c)^[n])⁻¹' (sectorBelow hd c A B H q)) a
    Disjoint X W ∧ X∩closure W={b} := by
  dsimp only
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let V:=sectorBelow hd c A B H q
  let W:=connectedComponentIn (F⁻¹' V) a
  have hMap:MapsTo F W V:=connectedComponentIn_subset _ _
  have hCl:MapsTo F (closure W) (closure V):=hMap.closure (return_continuous d c n)
  have hVo:IsOpen V:=(actual_truncated_sector_jordan_domain hd hc hH hAB hB1 hA hB).isOpen
  have hDis:Disjoint X W:=disjoint_left.2 fun z hz hzW=>disjoint_left.1 hOutside (hXmap hz) (hMap hzW)
  refine ⟨hDis,?_⟩
  ext z;constructor
  · rintro ⟨hzX,hzW⟩
    have hzF:F z∈frontier V:=by
      rw [hVo.frontier_eq]
      exact ⟨hCl hzW,fun e=>disjoint_left.1 hOutside (hXmap hzX) e⟩
    have hzG:greenPotential d c (F z)=0:=greenPotential_zero_of_mem_filled hd (hXK (hXmap hzX))
    change F z∈frontier (_∩{z:ℂ|greenPotential d c z<H}) at hzF
    rw [actual_truncated_sector_frontier_eq hd hc hH hAB hB1 hA hB,
      capJordan_eq_three_arcs hd c (q:=q) hH hAB] at hzF
    have hzq:F z=q:=by
      rcases hzF with (⟨t,ht,he⟩|⟨⟨t,θ⟩,⟨ht,hθ⟩,he⟩)|⟨t,ht,he⟩
      · have e:=completedRay_green hd hc hA t ht.1
        rw [←he] at hzG
        rw [e] at hzG
        subst t
        simpa [completedRay,extendLanding] using he.symm
      · change t=H at ht
        subst t
        rw [←he,physicalStrip_green hd hc (q:=(H,θ)) hH] at hzG
        exact (hH.ne' hzG).elim
      · have e:=completedRay_green hd hc hB t ht.1
        rw [←he,e] at hzG
        subst t
        simpa [completedRay,extendLanding] using he.symm
    exact hXi hzX hbX (hzq.trans hbF.symm)
  · intro hz
    have e:z=b := hz
    subst z
    exact ⟨hbX,hbW⟩

/-- No other actual ray at any regular boundary prevertex enters the
open raw strip: its image would be a ray at the target mark strictly
inside the actual consecutive characteristic sector. -/
theorem all_incident_rays_avoid_raw_strip {d n:ℕ} (hd:2≤d) {c q a x:ℂ}
    (hc:c∈multibrotSet d) {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hA:A∈landingAngles d hd c q) (hB:B∈landingAngles d hd c q)
    (hGap:∀ θ∈landingAngles d hd c q,θ∉Ioo A B)
    (hx:(criticalIter d c)^[n] x=q) {θ:ℝ} (hθ:θ∈landingAngles d hd c x) (H:ℝ) :
    Disjoint (actualClosedRay hd c θ x)
      (connectedComponentIn (((criticalIter d c)^[n])⁻¹' (sectorBelow hd c A B H q)) a) := by
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let V:=sectorBelow hd c A B H q
  let W:=connectedComponentIn (F⁻¹' V) a
  let u:=phaseAngle θ
  let v:=u^(d^n)
  have hv:‖v‖=1:=by simp [v,u,norm_phaseAngle]
  obtain ⟨ψ,hψ⟩:=exists_real_angle hv
  have hL:Tendsto (rayPt (ActualRawBoundaryPairs.χ d hd) c v) (𝓝[>] 0) (𝓝 q):=by
    have e:=image_ray_lands hd (globalChart d hd) hc (norm_phaseAngle θ) n hθ
    simpa only [orbitPoint,hx,v,u] using e
  have hψL:ψ∈landingAngles d hd c q:=by change Tendsto (rayPt _ c (phaseAngle ψ)) _ _;rw [hψ];exact hL
  have hDis:=ray_outside_sector_of_angle_exclusion hd hc hAB hB1 hA hB hψL
    (fun j=>hGap (ψ+j) (landingAngles_add_int hψL j))
  refine disjoint_left.2 ?_
  intro z hz hzW
  have hWmap:W⊆F⁻¹' V:=connectedComponentIn_subset _ _
  have hF:F z∈V:=hWmap hzW
  refine disjoint_left.1 hDis ?_ hF.1
  rw [closedRay_phase_eq,hψ]
  rw [closedRay_phase_eq] at hz
  rcases hz with he|⟨t,ht,rfl⟩
  · exact Or.inl ((congrArg F he).trans hx)
  · exact Or.inr ⟨(d:ℝ)^n*t,mul_pos (by positivity) ht,
      (map_iterate_ray hd (globalChart d hd) hc (norm_phaseAngle θ) ht n).symm⟩

end GeneralMultibrot.ActualNestedRawStripMarks

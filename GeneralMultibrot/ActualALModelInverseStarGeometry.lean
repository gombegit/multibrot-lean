/- Reconstructed actual S2 inverse-star geometry. The model is the
same physical normalized polynomial, its actual Phase A cut-cell disks,
and the entire global iterate preimage, not an independent finite graph.
Fresh integrated verification pending. -/
module
public import GeneralMultibrot.ActualDLReferenceWholePhaseSaturation
public import GeneralMultibrot.ActualPhaseAStarPathClassification
public import GeneralMultibrot.ActualStarArmCapGerm
public import GeneralMultibrot.ActualFineStarCoverSheets
public import GeneralMultibrot.ActualReturnDiskNormalForm
public import GeneralMultibrot.ActualSelectedDiskCapture
public import GeneralMultibrot.UnboundedEquipotentialRiemann
public import GeneralMultibrot.ActualCoLandingPeriod
public import GeneralMultibrot.ActualDynamicalRayOrder
public import GeneralMultibrot.ActualRayReturnOrder
public import GeneralMultibrot.ActualOrbitPortraitUnlink
public import GeneralMultibrot.ActualOldCriticalGate
public import GeneralMultibrot.ActualPhaseAOrbitCellIncidence

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAStarDiskSetup
open GeneralMultibrot.ActualPhaseAStarPathClassification GeneralMultibrot.ActualStarArmCapGerm
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualSingleCellRefinement GeneralMultibrot.ActualRawStripNesting
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualFineStarCoverSheets
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualSelectedDiskCapture
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.UnboundedEquipotentialRiemann
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualCutCellSetup
open GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualPhaseAOrbitCellIncidence
noncomputable section
namespace GeneralMultibrot.ActualALModelInverseStarGeometry
set_option maxHeartbeats 3500000

/-- A genuine landed star maps to the star at the actual iterated
vertex, even when the vertex is not periodic. -/
theorem actual_model_iterate_star_maps {d t:ℕ}(hd:2≤d){a v:ℂ}
    (ha:a∈multibrotSet d):
    MapsTo ((criticalIter d a)^[t]) (star d hd a v)
      (star d hd a ((criticalIter d a)^[t] v)):=by
  intro z hz
  obtain ⟨u,hu,hR⟩:=mem_iUnion₂.1 hz
  obtain ⟨A,hA⟩:=exists_real_angle hu.1
  have hLand:A∈landingAngles d hd a v:=by
    change Tendsto (rayPt (chi d hd) a (phaseAngle A)) _ _
    rw[hA];exact hu.2
  have hzR:z∈actualClosedRay hd a A v:=by rw[closedRay_phase_eq,hA];exact hR
  exact ray_sub_star hd (actual_ray_shift_lands (k:=t) hd ha hLand)
    (actual_completed_ray_maps (k:=t) (b:=v) hd ha A hzR)

/-- Every component of the actual global iterate preimage of a
simply connected regular model disk contains only one inverse of its
specified mark. Derive this from the actual polynomial covering and
actual Riemann chart, not symbolic enumeration of sheets. -/
theorem actual_model_inverse_component_one_mark {d t:ℕ}(hd:2≤d)(a:ℂ)
    {D:Set ℂ}(hDo:IsOpen D)(hDs:IsSimplyConnected D)(hDb:IsBounded D)
    (hCV:D⊆(criticalValueSet d a t)ᶜ){v w:ℂ}
    (hv:((criticalIter d a)^[t]) v∈D)
    (hw:w∈connectedComponentIn (((criticalIter d a)^[t])⁻¹'D) v)
    (he:((criticalIter d a)^[t]) w=((criticalIter d a)^[t]) v):w=v:=by
  classical
  let F:=((criticalIter d a)^[t])
  let X:=F⁻¹'D
  have hX:IsOpen X:=hDo.preimage (iterate_holo d a t).continuous
  have hm:MapsTo F X D:=fun _ hx=>hx
  have hC:IsCoveringMap hm.restrict:=
    ((iterate_isCoveringMapOn hd a t).mono hCV).isCoveringMap_restrictPreimage
  obtain ⟨C⟩:=actual_disk_coordinates hDo hDs hDb hv
  let A:=ball (0:ℂ) 1
  have hFin:{x:ℂ|x∈X∧F x=C.φ 0}.Finite:=
    (actual_iterate_fiber_finite hd a (C.φ 0) t).subset (fun _ hx=>hx.2)
  obtain ⟨L,hL,hComp,hCensus⟩:=actual_complete_marked_star_sheets
    (A:=A) (X:=X) (Y:=D) (G:=F) (q:=C.φ) isOpen_ball (convex_ball _ _)
    hX (iterate_holo d a t).differentiableOn
    (fun z hz=>iterate_deriv_ne_zero hd a t (hCV hz)) hm hC
    C.φd C.φb.mapsTo C.φb.injOn (mem_ball_self one_pos) hFin rfl
  have hEq:X∩F⁻¹'(C.φ '' A)=X:=by
    rw[C.φb.image_eq,inter_self]
  have hvX:v∈X:=hv
  obtain ⟨j,hj,_⟩:=hCensus v (hEq.symm ▸ hvX)
  have hMark:F v=C.φ 0:=C.φ0.symm
  have ev:v=L j 0:=(hComp j).2 v hj hMark
  have hwJ:w∈L j '' A:=by
    rw[(hComp j).1,hEq,←ev]
    exact hw
  exact ((hComp j).2 w hwJ (he.trans hMark)).trans ev.symm

/-- Actual truncated ray-star of any inverse vertex lies in the
unique genuine inverse component of its marked target disk. -/
theorem actual_model_inverse_star_below {d t:ℕ}(hd:2≤d){a v:ℂ}
    (ha:a∈multibrotSet d){H:ℝ}(hH:0<H){D:Set ℂ}
    (hLow:star d hd a ((criticalIter d a)^[t] v)∩{z|greenPotential d a z<H}⊆D)
    (hPh:(phases d hd a v).Nonempty):
    star d hd a v∩{z|greenPotential d a z<H/(d:ℝ)^t}⊆
      connectedComponentIn (((criticalIter d a)^[t])⁻¹'D) v:=by
  let F:=((criticalIter d a)^[t])
  let W:=star d hd a v∩{z|greenPotential d a z<H/(d:ℝ)^t}
  have hK:v∈filledJuliaSet d a:=by
    obtain ⟨u,hu⟩:=hPh
    exact (isClosed_filledJuliaSet hd a).frontier_subset
      (landing_mem_boundary hd (globalChart d hd) ha hu.1 hu.2)
  have hk:0<(d:ℝ)^t:=by positivity
  have hv: v∈W:=⟨star_center_mem hPh,by
    change greenPotential d a v<H/(d:ℝ)^t
    rw[greenPotential_zero_of_mem_filled hd hK];exact div_pos hH hk⟩
  have hW:W⊆F⁻¹'D:=by
    intro z hz
    apply hLow
    refine ⟨actual_model_iterate_star_maps (t:=t) hd ha hz.1,?_⟩
    change greenPotential d a (F z)<H
    rw[show F=(criticalIter d a)^[t] from rfl,greenPotential_iterate d hd,mul_comm]
    exact (lt_div_iff₀ hk).mp hz.2
  exact (star_below_preconnected hd ha (div_pos hH hk)).subset_connectedComponentIn hv hW

/-- The star domains used here are the literal actual Phase A disks.
Their low/high cut and global critical-value avoidance are consequences
of the same actual flowers, cut-cell geometry, and positive orbit. -/
theorem actual_AL_stage_star_domains {d p q:ℕ}(hd:2≤d)(hq:2≤q){a y:ℂ}
    (ha:a∈RepellingInfinite d)(hy:ExactPeriodicPoint d a y p){H:ℝ}(hH:0<H){X:Set ℂ}
    (Lold:LittleReturn d a p)(Lnew:LittleReturn d a (p*q))
    (O:ReturnGeom Lold)(G:ReturnGeom Lnew)
    (S:CellSystem hd a H Lold X)
    (N:CellSystem hd a H Lnew (X∪range (fun i:Fin p=>(criticalIter d a)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)
    (B:∀i:Fin p,CutCell hd a X (cell d hd a X H (S.sample i)) (actualFlower Lnew i) H)(t:ℕ):
    let D:=actualStarDisk S B
    (∀x:↥X,IsOpen (D x)∧IsSimplyConnected (D x)∧IsBounded (D x)∧
      x.1∈D x∧D x⊆(criticalValueSet d a t)ᶜ∧
      star d hd a x.1∩{z|greenPotential d a z<H}⊆D x∧
      D x⊆{z|greenPotential d a z<H})∧Pairwise (fun x y=>Disjoint (D x) (D y)):=by
  intro D
  have hState:=actual_state_star_disks hd hq ha hy hH Lold Lnew O G S N hSub B
  have hMiss:Disjoint (oldCuts d hd a X) (bodies (Lnew:=Lnew) S B):=
    (actual_old_stars_miss_bodies hd hq ha hy hH Lold Lnew O G S N hSub B).2
  refine ⟨?_,hState.2.2.2.1⟩
  intro x
  have hDisk:D x=connectedComponentIn (obstacle (Lnew:=Lnew) S B)ᶜ x.1:=(hState.2.2.1 x).1
  have hHigh:D x⊆{z|greenPotential d a z<H}:=by
    intro z hz
    have hNo:z∉obstacle (Lnew:=Lnew) S B:=
      connectedComponentIn_subset (obstacle (Lnew:=Lnew) S B)ᶜ x.1 (hDisk ▸ hz)
    change greenPotential d a z<H
    exact lt_of_not_ge (fun h=>hNo (Or.inl (Or.inl (show H≤greenPotential d a z from h))))
  have hLow:star d hd a x.1∩{z|greenPotential d a z<H}⊆D x:=by
    rw[hDisk]
    exact actual_old_star_below_disk S B hMiss x hDisk
  obtain ⟨r,hr,hP⟩:=S.oldPeriods x.1 x.2
  have hxK:x.1∈filledJuliaSet d a:=(actual_new_mark_orbit_permutation hd hP).2.1 ⟨⟨0,hP.1⟩,rfl⟩
  have hxD:x.1∈D x:=hLow ⟨star_center_mem (full_phases_finite_nonempty hd ha.1 hP (ha.2.1 _ _ hP.periodic)).2,by
    change greenPotential d a x.1<H;rw[greenPotential_zero_of_mem_filled hd hxK];exact hH⟩
  have hCv:D x⊆(criticalValueSet d a t)ᶜ:=by
    intro z hz hCrit
    obtain ⟨j,hj,he⟩:=hCrit
    have hFl:z∈⋃i:Fin p,actualFlower Lnew i:=he ▸
      actual_positive_critical_in_flower_union hy.1 (by omega) Lnew G hd j hj.1
    have hNo:z∉obstacle (Lnew:=Lnew) S B:=
      connectedComponentIn_subset (obstacle (Lnew:=Lnew) S B)ᶜ x.1 (hDisk ▸ hz)
    exact hNo (Or.inl (Or.inr hFl))
  exact ⟨hDisk.symm ▸ hState.1.isOpen_compl.connectedComponentIn,(hState.2.2.1 x).2,
    (actual_green_sublevel_properties hd ha.1 hH).2.2.subset hHigh,hxD,hCv,hLow,hHigh⟩


/-- Index the genuine inverse disk by its actual inverse center. -/
def modelInverseStar {d t:ℕ}(a:ℂ)(X:Set ℂ)(D:↥X→Set ℂ)
    (v:↥(((criticalIter d a)^[t])⁻¹'X)):Set ℂ:=
  connectedComponentIn (((criticalIter d a)^[t])⁻¹'D ⟨(criticalIter d a)^[t] v.1,v.2⟩) v.1

/-- Any other actual inverse star avoids the entire ray-cut of the
chosen inverse center. This uses true sheet mark uniqueness and the
Green height of the same disk, not a combinatorial nonintersection
assumption. -/
theorem actual_model_other_inverse_star_avoids {d t:ℕ}(hd:2≤d){a:ℂ}
    (ha:a∈multibrotSet d){H:ℝ}(hH:0<H){X:Set ℂ}(D:↥X→Set ℂ)
    (hD:∀x:↥X,IsOpen (D x)∧IsSimplyConnected (D x)∧IsBounded (D x)∧
      x.1∈D x∧D x⊆(criticalValueSet d a t)ᶜ∧
      star d hd a x.1∩{z|greenPotential d a z<H}⊆D x∧D x⊆{z|greenPotential d a z<H})
    (hDis:Pairwise (fun x y=>Disjoint (D x) (D y)))
    (v w:↥(((criticalIter d a)^[t])⁻¹'X))(hne:w≠v)
    (hPh:(phases d hd a v.1).Nonempty):
    Disjoint (modelInverseStar (t:=t) a X D w) (star d hd a v.1):=by
  let F:=((criticalIter d a)^[t])
  let xv:↥X:=⟨F v.1,v.2⟩
  let xw:↥X:=⟨F w.1,w.2⟩
  refine disjoint_left.2 ?_
  intro z hzW hzStar
  have hzPre:z∈F⁻¹'D xw:=connectedComponentIn_subset (F⁻¹'D xw) w.1
    (show z∈connectedComponentIn (F⁻¹'D xw) w.1 from hzW)
  have hzD:F z∈D xw:=hzPre
  have hHg:greenPotential d a (F z)<H:=(hD xw).2.2.2.2.2.2 hzD
  have hzD':F z∈D xv:=(hD xv).2.2.2.2.2.1
    ⟨actual_model_iterate_star_maps (t:=t) hd ha hzStar,hHg⟩
  have hX:xw=xv:=by
    by_contra h;exact disjoint_left.1 (hDis h) hzD hzD'
  have ht:greenPotential d a z<H/(d:ℝ)^t:=by
    apply (lt_div_iff₀ (by positivity:0<(d:ℝ)^t)).2
    rw [mul_comm,←greenPotential_iterate d hd]
    exact hHg
  have hzV:z∈modelInverseStar (t:=t) a X D v:=
    actual_model_inverse_star_below (t:=t) hd ha hH (hD xv).2.2.2.2.2.1 hPh ⟨hzStar,ht⟩
  have hwW:w.1∈modelInverseStar (t:=t) a X D w:=mem_connectedComponentIn (hD xw).2.2.2.1
  have hSame:modelInverseStar (t:=t) a X D w=modelInverseStar (t:=t) a X D v:=by
    change connectedComponentIn (F⁻¹'D xw) w.1=connectedComponentIn (F⁻¹'D xv) v.1
    change z∈connectedComponentIn (F⁻¹'D xw) w.1 at hzW
    change z∈connectedComponentIn (F⁻¹'D xv) v.1 at hzV
    rw[hX] at hzW ⊢
    exact (connectedComponentIn_eq hzW).trans (connectedComponentIn_eq hzV).symm
  have hwV:w.1∈connectedComponentIn (F⁻¹'D xv) v.1:=by
    change w.1∈modelInverseStar (t:=t) a X D v
    rw [←hSame]
    exact hwW
  have hFw:F w.1=F v.1:=congrArg Subtype.val hX
  have hEq:w.1=v.1:=actual_model_inverse_component_one_mark (t:=t) hd a
    (hD xv).1 (hD xv).2.1 (hD xv).2.2.1 (hD xv).2.2.2.2.1
    (hD xv).2.2.2.1 hwV hFw
  exact hne (Subtype.ext hEq)

/-- The actual inverse island of a physical flower cannot meet a
pullback old ray star, since its iterate lies in the literal flower
and every ray arm of that old star avoids that flower. -/
theorem actual_model_fine_component_avoids {d t:ℕ}(hd:2≤d){a:ℂ}
    (ha:a∈multibrotSet d){X:Set ℂ}{K:Set ℂ}
    (hMiss:Disjoint (oldCuts d hd a X) K)
    (v:↥(((criticalIter d a)^[t])⁻¹'X))(z:ℂ):
    Disjoint (connectedComponentIn (((criticalIter d a)^[t])⁻¹'K) z) (star d hd a v.1):=by
  refine disjoint_left.2 ?_
  intro u hu hs
  exact disjoint_left.1 hMiss
    (mem_iUnion₂.2 ⟨((criticalIter d a)^[t]) v.1,v.2,actual_model_iterate_star_maps (t:=t) hd ha hs⟩)
    (show u∈((criticalIter d a)^[t])⁻¹'K from
      connectedComponentIn_subset (((criticalIter d a)^[t])⁻¹'K) z hu)

/-- A connected inverse island avoiding a genuine ray cut lies
entirely on one side of that same cut (including its actual center).
This lemma only applies to true connected components. -/
theorem actual_model_fine_component_side {d t:ℕ}(hd:2≤d){a:ℂ}
    (ha:a∈multibrotSet d){X K:Set ℂ}(hMiss:Disjoint (oldCuts d hd a X) K)
    (v:↥(((criticalIter d a)^[t])⁻¹'X)){A B:ℝ}
    (hAB:A<B)(hB:B<A+1)(hA:A∈landingAngles d hd a v.1)(hBland:B∈landingAngles d hd a v.1)
    {z:ℂ}(hz:((criticalIter d a)^[t]) z∈K):
    let U:=connectedComponentIn (((criticalIter d a)^[t])⁻¹'K) z
    U⊆inside hd a v.1 A B∨U⊆outside hd a v.1 A B:=by
  intro U
  have hD:=actual_model_fine_component_avoids (t:=t) hd ha hMiss v z
  have hA':Tendsto (fun s=>physicalStrip hd a (s,A)) (𝓝[>] 0) (𝓝 v.1):=by
    simp only[physicalStrip_eq_angle_ray];exact hA
  have hB':Tendsto (fun s=>physicalStrip hd a (s,B)) (𝓝[>] 0) (𝓝 v.1):=by
    simp only[physicalStrip_eq_angle_ray];exact hBland
  obtain ⟨hU,hV,hUV,hCov,_,_⟩:=dynamical_ray_pair_two_components hd ha hAB hB hA' hB'
  have hCover:U⊆inside hd a v.1 A B∪outside hd a v.1 A B:=by
    intro u hu
    rw[show inside hd a v.1 A B∪outside hd a v.1 A B=(cut hd a v.1 A B)ᶜ from hCov]
    exact fun h=>disjoint_left.1 hD hu (union_subset (ray_sub_star hd hA) (ray_sub_star hd hBland) h)
  have hzU:z∈U:=mem_connectedComponentIn hz
  rcases hCover hzU with h|h
  · left;exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV hUV hCover ⟨z,hzU,h⟩
  · right
    have hCover':U⊆outside hd a v.1 A B∪inside hd a v.1 A B:=
      fun u hu=>(hCover hu).elim Or.inr Or.inl
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (show IsOpen (outside hd a v.1 A B) from hV)
      (show IsOpen (inside hd a v.1 A B) from hU)
      (show Disjoint (outside hd a v.1 A B) (inside hd a v.1 A B) from hUV.symm)
      hCover' ⟨z,hzU,h⟩

end GeneralMultibrot.ActualALModelInverseStarGeometry

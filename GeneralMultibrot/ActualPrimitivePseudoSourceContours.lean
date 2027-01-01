/- Exact finite smooth physical source boundaries for the actual
corrected map, including the true outer contour and all fine phase
components. All branch values are explicitly excluded. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoClosedComponents
public import GeneralMultibrot.ActualPrimitiveRealContourLifts
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPrimitivePseudoMarkedTower
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoRegularCover
open GeneralMultibrot.ActualPrimitivePseudoClosedComponents GeneralMultibrot.ActualPrimitiveRealContourLifts
namespace GeneralMultibrot.ActualPrimitivePseudoSourceContours
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M:PseudoMarked d p c φ}
local notation "N₀"=>τ*p
local notation "F"=>(criticalIter d c∘φ)
local notation "F₀"=>F^[N₀]

/-- The boundary of an actual open preimage component lies above
the *target boundary*, never an interior target point. -/
theorem actual_pseudo_level_frontier_image (hd:2≤d)(Y:M.level N₀)(z:ℂ)
    (hz:z∈frontier Y.val):F₀ z∈frontier (M.B (M.over Y)):=by
  obtain ⟨i,x,hx,hY⟩:=Y.property
  have hF:Continuous F₀:=(iterate_proper (c:=c) (φ:=φ) hd N₀).continuous
  have hI:M.over Y=i:=(M.actual_over_iff hd Y i).2 (by rw [hY];exact M.actual_iterate_component_onto hd N₀ i x hx)
  rw [hI]
  have hMap:MapsTo F₀ Y.val (M.B i):=by rw [hY];exact connectedComponentIn_subset _ _
  have hCl:F₀ z∈closure (M.B i):=(hMap.closure hF) (frontier_subset_closure hz)
  have hYo:IsOpen Y.val:=by rw [hY];exact (M.pre_open hd N₀ i).connectedComponentIn
  rw [frontier,(M.Bopen i).interior_eq]
  refine ⟨hCl,?_⟩
  intro hzi
  obtain ⟨r,hr,hrSub⟩:=Metric.mem_nhds_iff.1 ((M.pre_open hd N₀ i).mem_nhds hzi)
  obtain ⟨w,hwBall,hw⟩:=mem_closure_iff_nhds.1 (frontier_subset_closure hz) _ (ball_mem_nhds z hr)
  have hw':w∈connectedComponentIn (M.pre N₀ i) x:=hY ▸ hw
  have hSub:ball z r⊆Y.val:=by
    rw [hY,connectedComponentIn_eq hw']
    exact (convex_ball z r).isPreconnected.subset_connectedComponentIn hwBall hrSub
  exact hz.2 (hYo.interior_eq.symm ▸ hSub (mem_ball_self hr))

/-- All physical source fronts, including the actual outer Green
level, are covered by a finite family of real differentiable lifts.
The physical boundary curves are determined by the given marked low
analytic collars; every lift comes from the actual regular cover. -/
theorem actual_pseudo_source_frontiers_finite_contours (O:Outer M)(hd:2≤d)
    (hFc:ContDiff ℝ 1 F₀)
    (hDer:∀z,F₀ z∈(actualPseudoValues F N₀)ᶜ→∃E:ℂ≃L[ℝ]ℂ,HasFDerivAt F₀ (E:ℂ→L[ℝ]ℂ) z)
    (C₀:ℝ→ℂ)(hC₀d:∀t,DifferentiableAt ℝ C₀ t)
    (hC₀m:∀t,C₀ t∈frontier O.U)(hC₀f:C₀ '' Icc 0 1=frontier O.U)
    (hClosed:Pairwise (Disjoint on fun i=>closure (M.B i)))
    (C:ZMod p→ℝ→ℂ)(hCd:∀i t,DifferentiableAt ℝ (C i) t)
    (hCm:∀i t,C i t∈frontier (M.B i))
    (hCf:∀i,C i '' Icc 0 1=frontier (M.B i)):
    ∃m:ℕ,∃Q:Fin m→ℝ→ℂ,(∀i t,DifferentiableAt ℝ (Q i) t)∧
      (∀Y:M.level N₀,frontier Y.val⊆⋃i,Q i '' Icc 0 1)∧
      (frontier (F₀ ⁻¹' O.U)⊆⋃i,Q i '' Icc 0 1):=by
  let A:Option (ZMod p)→ℝ→ℂ:=fun j=>match j with|none=>C₀|some i=>C i
  let B:Option (ZMod p)→Set ℂ:=fun j=>match j with|none=>O.U|some i=>M.B i
  have hAd:∀j t,DifferentiableAt ℝ (A j) t:=by rintro (_|i);exact hC₀d;exact hCd i
  have hAm:∀j t,A j t∈frontier (B j):=by rintro (_|i);exact hC₀m;exact hCm i
  have hAf:∀j,A j '' Icc 0 1=frontier (B j):=by rintro (_|i);exact hC₀f;exact hCf i
  have hAvoid(j:Option (ZMod p))(t:ℝ):A j t∉actualPseudoValues F N₀:=by
    cases j with
    | none=>
      intro h
      obtain ⟨k,hk,he⟩:=h
      have hFr:=hAm none t
      change A none t∈frontier O.U at hFr
      rw[frontier,O.Uopen.interior_eq] at hFr
      exact hFr.2 (he ▸ crit_in_outer O k)
    | some i=>exact actual_pseudo_level_frontier_regular (n:=N₀) hClosed i _ (hAm (some i) t)
  choose m Q hQd hQe hQa using fun j=>actual_full_real_contour_lifts
    (iterate_proper (c:=c) (φ:=φ) hd N₀) hFc
    (actual_pseudo_regular_cover (by omega:0<d) O.qc M.φ0 N₀)
    hDer (A j) (hAd j) (hAvoid j)
  let S:=Σ j:Option (ZMod p),Fin (m j)
  let e:=Fintype.equivFin S
  let R:Fin (Fintype.card S)→ℝ→ℂ:=fun i=>Q (e.symm i).1 (e.symm i).2
  have hCov(j:Option (ZMod p))(z:ℂ)(hz:F₀ z∈frontier (B j)):z∈⋃i,R i '' Icc 0 1:=by
    rw [←hAf j] at hz
    obtain ⟨t,ht,he⟩:=hz
    obtain ⟨i,hi⟩:=hQa j t z he.symm
    refine mem_iUnion.2 ⟨e ⟨j,i⟩,t,ht,?_⟩
    dsimp [R]
    rw [e.symm_apply_apply]
    exact hi
  refine ⟨_,R,fun i=>hQd _ _,fun Y z hz=>hCov (some (M.over Y)) z (actual_pseudo_level_frontier_image hd Y z hz),?_⟩
  intro z hz
  apply hCov none z
  change F₀ z∈frontier O.U
  exact ((iterate_proper (c:=c) (φ:=φ) hd N₀).continuous.frontier_preimage_subset O.U) hz

end GeneralMultibrot.ActualPrimitivePseudoSourceContours

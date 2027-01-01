/- The true outer Green cap and finite marked low phase circles induce
a finite physical differentiable contour family covering *all* actual
source island boundaries. Critical values avoid these circles because
they lie inside the marked physical phase neighborhoods. -/
module
public import GeneralMultibrot.ActualPrimitiveClosedSourceArch
public import GeneralMultibrot.ActualPrimitiveContourLifts
public import GeneralMultibrot.RigidityExteriorNormalization
public import GeneralMultibrot.CanonicalActualOuterGreenFilter
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualMarkedCover
open GeneralMultibrot.ActualPrimitiveClosedSourceArch GeneralMultibrot.ActualPrimitiveContourLifts
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.PrimitiveActualDiskFibers GeneralMultibrot.PrimitiveActualBaseMonodromy
namespace GeneralMultibrot.ActualPrimitiveSourceContours
set_option maxHeartbeats 3000000

theorem actual_outer_contour {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d):
    let C:ℝ→ℂ:=fun t=>physicalStrip hd c (1,t)
    (∀t,DifferentiableAt ℝ C t)∧
    (∀t,C t∈frontier {z:ℂ|greenPotential d c z<1})∧
    C '' Icc 0 1=frontier {z:ℂ|greenPotential d c z<1}:=by
  intro C
  have hAll(t:ℝ):C t∈frontier {z:ℂ|greenPotential d c z<1}:=by
    rw [actual_green_frontier_level hd hc zero_lt_one]
    exact physicalStrip_green hd hc (q:=(1,t)) zero_lt_one
  refine ⟨?_,hAll,?_⟩
  · intro t
    have hD:DifferentiableAt ℝ (fun v:ℝ=>stripExp (1,v)) t:=by
      have hEq:(fun v:ℝ=>stripExp (1,v))=(fun v:ℝ=>Complex.exp ((1:ℂ)+((2*Real.pi*v:ℝ):ℂ)*I)):=by
        funext v;unfold stripExp stripComplex;congr 1;apply Complex.ext <;> simp
      rw [hEq]
      have hInner:DifferentiableAt ℝ (fun v:ℝ=>(1:ℂ)+((2*Real.pi*v:ℝ):ℂ)*I) t:=by fun_prop
      have hExp:Differentiable ℝ Complex.exp:=Complex.differentiable_exp
      exact (hExp _).comp t hInner
    have hDom:stripExp (1,t)∈{w:ℂ|1<‖w‖}:=by
      change 1<‖stripExp (1,t)‖
      rw [stripExp_norm];exact Real.one_lt_exp_iff.2 zero_lt_one
    have hI:=(globalChi_holomorphic d hd hc).differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hDom)
    exact (hI.restrictScalars ℝ).comp t hD
  · apply subset_antisymm
    · rintro _ ⟨t,ht,rfl⟩;exact hAll t
    · intro z hz
      have hzG:greenPotential d c z=1:=by rwa [actual_green_frontier_level hd hc zero_lt_one] at hz
      obtain ⟨⟨h,a⟩,hPos,hG,hEq⟩:=physicalStrip_onto hd hc (show 0<greenPotential d c z by rw [hzG];norm_num)
      have hh:h=1:=hG.trans hzG
      subst h
      let k:ℤ:=⌊a⌋
      let b:ℝ:=a-(k:ℝ)
      have hb:b∈Icc (0:ℝ) 1:=⟨sub_nonneg.2 (Int.floor_le _),(Int.fract_lt_one _).le⟩
      refine ⟨b,hb,?_⟩
      change physicalStrip hd c (1,b)=z
      rw [←physical_turn hd c 1 b k,show b+(k:ℝ)=a by dsimp [b];ring]
      exact hEq

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{M:Marked d p c}
local notation "N₀" => τ*p
local notation "F₀" => (criticalIter d c)^[N₀]

/-- The boundary of an actual open preimage component lies above
the *target boundary*, never an interior target point. -/
theorem actual_level_frontier_image (hd:2≤d)(Y:M.level N₀)(z:ℂ)
    (hz:z∈frontier Y.val):F₀ z∈frontier (M.B (ov Y)):=by
  obtain ⟨i,x,hx,hY⟩:=Y.property
  have hF:Continuous F₀:=(iterate_holo d c N₀).continuous
  have hI:ov Y=i:=(over_iff hd Y i).2 (by rw [hY];exact actual_marked_iterate_component_onto M hd N₀ i x hx)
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
theorem actual_source_frontiers_finite_contours (O:Outer M)(hd:2≤d)(hc:c∈multibrotSet d)
    (hO:O.U={z:ℂ|greenPotential d c z<1})
    (hClosed:Pairwise (Disjoint on fun i=>closure (M.B i)))
    (C:ZMod p→ℝ→ℂ)(hCd:∀i t,DifferentiableAt ℝ (C i) t)
    (hCm:∀i t,C i t∈frontier (M.B i))
    (hCf:∀i,C i '' Icc 0 1=frontier (M.B i)):
    ∃m:ℕ,∃Q:Fin m→ℝ→ℂ,(∀i t,DifferentiableAt ℝ (Q i) t)∧
      (∀Y:M.level N₀,frontier Y.val⊆⋃i,Q i '' Icc 0 1)∧
      (frontier (F₀ ⁻¹' O.U)⊆⋃i,Q i '' Icc 0 1):=by
  let A:Option (ZMod p)→ℝ→ℂ:=fun j=>match j with|none=>fun t=>physicalStrip hd c (1,t)|some i=>C i
  let B:Option (ZMod p)→Set ℂ:=fun j=>match j with|none=>O.U|some i=>M.B i
  have hOuter:=actual_outer_contour hd hc
  have hAd:∀j t,DifferentiableAt ℝ (A j) t:=by rintro (_|i);exact hOuter.1;exact hCd i
  have hAm:∀j t,A j t∈frontier (B j):=by
    rintro (_|i)
    · intro t;change physicalStrip hd c (1,t)∈frontier O.U;rw [hO];exact hOuter.2.1 t
    · exact hCm i
  have hAf:∀j,A j '' Icc 0 1=frontier (B j):=by
    rintro (_|i)
    · change (fun t=>physicalStrip hd c (1,t)) '' Icc 0 1=frontier O.U
      rw [hO];exact hOuter.2.2
    · exact hCf i
  have hAvoid(j:Option (ZMod p))(t:ℝ):A j t∉criticalValueSet d c N₀:=by
    cases j with
    | none=>
      intro h
      obtain ⟨k,hk,he⟩:=h
      have hFr:=hAm none t
      change A none t∈frontier O.U at hFr
      rw [frontier,O.Uopen.interior_eq] at hFr
      exact hFr.2 (he ▸ crit_in_outer O k)
    | some i=>exact actual_level_frontier_regular (τ:=τ) hClosed i _ (hAm (some i) t)
  choose m Q hQd hQe hQa using fun j=>actual_full_contour_lifts (n:=N₀) hd c (A j) (hAd j) (hAvoid j)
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
  refine ⟨_,R,fun i=>hQd _ _,fun Y z hz=>hCov (some (ov Y)) z (actual_level_frontier_image hd Y z hz),?_⟩
  intro z hz
  apply hCov none z
  change F₀ z∈frontier O.U
  exact ((iterate_holo d c N₀).continuous.frontier_preimage_subset O.U) hz

end GeneralMultibrot.ActualPrimitiveSourceContours

/-
Private general-degree Multibrot. Isolation of every actual preimage
component and exact capture of a completed lifted boundary ray.
-/
module
public import GeneralMultibrot.ActualMarkedPreimageIsolation
public import GeneralMultibrot.ActualBoundaryFiberCount
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
public import GeneralMultibrot.ActualOldGateArc

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.ActualMarkedLittleReturn
open GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.ActualMarkedRaySheet
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualOldGateArc GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualMarkedRayCuts GeneralMultibrot.PolynomialCovering
open Classical
noncomputable section
namespace GeneralMultibrot.ActualCompletedBoundaryLifts
set_option maxHeartbeats 1800000

theorem any_preimage_component_isolated {d n : ℕ} (hd : 2 ≤ d) (c : ℂ) {V : Set ℂ}
    (hV : IsOpen V) (hVt : TraceConnected V) (a : ℂ)
    (hReg : ∀ z, (criticalIter d c)^[n] z ∈ frontier V →
      deriv ((criticalIter d c)^[n]) z ≠ 0) :
    ∃ W : Set ℂ, IsOpen W ∧
      closure (connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) a) ⊆ W ∧
      ∀ z ∈ W, (criticalIter d c)^[n] z ∈ closure V →
        z ∈ closure (connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) a) := by
  let F := (criticalIter d c)^[n]
  let R := F ⁻¹' V
  let U := connectedComponentIn R a
  let C := closure U
  have hF : Continuous F := return_continuous d c n
  have hFo : IsOpenMap F := iterate_isOpenMap hd c n
  have hRo : IsOpen R := hV.preimage hF
  have hUo : IsOpen U := hRo.connectedComponentIn
  have hUR : U ⊆ R := connectedComponentIn_subset _ _
  have hmap : MapsTo F U V := hUR
  have hFC : MapsTo F C (closure V) := hmap.closure hF
  have hCrel : ∀ x ∈ C, ∃ O : Set ℂ, IsOpen O ∧ x ∈ O ∧
      ∀ z ∈ O, F z ∈ closure V → z ∈ C := by
    intro x hx
    by_cases hxU : x ∈ U
    · exact ⟨U,hUo,hxU,fun z hz _ => subset_closure hz⟩
    have hclU : C ⊆ U ∪ Rᶜ := by
      simpa [C,U] using CutTopology.closure_comp hRo.isClosed_compl a
    have hxR : x ∉ R := (hclU hx).resolve_left hxU
    have hxFr : F x ∈ frontier V := by
      rw [hV.frontier_eq]; exact ⟨hFC hx,hxR⟩
    have hstrict := ((iterate_holo d c n).analyticAt x).hasStrictDerivAt.hasStrictFDerivAt_equiv
      (hReg x hxFr)
    let e := hstrict.toOpenPartialHomeomorph F
    have hxsrc : x ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
    have hFxt : F x ∈ e.target := e.map_source hxsrc
    obtain ⟨N,hNo,hFxN,hNt,hNcon⟩ := hVt (F x) hxFr.1 e.target e.open_target hFxt
    let O := e.symm '' N
    have hOo : IsOpen O := e.isOpen_image_symm_of_subset_target hNo hNt
    have hxO : x ∈ O := ⟨F x,hFxN,e.left_inv hxsrc⟩
    let T := e.symm '' (N ∩ V)
    have hTcon : IsPreconnected T :=
      hNcon.image _ (e.symm.continuousOn.mono (inter_subset_left.trans hNt))
    have hT : T = O ∩ R := by
      ext z; constructor
      · rintro ⟨w,hw,rfl⟩
        refine ⟨⟨w,hw.1,rfl⟩,?_⟩
        change F (e.symm w) ∈ V
        rw [show F (e.symm w) = w from e.right_inv (hNt hw.1)]
        exact hw.2
      · rintro ⟨⟨w,hw,rfl⟩,hwR⟩
        have hwV : w ∈ V := by
          have hwF : F (e.symm w) = w := e.right_inv (hNt hw)
          rw [← hwF]; exact hwR
        exact ⟨w,⟨hw,hwV⟩,rfl⟩
    obtain ⟨u,huO,huU⟩ := mem_closure_iff.mp hx O hOo hxO
    have huT : u ∈ T := hT.symm ▸ ⟨huO,hUR huU⟩
    have hTU : T ⊆ U := by
      have hh : T ⊆ R := hT ▸ inter_subset_right
      have hsub := hTcon.subset_connectedComponentIn huT hh
      rwa [← connectedComponentIn_eq huU] at hsub
    refine ⟨O,hOo,hxO,?_⟩
    intro z hz hzf
    have hzR : z ∈ closure R := by
      rw [← hFo.preimage_closure_eq_closure_preimage hF]
      exact hzf
    have hzT : z ∈ closure T := by
      rw [hT]; exact hOo.inter_closure ⟨hz,hzR⟩
    exact closure_mono hTU hzT
  have h := fun x : C => hCrel x x.2
  choose O hOo hxO hO using h
  let W := ⋃ x : C, O x
  refine ⟨W,isOpen_iUnion hOo,fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hxO ⟨x,hx⟩⟩,?_⟩
  intro z hz hFz
  obtain ⟨x,hzx⟩ := mem_iUnion.mp hz
  exact hO x z hzx hFz


/-- A genuine bounded Jordan domain has the stronger open
neighborhood trace property, via the proved Schoenflies theorem. -/
theorem jordan_traceConnected {V:Set ℂ} (hV:TauCeti.IsJordanDomain V) : TraceConnected V := by
  obtain ⟨e,_,he,_⟩ := hV.isJordanCurve_frontier.exists_homeomorph_image_sphere
  have hEq := hV.isJordanCurve_frontier.eq_filledHull_sdiff_of_isOpen_of_isBounded hV.isOpen hV.isBounded
  rw [←he] at hEq
  rw [hEq]
  exact traceConnected_homeomorphic_disk e

/-- Any connected actual subset of the closed inverse target which
touches the closure of a component belongs wholly to that closure.
It is essential that each regular boundary inverse has a unique
local incoming branch; no general closure-of-component property is
assumed. -/
theorem closed_inverse_connected_capture {d n:ℕ} (hd:2≤d) (c:ℂ)
    {V:Set ℂ} (hV:IsOpen V) (hVt:TraceConnected V) {a:ℂ}
    (hReg:∀ z,(criticalIter d c)^[n] z∈frontier V→
      deriv ((criticalIter d c)^[n]) z≠0)
    {D:Set ℂ} (hD:IsPreconnected D)
    (hSub:D⊆((criticalIter d c)^[n])⁻¹' closure V)
    (hMeet:(D∩closure (connectedComponentIn (((criticalIter d c)^[n])⁻¹' V) a)).Nonempty) :
    D⊆closure (connectedComponentIn (((criticalIter d c)^[n])⁻¹' V) a) := by
  let F := (criticalIter d c)^[n]
  let C := closure (connectedComponentIn (F⁻¹' V) a)
  obtain ⟨O,hO,hCO,hIso⟩ := any_preimage_component_isolated hd c hV hVt a hReg
  by_contra hn
  obtain ⟨x,hx,hxC⟩ := not_subset.mp hn
  have hCover:D⊆C∪Oᶜ := fun z hz=>by
    by_cases ho:z∈O
    · exact Or.inl (hIso z ho (hSub hz))
    · exact Or.inr ho
  have hxO:x∈Oᶜ := fun h=>hxC (hIso x h (hSub hx))
  obtain ⟨z,hz,hzC,hzO⟩ := isPreconnected_closed_iff.mp hD C Oᶜ isClosed_closure hO.isClosed_compl
    hCover hMeet ⟨x,hx,hxO⟩
  exact hzO (hCO hzC)

/-- True boundary image of an actual full preimage component lies in
the boundary of the target. -/
theorem actual_component_frontier_maps {d n:ℕ} (hd:2≤d) (c:ℂ)
    {V:Set ℂ} (hV:IsOpen V) {a:ℂ} :
    MapsTo ((criticalIter d c)^[n])
      (frontier (connectedComponentIn (((criticalIter d c)^[n])⁻¹' V) a))
      (frontier V) := by
  let F:ℂ→ℂ := (criticalIter d c)^[n]
  let U := connectedComponentIn (F⁻¹' V) a
  have hF:Continuous F := return_continuous d c n
  have hO:IsOpen (F⁻¹' V) := hV.preimage hF
  have hU:IsOpen U := hO.connectedComponentIn
  have hMap:MapsTo F U V := connectedComponentIn_subset _ _
  have hCl:MapsTo F (closure U) (closure V) := hMap.closure hF
  intro z hz
  rw [hU.frontier_eq] at hz
  rw [hV.frontier_eq]
  refine ⟨hCl hz.1,?_⟩
  have hClU : closure U⊆U∪(F⁻¹' V)ᶜ := by
    simpa only [compl_compl] using CutTopology.closure_comp hO.isClosed_compl a
  exact (hClU hz.1).resolve_left hz.2

end GeneralMultibrot.ActualCompletedBoundaryLifts

/-
Uniform finite-root disk inverse confinement for the actual degree-d
iterate. The radius is chosen before any larger filled target or marked
source component, avoiding a circularity in the raw disk thickening.
-/
module
public import GeneralMultibrot.ActualReturnDegree
public import GeneralMultibrot.ActualFilledTargetPullback
@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.PolynomialCovering
open Classical
namespace GeneralMultibrot.ActualMarkedDiskCapture

set_option maxHeartbeats 1000000

/-- A small target disk's entire actual preimage lies in any prescribed
    open neighborhood of the whole finite fiber. Actual polynomial
    properness makes the disk radius uniform. -/
theorem actual_preimage_disk_neighborhood {d : ℕ} (hd : 2≤d) (c : ℂ) (n : ℕ) (y : ℂ)
    {O : Set ℂ} (hO : IsOpen O)
    (hpre : ((criticalIter d c)^[n]) ⁻¹' {y} ⊆ O) :
    ∃ ε>0, ((criticalIter d c)^[n]) ⁻¹' ball y ε ⊆ O := by
  let F := (criticalIter d c)^[n]
  have hF := return_continuous d c n
  let B := F ⁻¹' closedBall y 1
  have hBc : IsCompact B := isCompact_of_isClosed_isBounded
    (isClosed_closedBall.preimage hF)
    (iterate_preimage_bounded hd c n isBounded_closedBall)
  let E := B ∩ Oᶜ
  have hEc : IsCompact E := hBc.inter_right hO.isClosed_compl
  have hIm := hEc.image hF
  have hy : y ∉ F '' E := by
    rintro ⟨z,hz,he⟩
    exact hz.2 (hpre (by exact he))
  have hN : (F '' E)ᶜ ∈ 𝓝 y := hIm.isClosed.isOpen_compl.mem_nhds hy
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨min δ 1,lt_min hδ one_pos,?_⟩
  intro z hz
  by_contra hbad
  have hzB : z∈B := ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hz)
  have hzIm : F z∈F '' E := ⟨z,⟨hzB,hbad⟩,rfl⟩
  exact (hδsub (ball_subset_ball (min_le_left _ _) hz)) hzIm

/-- Once disjoint open neighborhoods have been fixed around the actual
    roots of a target point, a single disk radius works for every actual
    containing preimage component over any larger open target. The
    selected root must itself lie in that containing component. -/
theorem actual_marked_disk_component_capture {d : ℕ} (hd : 2≤d) (c : ℂ) (n : ℕ) (y : ℂ)
    (O : ℂ→Set ℂ)
    (hOo : ∀ p, (criticalIter d c)^[n] p=y → IsOpen (O p))
    (hOp : ∀ p, (criticalIter d c)^[n] p=y → p∈O p)
    (hDis : ∀ p q, (criticalIter d c)^[n] p=y → (criticalIter d c)^[n] q=y → p≠q → Disjoint (O p) (O q)) :
    ∃ ε>0,∀ V : Set ℂ,∀ a x : ℂ, ball y ε⊆V →
      x∈connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) a →
      (criticalIter d c)^[n] x∈ball y ε →
      ∃ p∈connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) a,
        (criticalIter d c)^[n] p=y ∧ x∈O p := by
  let F := (criticalIter d c)^[n]
  let P := {p : ℂ // F p=y}
  let G : Set ℂ := ⋃ p : P,O p
  have hGo : IsOpen G := isOpen_iUnion fun p => hOo p p.2
  have hPG : F ⁻¹' {y} ⊆ G := fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,hOp p hp⟩
  obtain ⟨ε,hε,hεG⟩ := actual_preimage_disk_neighborhood hd c n y hGo hPG
  refine ⟨ε,hε,?_⟩
  intro V a x hBV hxW hx
  let W := connectedComponentIn (F ⁻¹' V) a
  let B := connectedComponentIn (F ⁻¹' ball y ε) x
  have hxB : x∈B := mem_connectedComponentIn hx
  have hBpre : IsPreconnected B := isPreconnected_connectedComponentIn
  have hBW : B⊆W := by
    have h := hBpre.subset_connectedComponentIn hxB
      ((connectedComponentIn_subset _ _).trans (preimage_mono hBV))
    rwa [← connectedComponentIn_eq hxW] at h
  have hBim : F '' B=ball y ε := by
    have h := phase_image_component (n:=n) (i:=n) hd c le_rfl isOpen_ball isBounded_ball hx
    have hcomp : connectedComponentIn (ball y ε) (F x) = ball y ε :=
      subset_antisymm (connectedComponentIn_subset _ _)
        ((convex_ball y ε).isPreconnected.subset_connectedComponentIn hx subset_rfl)
    simpa only [F,B,Nat.sub_self,iterate_zero,preimage_id,hcomp] using h
  obtain ⟨p,hpB,hpy⟩ : y∈F '' B := hBim.symm ▸ mem_ball_self hε
  have hBG : B⊆G := (connectedComponentIn_subset _ _).trans hεG
  let T := ⋃ q : {q : P // (q:ℂ)≠p}, O q
  have hTo : IsOpen T := isOpen_iUnion fun q => hOo q.1 q.1.2
  have hDisT : Disjoint (O p) T := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hzT
    obtain ⟨q,hzq⟩ := mem_iUnion.mp hzT
    exact Set.disjoint_left.mp (hDis p q.1 hpy q.1.2 q.2.symm) hz hzq
  have hcover : B⊆O p∪T := by
    intro z hz
    obtain ⟨q,hzq⟩ := mem_iUnion.mp (hBG hz)
    by_cases h : (q:ℂ)=p
    · exact Or.inl (h ▸ hzq)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨q,h⟩,hzq⟩)
  have hBO := hBpre.subset_left_of_subset_union (hOo p hpy) hTo hDisT hcover
    ⟨p,hpB,hOp p hpy⟩
  exact ⟨p,hBW hpB,hpy,hBO hxB⟩

end GeneralMultibrot.ActualMarkedDiskCapture

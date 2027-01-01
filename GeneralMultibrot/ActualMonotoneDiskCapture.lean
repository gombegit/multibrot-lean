/-
Uniform finite-root disk inverse confinement for the actual degree-d
iterate. The radius is chosen before any larger filled target or marked
source component, avoiding a circularity in the raw disk thickening.
-/
module
public import GeneralMultibrot.ActualMarkedDiskCapture
public import GeneralMultibrot.ActualFilledTargetPullback
@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.PolynomialCovering
open Classical
open GeneralMultibrot.ActualMarkedDiskCapture
namespace GeneralMultibrot.ActualMonotoneDiskCapture

set_option maxHeartbeats 1000000

/-- Once disjoint open neighborhoods have been fixed around the actual
    roots of a target point, a single disk radius works for every actual
    containing preimage component over any larger open target. The
    selected root must itself lie in that containing component. -/
theorem actual_marked_disk_component_capture_monotone {d : ℕ} (hd : 2≤d) (c : ℂ) (n : ℕ) (y : ℂ)
    (O : ℂ→Set ℂ)
    (hOo : ∀ p, (criticalIter d c)^[n] p=y → IsOpen (O p))
    (hOp : ∀ p, (criticalIter d c)^[n] p=y → p∈O p)
    (hDis : ∀ p q, (criticalIter d c)^[n] p=y → (criticalIter d c)^[n] q=y → p≠q → Disjoint (O p) (O q)) :
    ∃ ε>0,∀ ρ,0<ρ → ρ≤ε → ∀ V : Set ℂ,∀ a x : ℂ, ball y ρ⊆V →
      x∈connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) a →
      (criticalIter d c)^[n] x∈ball y ρ →
      ∃ p∈connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) a,
        (criticalIter d c)^[n] p=y ∧ x∈O p := by
  let F := (criticalIter d c)^[n]
  let P := {p : ℂ // F p=y}
  let G : Set ℂ := ⋃ p : P,O p
  have hGo : IsOpen G := isOpen_iUnion fun p => hOo p p.2
  have hPG : F ⁻¹' {y} ⊆ G := fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,hOp p hp⟩
  obtain ⟨ε,hε,hεG⟩ := actual_preimage_disk_neighborhood hd c n y hGo hPG
  refine ⟨ε,hε,?_⟩
  intro ρ hρ hρε V a x hBV hxW hx
  let W := connectedComponentIn (F ⁻¹' V) a
  let B := connectedComponentIn (F ⁻¹' ball y ρ) x
  have hxB : x∈B := mem_connectedComponentIn hx
  have hBpre : IsPreconnected B := isPreconnected_connectedComponentIn
  have hBW : B⊆W := by
    have h := hBpre.subset_connectedComponentIn hxB
      ((connectedComponentIn_subset _ _).trans (preimage_mono hBV))
    rwa [← connectedComponentIn_eq hxW] at h
  have hBim : F '' B=ball y ρ := by
    have h := phase_image_component (n:=n) (i:=n) hd c le_rfl isOpen_ball isBounded_ball hx
    have hcomp : connectedComponentIn (ball y ρ) (F x) = ball y ρ :=
      subset_antisymm (connectedComponentIn_subset _ _)
        ((convex_ball y ρ).isPreconnected.subset_connectedComponentIn hx subset_rfl)
    simpa only [F,B,Nat.sub_self,iterate_zero,preimage_id,hcomp] using h
  obtain ⟨p,hpB,hpy⟩ : y∈F '' B := hBim.symm ▸ mem_ball_self hρ
  have hBG : B⊆G := (connectedComponentIn_subset _ _).trans ((preimage_mono (ball_subset_ball hρε)).trans hεG)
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


end GeneralMultibrot.ActualMonotoneDiskCapture

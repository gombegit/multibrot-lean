/-
SPDX-License-Identifier: Apache-2.0
Every genuinely open cut-free component reaching a marked inner disk
collar admits a genuine cut-free physical endpoint path in the matching
outer disk collar, with exactly the original lifted outer-component label.
This assembles actual ray foot existence, line contact, tiny side wedge,
and captured low-stem connection.
-/
module
public import GeneralMultibrot.PrimitiveCollarLineLabels

@[expose] public section
open Set Filter Topology Metric Function
open scoped Classical
open GeneralMultibrot.PrimitiveDiskShellCoverage GeneralMultibrot.PrimitiveCutCollarCapture
open GeneralMultibrot.PrimitiveFiniteCollars GeneralMultibrot.PrimitiveNestedCollars
open GeneralMultibrot.PrimitiveCollarLineLabels GeneralMultibrot.PrimitiveCanonicalWedge
open GeneralMultibrot.PrimitiveCanonicalLiftedCuts GeneralMultibrot.PrimitiveLiftedLines
open GeneralMultibrot.PrimitiveFreeSideAccess GeneralMultibrot.PrimitiveLineSimultaneous
open GeneralMultibrot.PrimitiveMarkedEndLabels GeneralMultibrot.PrimitiveHullExterior
open GeneralMultibrot.PrimitiveFiniteCutSystem GeneralMultibrot.PrimitiveHorizontalGluing
open GeneralMultibrot.PrimitiveExteriorAccess GeneralMultibrot.PhysicalDiskCollar

namespace GeneralMultibrot.PrimitiveEndpointWedgeIntegration
noncomputable section
set_option maxHeartbeats 5000000

variable {ι : Type*} [Finite ι] (C : ι→Set ℂ) (g : ι→(ℂ≃ₜℂ)) (R r : ι→ℝ)
    (hR : ∀ i,1<R i) (hr : ∀ i,1<r i∧r i<R i)
    (hE : ∀ i,C i=g i '' closedBall 0 1)
    (hOuter : ∀ i j,i≠j→Disjoint (g i '' closedBall 0 (R i)) (g j '' closedBall 0 (R j)))
include hR hr hE hOuter

theorem inner_outer_disjoint : ∀ i j,i≠j→Disjoint (g i '' closedBall 0 (r i)) (g j '' closedBall 0 (r j)) :=
  fun i j h=>(hOuter i j h).mono (image_mono (closedBall_subset_closedBall (hr i).2.le))
    (image_mono (closedBall_subset_closedBall (hr j).2.le))

/-- At any genuine disk foot of an actual canonical ray, all sufficiently
low positive heights are already in the true small annular collar. -/
theorem actual_ray_low_inner_shell {T : Set ℂ} (X : ActualHullExterior T)
    (hDT : (⋃ i,C i)⊆T) {θ : ℝ} {i : ι} (hFoot : X.Ψ (0,θ)∈C i) :
    ∃ ε>0,∀ x∈Ioc (0:ℝ) ε,X.Ψ (x,θ)∈shell (g i) (r i) := by
  have hRi : ∀ i,1<r i := fun j=>(hr j).1
  have hOd := inner_outer_disjoint C g R r hR hr hE hOuter
  have h0 : X.Ψ (0,θ)∈outerOpen g r i := base_disk_subset_open C g r hRi hE hOd _ hFoot
  have hψ : Continuous (fun x : ℝ=>X.Ψ (|x|,θ)) := X.strip.absolute_height_continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨ε,hε,hεO⟩ := Metric.isOpen_iff.1 ((outerOpen_open g r i).preimage hψ) 0 (by simpa using h0)
  refine ⟨ε/2,half_pos hε,fun x hx=>?_⟩
  rw [←outerOpen_diff_eq_shell C g r hRi hE hOd i]
  refine ⟨?_,fun h=>X.strip.out _ _ hx.1 (hDT h)⟩
  have h := hεO (show x∈ball (0:ℝ) ε from mem_ball_zero_iff.2 (by rw [Real.norm_eq_abs,abs_of_pos hx.1];linarith [hx.2]))
  change X.Ψ (|x|,θ)∈outerOpen g r i at h
  rwa [abs_of_pos hx.1] at h

/-- Every actual open cut-free component reaching a marked inner collar
admits a genuine lower endpoint path in the matching closed outer collar.
Its lifted exterior endpoint is both in the same free component and in the
same actual outer collar component as the original marked end. -/
theorem actual_endpoint_wedge {T : Set ℂ} (X : ActualHullExterior T)
    (hT : IsClosed T) (hDT : (⋃ i,C i)⊆T) (hFin : (canonicalAngles X.Ψ (⋃ i,C i)).Finite)
    (hFootEach : ∀ i,∃ θ∈canonicalAngles X.Ψ (⋃ i,C i),X.Ψ (0,θ)∈C i)
    {δ : ℝ} (hδ : 0<δ) (foot : canonicalAngles X.Ψ (⋃ i,C i)→ι)
    (hLow : ∀ a,X.Ψ (0,a.val)∈C (foot a)∧∀ x∈Ioc (0:ℝ) δ,X.Ψ (x,a.val)∈shell (g (foot a)) (R (foot a)))
    (hCapture : ∀ (a : canonicalAngles X.Ψ (⋃ i,C i)) (x : ℝ) (i : ι),0<x→X.Ψ (x,a.val)∈shell (g i) (r i)→x<δ∧i=foot a)
    (P : ℂ→↥((⋃ i,C i)ᶜ)) (hP : IsCoveringMap P)
    (e : LiftIndex P (baseCut X hDT)→(ℂ≃ₜℂ))
    (hLift : ∀ (a : LiftIndex P (baseCut X hDT)) (t : ℝ),P (e a (t:ℂ))=baseCut X hDT a.1 t)
    (hDisj : ∀ a b,a≠b→Disjoint (line e a) (line e b)) (hLF : LocallyFinite (line e))
    (hUnion : (⋃ a,line e a)=(fun z=>(P z:ℂ)) ⁻¹' (⋃ b : canonicalAngles X.Ψ (⋃ i,C i),positiveRay X.Ψ b.val))
    {i : ι} {x y : ℂ} (hx : x∈LiftShell C g P r i)
    (hMeet : (connectedComponentIn (LiftShell C g P r i) x∩connectedComponentIn (Free e) y).Nonempty) :
    ∃ b : C(unitInterval,ℂ),LeftProper (⋃ j,C j) b∧(∀ t,b t∈collarSet g R i)∧
      (∀ t : unitInterval,t≠0→b t∉⋃ c : canonicalAngles X.Ψ (⋃ i,C i),positiveRay X.Ψ c.val)∧
      ∃ w∈connectedComponentIn (Free e) y,
        w∈connectedComponentIn (GlobalOuter C g R P) x∧(P w:ℂ)=b 1 := by
  let D := ⋃ i,C i
  let A := connectedComponentIn (LiftShell C g P r i) x
  let F := connectedComponentIn (Free e) y
  let O := outerOpen g R i
  have hDclosed : IsClosed D := isClosed_iUnion_of_finite fun i=>by rw [hE];exact ((isCompact_closedBall (0:ℂ) 1).image (g i).continuous).isClosed
  have hRi : ∀ j,1<r j := fun j=>(hr j).1
  have hOd := inner_outer_disjoint C g R r hR hr hE hOuter
  obtain ⟨θ,hθ,hθFoot⟩ := hFootEach i
  obtain ⟨ε,hε,hεS⟩ := actual_ray_low_inner_shell C g R r hR hr hE hOuter X hDT hθFoot
  have hPhys : X.Ψ (ε,θ)∈shell (g i) (r i) := hεS ε ⟨hε,le_rfl⟩
  have hDC (j k : ι) (h : j≠k) : Disjoint (C j) (C k) := (hOuter j k h).mono (base_disk_subset_outer C g R hR hE hOuter j) (base_disk_subset_outer C g R hR hE hOuter k)
  obtain ⟨z,hzA,hzP⟩ := shell_lift_reaches_point C g hE hDC hP (g i) (hRi i) (shell_avoids_disks C g r hRi hE hOd i) hx hPhys
  have hzCut : z∈⋃ a,line e a := by
    rw [hUnion]
    change (P z:ℂ)∈⋃ b : canonicalAngles X.Ψ D,positiveRay X.Ψ b.val
    rw [hzP]
    exact mem_iUnion.2 ⟨⟨θ,hθ⟩,ε,hε,rfl⟩
  obtain ⟨a,ha⟩ := mem_iUnion.1 hzCut
  obtain ⟨a₀,z₀,hzA₀,hzL,hzCl⟩ := free_component_contact e hLF (A:=A) isPreconnected_connectedComponentIn
    hMeet ⟨a,z,hzA,ha⟩
  have hzInner := connectedComponentIn_subset _ _ hzA₀
  rw [line_eq_range] at hzL
  obtain ⟨s,hs⟩ := hzL
  have hHeight : X.Ψ (Real.exp s,a₀.1.val)∈shell (g i) (r i) := by
    change (P z₀:ℂ)∈shell (g i) (r i) at hzInner
    rw [←hs,hLift] at hzInner
    exact hzInner
  obtain ⟨hsδ,hFootEq⟩ := hCapture a₀.1 _ i (Real.exp_pos s) hHeight
  have hFootO : X.Ψ (0,a₀.1.val)∈O := by
    apply base_disk_subset_open C g R hR hE hOuter
    rw [hFootEq]
    exact (hLow a₀.1).1
  have hzLine : z₀∈line e a₀ := by rw [←hs];simp [line]
  have hSide := actual_maximal_side_access e hLF hDisj hzLine hzCl
  let W := connectedComponentIn (Clear e {a₀}) (e a₀ 0)
  have hChoice : ∃ S : Set ℂ,(S=positive e a₀∨S=negative e a₀)∧W∩S⊆F :=
    hSide.elim (fun h=>⟨positive e a₀,Or.inl rfl,h⟩) (fun h=>⟨negative e a₀,Or.inr rfl,h⟩)
  obtain ⟨S,hS,hSF⟩ := hChoice
  obtain ⟨b,hb,hb0,hbO,hCut,w,hwF,hwP,κ,hκ,hκJoin⟩ := actual_cut_free_wedge X hDT hT hDclosed hFin P hP e hLift hDisj hUnion a₀
    (outerOpen_open g R i) hFootO hS hSF hδ
  have hLowO (u : ℝ) (hu : u∈Ioc (0:ℝ) δ) : X.Ψ (u,a₀.1.val)∈O := by
    have h := (hLow a₀.1).2 u hu
    rw [←hFootEq,←outerOpen_diff_eq_shell C g R hR hE hOuter i] at h
    exact h.1
  have hStemJoin := actual_low_stem_joined X hDT P a₀.1 (e a₀) (hLift a₀) hLowO (s:=s) (t:=Real.log κ)
    hsδ.le (by rw [Real.exp_log hκ.1];exact hκ.2.le)
  have hJoin : JoinedIn ((fun z=>(P z:ℂ)) ⁻¹' O) z₀ w := hs ▸ hStemJoin.trans hκJoin
  have hJoinG : JoinedIn (GlobalOuter C g R P) z₀ w := hJoin.mono (preimage_mono (subset_iUnion (outerOpen g R) i))
  have hzOuter : z₀∈connectedComponentIn (GlobalOuter C g R P) x :=
    inner_component_subset_outer C g R r hR (fun i=>⟨(hr i).1,(hr i).2.le⟩) hE hOuter P hP hx hzA₀
  have hwOuter : w∈connectedComponentIn (GlobalOuter C g R P) x :=
    (connectedComponentIn_eq hzOuter).symm ▸ joined_mem_component hJoinG
  have hN : ∀ t,b t∈collarSet g R i := by
    have hnPos (t : unitInterval) (ht : t≠0) : b t∈collarSet g R i := by
      have hS : b t∈shell (g i) (R i) := (outerOpen_diff_eq_shell C g R hR hE hOuter i) ▸ ⟨hbO t,hb.2 t ht⟩
      refine ⟨(g i).symm (b t),⟨hS.1.le,?_⟩,(g i).apply_symm_apply _⟩
      change ‖(g i).symm (b t)‖≤1+(R i-1)
      linarith [hS.2]
    have hNclosed : IsClosed (collarSet g R i) := by
      obtain ⟨A⟩ := physical_collars_at_radius C g R hR hE hOuter i
      exact A.closed_collar
    have hb0N : b 0∈collarSet g R i := hNclosed.mem_of_tendsto
      ((b.continuous.tendsto 0).comp unitInterval.tendsto_sigmoid_atBot)
      (Eventually.of_forall fun t=>hnPos _ (ne_of_gt (unitInterval.sigmoid_pos t)))
    intro t
    by_cases ht : t=0
    · simpa [ht] using hb0N
    · exact hnPos t ht
  exact ⟨b,hb,hN,hCut,w,hwF,hwOuter,hwP⟩

end
end GeneralMultibrot.PrimitiveEndpointWedgeIntegration

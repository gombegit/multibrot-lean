/-
SPDX-License-Identifier: Apache-2.0
Actual physical disk union complement is connected and admits a genuine
universal plane covering. Each physical round collar is path connected;
and every disk with an actual exterior boundary angle and actual outside
angle has a boundary canonical ray foot in that disk.
-/
module
public import GeneralMultibrot.PrimitiveCutCollarCapture
public import GeneralMultibrot.FiniteLeafRemainder

@[expose] public section
open Set Filter Topology Metric Function Complex
open scoped Classical
open GeneralMultibrot.PrimitiveNestedCollars GeneralMultibrot.PrimitiveExteriorAccess
open GeneralMultibrot.PrimitiveHullExterior GeneralMultibrot.PrimitiveFiniteCutSystem
open GeneralMultibrot.FiniteLeafRemainder GeneralMultibrot.PlanarTopologyFacts
open GeneralMultibrot.PlaneUniversalCover

namespace GeneralMultibrot.PrimitiveDiskShellCoverage
noncomputable section
set_option maxHeartbeats 5000000

/-- The actual open annular shell is path connected (polar presentation). -/
theorem shell_pathConnected (e : ℂ≃ₜℂ) {r : ℝ} (hr : 1<r) : IsPathConnected (shell e r) := by
  let f : ℝ×ℝ→ℂ := fun z=>e ((z.1:ℂ)*Complex.exp ((z.2:ℂ)*Complex.I))
  have hf : Continuous f := e.continuous.comp (by fun_prop)
  have hF : f '' (Ioo (1:ℝ) r ×ˢ (univ : Set ℝ))=shell e r := by
    ext z
    constructor
    · rintro ⟨⟨x,y⟩,hx,rfl⟩
      change 1<‖e.symm (e ((x:ℂ)*Complex.exp ((y:ℂ)*Complex.I)))‖∧‖e.symm (e ((x:ℂ)*Complex.exp ((y:ℂ)*Complex.I)))‖<r
      rw [e.symm_apply_apply,norm_mul,Complex.norm_real,norm_exp_ofReal_mul_I,mul_one,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans hx.1.1)]
      exact hx.1
    · intro hz
      refine ⟨(‖e.symm z‖,Complex.arg (e.symm z)),⟨hz,trivial⟩,?_⟩
      change e ((‖e.symm z‖:ℂ)*Complex.exp ((Complex.arg (e.symm z):ℂ)*Complex.I))=z
      rw [Complex.norm_mul_exp_arg_mul_I,e.apply_symm_apply]
  rw [←hF]
  exact ((convex_Ioo (1:ℝ) r).isPathConnected (nonempty_Ioo.2 hr)).prod isPathConnected_univ |>.image hf

variable {ι : Type*} [Finite ι] (C : ι→Set ℂ) (e : ι→(ℂ≃ₜℂ))
    (hE : ∀ i,C i=e i '' closedBall 0 1) (hD : ∀ i j,i≠j→Disjoint (C i) (C j))
include hE hD

/-- The genuine finite disjoint physical disk union has connected
complement: use proved Janiszewski I on compact disjoint pieces. -/
theorem actual_disk_union_full : IsPreconnected (⋃ i,C i)ᶜ := by
  have hC (i : ι) : IsCompact (C i) := by rw [hE];exact (physical_closedDisk_full_piece (e i)).1
  have hCf (i : ι) : IsPreconnected (C i)ᶜ := by rw [hE];exact (physical_closedDisk_full_piece (e i)).2.2
  have hU (F : Finset ι) : IsPreconnected (⋃ i∈F,C i)ᶜ := by
    induction F using Finset.induction_on with
    | empty=>simpa using (isPreconnected_univ : IsPreconnected (univ : Set ℂ))
    | @insert i F hi ih=>
      have he : (⋃ j∈insert i F,C j)=C i∪(⋃ j∈F,C j) := by ext z;simp [Finset.mem_insert]
      rw [he]
      have hFc : IsCompact (⋃ j∈F,C j) := F.finite_toSet.isCompact_biUnion fun j _=>hC j
      have hInt : C i∩(⋃ j∈F,C j)=(∅:Set ℂ) := by
        apply eq_empty_iff_forall_notMem.2
        rintro z ⟨hz,hzF⟩
        obtain ⟨j,hj,hzj⟩ := mem_iUnion₂.1 hzF
        exact disjoint_left.1 (hD i j (fun he=>hi (he.symm ▸ hj))) hz hzj
      exact janiszewski_first _ _ (hC i) hFc (hCf i) ih (hInt.symm ▸ isPreconnected_empty)
  letI : Fintype ι := Fintype.ofFinite _
  simpa using hU Finset.univ

/-- Genuine universal plane covering of the actual marked disk complement. -/
theorem actual_disk_union_cover (hne : (⋃ i,C i)ᶜ.Nonempty) :
    ∃ P : ℂ→↥((⋃ i,C i)ᶜ),IsCoveringMap P ∧ Surjective P := by
  have hClosed : IsClosed (⋃ i,C i) := isClosed_iUnion_of_finite fun i=>by rw [hE];exact (physical_closedDisk_full_piece (e i)).1.isClosed
  have hp : IsPathConnected (⋃ i,C i)ᶜ := hClosed.isOpen_compl.isConnected_iff_isPathConnected.1 ⟨hne,actual_disk_union_full C e hE hD⟩
  letI : PathConnectedSpace ↥((⋃ i,C i)ᶜ) := isPathConnected_iff_pathConnectedSpace.1 hp
  obtain ⟨z,hz⟩ := hne
  obtain ⟨P,hP,⟨a,ha⟩⟩ := cov_plane hClosed.isOpen_compl ⟨z,hz⟩
  refine ⟨P,hP,fun y=>?_⟩
  let γ := PathConnectedSpace.somePath (P a) y
  exact ⟨hP.liftPath γ.toContinuousMap a γ.source 1,(congrFun (hP.liftPath_lifts γ.toContinuousMap a γ.source) 1).trans γ.target⟩

/-- Every actual open shell lift component intersects some lift of any
chosen real physical shell point, by path lifting in the true shell. -/
theorem shell_lift_reaches_point {D : Set ℂ} {P : ℂ→↥(Dᶜ)} (hP : IsCoveringMap P)
    (g : ℂ≃ₜℂ) {r : ℝ} (hr : 1<r) (hShell : shell g r⊆Dᶜ)
    {x : ℂ} (hx : (P x:ℂ)∈shell g r) {w : ℂ} (hw : w∈shell g r) :
    ∃ y∈connectedComponentIn ((fun z=>(P z:ℂ)) ⁻¹' shell g r) x,(P y:ℂ)=w := by
  let S := shell g r
  obtain ⟨γ,hγ⟩ := (shell_pathConnected g hr).joinedIn _ hx _ hw
  let γ' : Path (P x) (⟨w,hShell hw⟩:↥(Dᶜ)) :=
    ⟨⟨fun t=>⟨γ t,hShell (hγ t)⟩,γ.continuous.subtype_mk _⟩,
      Subtype.ext γ.source,Subtype.ext γ.target⟩
  let L := hP.liftPath γ'.toContinuousMap x γ'.source
  have hL (t : unitInterval) : (P (L t):ℂ)∈S := by
    have he := congrArg Subtype.val (congrFun (hP.liftPath_lifts γ'.toContinuousMap x γ'.source) t)
    change (P (L t):ℂ)=γ t at he
    rw [he];exact hγ t
  have hx0 : L 0=x := hP.liftPath_zero γ'.toContinuousMap x γ'.source
  have hj : JoinedIn ((fun z=>(P z:ℂ)) ⁻¹' S) x (L 1) := ⟨⟨L,hx0,rfl⟩,hL⟩
  refine ⟨L 1,?_ ,?_⟩
  · exact (isPreconnected_range L.continuous).subset_connectedComponentIn ⟨0,hx0⟩ (by rintro _ ⟨t,rfl⟩;exact hL t) ⟨1,rfl⟩
  · exact (congrArg Subtype.val (congrFun (hP.liftPath_lifts γ'.toContinuousMap x γ'.source) 1)).trans γ.target

/-- A disk with an actual landing angle and an actual exterior angle has
a canonical frontier angle whose true foot belongs to that same disk.
Finitely many disjoint disk-angle sets are closed, so their individual
boundary points remain boundary points of their union. -/
theorem actual_canonical_foot_each_disk {T : Set ℂ} (X : ActualHullExterior T)
    (hIn : ∀ i,∃ θ : ℝ,X.Ψ (0,θ)∈C i) (hOut : ∀ i,∃ θ : ℝ,X.Ψ (0,θ)∉C i) (i : ι) :
    ∃ a∈canonicalAngles X.Ψ (⋃ j,C j),X.Ψ (0,a)∈C i := by
  let A : ι→Set ℝ := fun j=>boundaryAngles X.Ψ (C j)
  have hAcl (j : ι) : IsClosed (A j) := X.strip.boundaryAngles_closed ((by rw [hE];exact (physical_closedDisk_full_piece (e j)).1.isClosed) : IsClosed (C j))
  have hAneq : A i≠univ := by
    obtain ⟨θ,hθ⟩ := hOut i
    intro h
    have hmem : θ∈A i := h.symm ▸ mem_univ θ
    exact hθ hmem
  obtain ⟨θ,hθ⟩ := nonempty_frontier_iff.2 ⟨(show (A i).Nonempty from hIn i),hAneq⟩
  have hθA : θ∈A i := (hAcl i).frontier_subset hθ
  let O := (⋃ j : {j : ι//j≠i},A j)ᶜ
  have hOo : IsOpen O := (isClosed_iUnion_of_finite fun j : {j : ι//j≠i}=>hAcl j.val).isOpen_compl
  have hθO : θ∈O := by
    intro hh
    obtain ⟨j,hj⟩ := mem_iUnion.1 hh
    exact disjoint_left.1 (hD j.val i j.property) hj hθA
  let B := boundaryAngles X.Ψ (⋃ j,C j)
  have hθB : θ∈B := mem_iUnion.2 ⟨i,hθA⟩
  have hθfront : θ∈frontier B := by
    refine ⟨subset_closure hθB,fun hInt=>?_⟩
    have hN : interior B∩O∈𝓝 θ := (isOpen_interior.inter hOo).mem_nhds ⟨hInt,hθO⟩
    have hSub : interior B∩O⊆A i := by
      intro a ha
      obtain ⟨j,hj⟩ := mem_iUnion.1 (show a∈B from interior_subset ha.1)
      by_cases he : j=i
      · subst j;exact hj
      · exact False.elim (ha.2 (mem_iUnion.2 ⟨⟨j,he⟩,hj⟩))
    exact hθ.2 (mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset hN hSub))
  obtain ⟨a,ha,hSame⟩ := canonical_angle_rep X.strip hθfront
  exact ⟨a,ha,by rw [hSame 0];exact hθA⟩

end
end GeneralMultibrot.PrimitiveDiskShellCoverage


-- NOTICE OF MODIFICATION: Revised for Lean 4.37.1 in this Multibrot formalization. See ported/CHANGES.md.

/- Exact physical inverse disk equivalence across nested true
marked contours. Every fine disk has one old compact inverse core;
there is exactly one fine disk in each old disk, with the same phase,
local covering degree, and primary status. This removes ambiguous
choices in the common cutoff, and ensures an enlarged primary contains
no other thin source disk. -/
module
public import GeneralMultibrot.ActualPrimitiveUniformEndChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualMarkedCover
open GeneralMultibrot.PrimitiveActualBaseMonodromy GeneralMultibrot.PrimitiveActualDiskFibers
open GeneralMultibrot.ActualPrimitiveOriginalCoreComponents GeneralMultibrot.ActualPrimitiveUniformCoreCutoff
open GeneralMultibrot.ActualPrimitiveRefinedEndModels GeneralMultibrot.ActualPrimitiveMarkedRefinement
namespace GeneralMultibrot.ActualPrimitiveRefinedDiskEquivalence
set_option maxHeartbeats 3500000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{M:ℕ→Marked d p c}
local notation "n"=>τ*p
local notation "F"=>(criticalIter d c)^[n]

/-- Different actual level components cannot contain the same
physical point, even when they have the same target phase. -/
lemma actual_level_disjoint {T:Marked d p c}{Y Z:T.level n}(h:Y≠Z):Disjoint Y.val Z.val:=by
  apply disjoint_left.2
  intro x hx hz
  obtain ⟨i,y,hy,hY⟩:=Y.property
  obtain ⟨j,z,hz',hZ⟩:=Z.property
  have hx':x∈connectedComponentIn (T.pre n i) y:=hY ▸ hx
  have hz'':x∈connectedComponentIn (T.pre n j) z:=hZ ▸ hz
  have hij:i=j:=by
    by_contra hn
    have hxi:x∈T.pre n i:=connectedComponentIn_subset (T.pre n i) y hx'
    have hxj:x∈T.pre n j:=connectedComponentIn_subset (T.pre n j) z hz''
    exact disjoint_left.1 (T.Bdisj hn) (show F x∈T.B i from hxi) (show F x∈T.B j from hxj)
  subst j
  apply h
  apply Subtype.ext
  rw [hY,hZ]
  exact (connectedComponentIn_eq hx').trans (connectedComponentIn_eq hz'').symm

/-- Every genuine original core gives the same unique corresponding
fine component, independently of its chosen core anchor. -/
theorem actual_refined_disks_equiv (R:RefiningMarks M)(hd:2≤d)(m:ℕ):
    ∃E:(M 0).level n≃(M m).level n,
      (∀Y,(E Y).val⊆Y.val∧ov (E Y)=ov Y∧
        ((M m).actualTower hd).deg d n (E Y)=((M 0).actualTower hd).deg d n Y∧
        ∀x (hx:x∈originalCore Y),refinedDisk R Y x hx m=E Y)∧
      ∀i,E (((M 0).actualTower hd).prim n i)=((M m).actualTower hd).prim n i:=by
  classical
  choose x hx using fun Y:(M 0).level n=>(actual_original_inverse_core R hd Y).2.2.2.1.nonempty
  let e:(M 0).level n→(M m).level n:=fun Y=>refinedDisk R Y (x Y) (hx Y) m
  have hSub:∀i,(M m).B i⊆(M 0).B i:=fun i=>B_antitone R i (Nat.zero_le m)
  have hC(Y:(M 0).level n)(z:ℂ)(hz:z∈originalCore Y):connectedComponentIn ((M 0).pre n (ov Y)) z=Y.val:=by
    obtain ⟨i,w,hw,hY⟩:=Y.property
    have hi:ov Y=i:=(over_iff hd Y i).2 (by rw [hY];exact actual_marked_iterate_component_onto (M 0) hd n i w hw)
    rw [hi,hY]
    exact (connectedComponentIn_eq (show z∈connectedComponentIn ((M 0).pre n i) w from hY ▸ hz.1)).symm
  have hEsub(Y:(M 0).level n):(e Y).val⊆Y.val:=by
    have hh:=actual_refinement_component_intersection hd hSub n (ov Y) (core_mem R m (ov Y) (hx Y).2)
    change connectedComponentIn ((M m).pre n (ov Y)) (x Y)⊆Y.val
    rw [←hh,hC Y (x Y) (hx Y)]
    exact inter_subset_left
  have hX(Y:(M 0).level n):x Y∈(e Y).val:=mem_connectedComponentIn (core_mem R m (ov Y) (hx Y).2)
  have hinj:Injective e:=by
    intro Y Z hEq
    by_contra hn
    exact disjoint_left.1 (actual_level_disjoint (τ:=τ) hn) ((hx Y).1) (hEsub Z (hEq ▸ hX Y))
  have hsurj:Surjective e:=by
    intro W
    obtain ⟨Y,hY,hA⟩:=actual_refined_disk_has_old_core R hd m W
    exact ⟨Y,hA (x Y) (hx Y)⟩
  let E:=Equiv.ofBijective e ⟨hinj,hsurj⟩
  have hAnchor(Y:(M 0).level n):ov (e Y)=ov Y∧∀z (hz:z∈originalCore Y),refinedDisk R Y z hz m=e Y:=by
    obtain ⟨W,hW,hA⟩:=actual_refined_disk_has_old_core R hd m (e Y)
    have he:W=Y:=hinj (hA (x W) (hx W))
    subst W
    exact ⟨hW.symm,hA⟩
  refine ⟨E,fun Y=>⟨hEsub Y,(hAnchor Y).1,actual_refined_end_degree R hd m _ _ (hAnchor Y).1.symm (hAnchor Y).2,(hAnchor Y).2⟩,?_⟩
  intro i
  let Y:=((M 0).actualTower hd).prim n i
  have hn:((n:ℕ):ZMod p)=0:=by push_cast;simp
  let z:ℂ:=(M m).point i
  have hzM:z∈(M 0).K i:=R.cores m i ▸ (M m).point_mem i
  have hz:z∈originalCore Y:=by
    refine ⟨(M 0).core_primary n i hzM,?_⟩
    rw [over_prim hd i]
    have h:= (M 0).core_iter n i hzM
    rw [hn,add_zero] at h
    exact h
  have he:refinedDisk R Y z hz m=e Y:=(hAnchor Y).2 z hz
  change e Y=((M m).actualTower hd).prim n i
  rw [←he]
  apply Subtype.ext
  change connectedComponentIn ((M m).pre n (ov Y)) z=(M m).primary n i
  rw [show ov Y=i from over_prim hd i,Marked.primary,hn,add_zero] <;> rfl

end GeneralMultibrot.ActualPrimitiveRefinedDiskEquivalence

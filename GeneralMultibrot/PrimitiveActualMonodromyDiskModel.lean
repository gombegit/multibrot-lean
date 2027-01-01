/-
SPDX-License-Identifier: Apache-2.0
Actual full inverse disks labeled by genuine local monodromy orbits
on one physical regular fiber. The branch-free connectedness theorem
recovers the complete disk label, not only its punctured subset.
-/
module
public import GeneralMultibrot.PrimitiveActualMarkedCover

@[expose] public section
open Set Topology Filter Function
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.PrimitiveActualMarkedTower
open GeneralMultibrot.PrimitiveActualRegularCover GeneralMultibrot.PrimitiveActualMarkedCover
open GeneralMultibrot.PrimitiveActualDiskFibers GeneralMultibrot.PrimitivePhysicalTowerDegree
open GeneralMultibrot.ActualMonodromyQA GeneralMultibrot.PrimitiveActualLocalMonodromy
open GeneralMultibrot.PrimitiveLocalGeneratorIndex
open scoped Classical
namespace GeneralMultibrot.PrimitiveActualMonodromyDiskModel
noncomputable section
set_option maxHeartbeats 3000000

variable {d p τ : ℕ} [NeZero p] {c : ℂ} {M : Marked d p c} (O : Outer M)
local notation "F" => criticalIter d c
local notation "n" => τ*p
local notation "HP" => covered (τ:=τ) O

def localSheet (hd : 2≤d) (i : ZMod p) :
    ↥(Sheet (τ:=τ) O) ≃ ↥(π (τ:=τ) O ⁻¹' {(localPoint (τ:=τ) O i : X (τ:=τ) O)}) :=
  (fiberTransport (HP hd) (localPath (τ:=τ) O i).symm).symm

def pos (hd : 2≤d) (i : ZMod p) (a : Sheet (τ:=τ) O) : ℂ :=
  (((localSheet O hd i a : E (τ:=τ) O)):ℂ)

theorem pos_eq (hd : 2≤d) (i : ZMod p) (a : Sheet (τ:=τ) O) :
    F^[n] (pos O hd i a)=((localPoint (τ:=τ) O i : X (τ:=τ) O):ℂ) :=
  congrArg Subtype.val (localSheet O hd i a).2

theorem pos_mem (hd : 2≤d) (i : ZMod p) (a : Sheet (τ:=τ) O) :
    pos O hd i a∈M.pre n i := by
  change F^[n] (pos O hd i a)∈M.B i
  rw [pos_eq]
  exact (localPoint (τ:=τ) O i).2

theorem pos_regular (hd : 2≤d) (i : ZMod p) (a : Sheet (τ:=τ) O) :
    F^[n] (pos O hd i a)∉criticalValueSet d c n :=
  (localSheet O hd i a).val.2.2

def dk (hd : 2≤d) (i : ZMod p) (a : Sheet (τ:=τ) O) : M.level n :=
  ⟨connectedComponentIn (M.pre n i) (pos O hd i a),⟨i,_,pos_mem O hd i a,rfl⟩⟩

/-- True local complete disk is uniquely determined by its regular
component membership. -/
theorem actual_regular_component_iff (hd : 2≤d) (i : ZMod p) (a b : Sheet (τ:=τ) O) :
    ((localSheet O hd i b):E (τ:=τ) O)∈
      connectedComponentIn (π (τ:=τ) O ⁻¹' C (τ:=τ) O i) ((localSheet O hd i a):E (τ:=τ) O) ↔
      pos O hd i b∈(dk O hd i a).val := by
  let ea := (localSheet O hd i a:E (τ:=τ) O)
  let eb := (localSheet O hd i b:E (τ:=τ) O)
  let V := π (τ:=τ) O ⁻¹' C (τ:=τ) O i
  have hea : ea∈V := pos_mem O hd i a
  have heb : eb∈V := pos_mem O hd i b
  change eb∈connectedComponentIn V ea ↔ pos O hd i b∈connectedComponentIn (M.pre n i) (pos O hd i a)
  constructor
  · intro hb
    let f : E (τ:=τ) O → ℂ := Subtype.val
    have hmaps : MapsTo f V (M.pre n i) := fun z hz=>hz
    have hsubset : f '' connectedComponentIn V ea⊆M.pre n i :=
      by rintro _ ⟨z,hz,he⟩;rw [←he];exact hmaps (connectedComponentIn_subset V ea hz)
    exact ((isPreconnected_connectedComponentIn.image f continuous_subtype_val.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hea)) hsubset) (mem_image_of_mem _ hb)
  · intro hb
    let D := connectedComponentIn (M.pre n i) (pos O hd i a)
    let R := D \ (F^[n] ⁻¹' criticalValueSet d c n)
    have hPC : IsPathConnected R := actual_regular_disk_connected M hd n i _ (pos_mem O hd i a)
    have haR : pos O hd i a∈R := ⟨mem_connectedComponentIn (pos_mem O hd i a),pos_regular O hd i a⟩
    have hbR : pos O hd i b∈R := ⟨hb,pos_regular O hd i b⟩
    obtain ⟨γ,hγ⟩ := hPC.joinedIn _ haR _ hbR
    have hγE (t : unitInterval) : γ t∈regularSource (d:=d) c n O.U := by
      refine ⟨O.inside i ((connectedComponentIn_subset (M.pre n i) (pos O hd i a)) (hγ t).1), (hγ t).2⟩
    let Γ : Path ea eb :=
      ⟨⟨fun t=>⟨γ t,hγE t⟩,γ.continuous.subtype_mk _⟩,Subtype.ext γ.source,Subtype.ext γ.target⟩
    have hΓ : JoinedIn V ea eb := ⟨Γ,fun t=>connectedComponentIn_subset (M.pre n i) (pos O hd i a) (hγ t).1⟩
    exact ((isPathConnected_pathComponentIn hea).isConnected.isPreconnected.subset_connectedComponentIn
      (mem_pathComponentIn_self hea) pathComponentIn_subset) hΓ

/-- Actual local subgroup orbits are precisely the true complete
inverse disk labels. -/
theorem dk_eq (hd : 2≤d) (i : ZMod p) (a b : Sheet (τ:=τ) O) :
    dk O hd i a=dk O hd i b ↔ b∈MulAction.orbit (localGroup (τ:=τ) O hd i) a := by
  have hOpen : IsOpen (regularSource (d:=d) c n O.U) :=
    (O.Uopen.sdiff ((Set.finite_Icc 1 n).image (criticalOrbit d c)).isClosed).preimage
      (Marked.iterate_proper (c:=c) hd n).continuous
  letI : LocallyPathConnectedSpace (E (τ:=τ) O) := hOpen.locallyPathConnectedSpace
  rw [show localGroup (τ:=τ) O hd i=commonLocal (HP hd) (localPoint (τ:=τ) O i)
    (localPath (τ:=τ) O i) from rfl,commonLocal_orbit_iff_component (HP hd) (Copen (τ:=τ) O i)]
  change dk O hd i a=dk O hd i b ↔
    ((localSheet O hd i b):E (τ:=τ) O)∈
      connectedComponentIn (π (τ:=τ) O ⁻¹' C (τ:=τ) O i) ((localSheet O hd i a):E (τ:=τ) O)
  rw [actual_regular_component_iff O hd i a b]
  constructor
  · intro h
    rw [h]
    exact mem_connectedComponentIn (pos_mem O hd i b)
  · intro h
    exact Subtype.ext (connectedComponentIn_eq h)

/-- Every actual unpunctured inverse component has a genuine
transported regular sheet. -/
theorem dk_surj_of_phase (hd : 2≤d) (i : ZMod p) (x : ℂ) (hx : x∈M.pre n i) :
    ∃ a : Sheet (τ:=τ) O,(dk O hd i a).val=connectedComponentIn (M.pre n i) x := by
  let y := localPoint (τ:=τ) O i
  have hy : (y.val:ℂ)∈M.B i := y.2
  obtain ⟨z,hz,hzy⟩ : (y.val:ℂ)∈F^[n] '' connectedComponentIn (M.pre n i) x :=
    (actual_marked_iterate_component_onto M hd n i x hx).symm ▸ hy
  have hzE : z∈regularSource (d:=d) c n O.U := by
    change F^[n] z∈regularTarget (d:=d) c n O.U
    rw [hzy]
    exact y.val.2
  let b : (π (τ:=τ) O) ⁻¹' {(y:X (τ:=τ) O)} :=
    ⟨⟨z,hzE⟩,Subtype.ext hzy⟩
  let a := (localSheet O hd i).symm b
  refine ⟨a,?_⟩
  change connectedComponentIn (M.pre n i) (pos O hd i a)=connectedComponentIn (M.pre n i) x
  have hpos : pos O hd i a=z := by
    unfold pos a
    rw [(localSheet O hd i).apply_symm_apply]
  rw [hpos]
  exact (connectedComponentIn_eq hz).symm

/-- The source degree is the actual number of sheets in the entire
inverse disk. This exact equivalence transports the finite orbit
to its physical iterate fiber, including all regular sheets. -/
def orbitEquivFiber (hd : 2≤d) (i : ZMod p) (a : Sheet (τ:=τ) O) :
    ↥(MulAction.orbit (localGroup (τ:=τ) O hd i) a) ≃
    {z : ℂ // z∈(dk O hd i a).val ∧ F^[n] z=((localPoint (τ:=τ) O i:X (τ:=τ) O):ℂ)} where
  toFun b := ⟨pos O hd i b.val,by
    have he := (dk_eq O hd i a b.val).2 b.2
    rw [he]
    exact mem_connectedComponentIn (pos_mem O hd i b.val),pos_eq O hd i b.val⟩
  invFun z := by
    let y := localPoint (τ:=τ) O i
    have hzE : z.val∈regularSource (d:=d) c n O.U := by
      change F^[n] z.val∈regularTarget (d:=d) c n O.U
      rw [z.2.2];exact y.val.2
    let b : (π (τ:=τ) O) ⁻¹' {(y:X (τ:=τ) O)} := ⟨⟨z.val,hzE⟩,Subtype.ext z.2.2⟩
    let q := (localSheet O hd i).symm b
    have hpos : pos O hd i q=z.val := by
      unfold pos q
      rw [(localSheet O hd i).apply_symm_apply]
    refine ⟨q,(dk_eq O hd i a q).1 (Subtype.ext ?_)⟩
    change connectedComponentIn (M.pre n i) (pos O hd i a)=connectedComponentIn (M.pre n i) (pos O hd i q)
    rw [hpos]
    exact connectedComponentIn_eq z.2.1
  left_inv b := by
    apply Subtype.ext
    apply (localSheet O hd i).injective
    rw [(localSheet O hd i).apply_symm_apply]
    rfl
  right_inv z := by
    apply Subtype.ext
    change pos O hd i ((localSheet O hd i).symm _)=z.val
    unfold pos
    rw [(localSheet O hd i).apply_symm_apply]

end
end GeneralMultibrot.PrimitiveActualMonodromyDiskModel

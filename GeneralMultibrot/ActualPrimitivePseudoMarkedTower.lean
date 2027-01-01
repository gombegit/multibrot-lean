/- Literal corrected-map marked component tower with actual
one-step fiber cardinality. The same degree-d polynomial cell
geometry is transported by the true ambient homeomorphism φ. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoPhysicalTower
public import GeneralMultibrot.ActualPrimitivePseudoCoreParts
public import GeneralMultibrot.ActualPrimitiveGenericInverseCutoff
public import GeneralMultibrot.ActualPrimitiveAdmissibleSourceDisk
public import GeneralMultibrot.FatouComponentCover
@[expose] public section
noncomputable section
open Set Topology Filter Metric Function
open GeneralMultibrot
open GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.ActualPrimitiveAdmissibleSourceDisk
open GeneralMultibrot.ActualPrimitivePseudoPhysicalTower GeneralMultibrot.ActualPrimitivePseudoCoreParts
open GeneralMultibrot.ActualPrimitivePseudoRegularCover
open GeneralMultibrot.ActualPrimitiveGenericInverseCutoff
open scoped Classical
namespace GeneralMultibrot.ActualPrimitivePseudoMarkedTower
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_pseudo_preimage_component_local_card {d:ℕ}(hd:2≤d)(c:ℂ)(φ:ℂ≃ₜℂ)(hφ0:φ 0=0)
    {V:Set ℂ}(hVo:IsOpen V)(hV:IsPreconnected V)(hVb:Bornology.IsBounded V)
    (hVf:IsPreconnected Vᶜ){x y:ℂ}(hx: (criticalIter d c∘φ) x∈V)(hy:y∈V)(hyc:y≠c):
    Nat.card {z:ℂ//z∈connectedComponentIn ((criticalIter d c∘φ)⁻¹'V) x∧(criticalIter d c∘φ) z=y}
      =if (0:ℂ)∈connectedComponentIn ((criticalIter d c∘φ)⁻¹'V) x then d else 1:=by
  let F:=criticalIter d c∘φ
  let U:=connectedComponentIn (F⁻¹'V) x
  have hF:=actual_pseudo_proper_for_parts hd c φ
  have hFo:=actual_pseudo_open_for_parts hd c φ
  have hU:U⊆F⁻¹'V:=connectedComponentIn_subset _ _
  have hOnto:F ''U=V:=actual_open_component_onto hF hFo hVo hV hx
  have hZero:F 0=c:=by
    change criticalIter d c (φ 0)=c
    rw[hφ0,GeneralMultibrot.PolynomialCovering.criticalIter_zero (by omega)]
  have hUnique(z:ℂ)(hz:F z=c):z=0:=by
    have h:(φ z)^d=0:=by change (φ z)^d+c=c at hz;linear_combination hz
    exact φ.injective (((pow_eq_zero_iff (by omega:d≠0)).1 h).trans hφ0.symm)
  have hZ:(0:ℂ)∈U↔c∈V:=by
    constructor
    · intro h;have :=hU h;change F 0∈V at this;rwa[hZero] at this
    · intro h
      obtain ⟨z,hz,he⟩:c∈F ''U:=hOnto.symm▸h
      rw[hUnique z he] at hz
      exact hz
  by_cases hc:c∈V
  · have hu:U=F⁻¹'V:=by
      refine hU.antisymm ?_
      intro z hz
      obtain ⟨w,hw,he⟩:c∈F ''connectedComponentIn (F⁻¹'V) z:=by
        rw[actual_open_component_onto hF hFo hVo hV hz];exact hc
      rw[hUnique w he] at hw
      have hEq:connectedComponentIn (F⁻¹'V) z=U:=
        (connectedComponentIn_eq hw).trans (connectedComponentIn_eq (hZ.2 hc)).symm
      exact hEq▸mem_connectedComponentIn hz
    change Nat.card {z:ℂ//z∈U∧F z=y}=(if 0∈U then d else 1)
    rw[if_pos (hZ.2 hc)]
    let E:{z:ℂ//z∈U∧F z=y}≃{z:ℂ//F z=y}:=
      {toFun:=fun z=>⟨z,z.2.2⟩,invFun:=fun z=>⟨z,by rw[hu];change F z.val∈V;rw[z.2];exact hy,z.2⟩,
       left_inv:=fun z=>Subtype.ext rfl,right_inv:=fun z=>Subtype.ext rfl}
    rw[Nat.card_congr E]
    exact actual_pseudo_noncritical_fiber_card (by omega:0<d) c φ hyc
  · obtain ⟨z,hz,he⟩:y∈F ''U:=hOnto.symm▸hy
    have hI:InjOn F U:=by
      intro a ha b hb hEq
      have hUo:IsOpen U:=(hVo.preimage hF.continuous).connectedComponentIn
      have hPath:IsPathConnected U:=hUo.isConnected_iff_isPathConnected.mp
        ⟨⟨a,ha⟩,isPreconnected_connectedComponentIn⟩
      let J:=hPath.joinedIn a ha b hb
      let γ:Path (φ a) (φ b):=J.somePath.map φ.continuous
      have heq:(φ a)^d=(φ b)^d:=by change (φ a)^d+c=(φ b)^d+c at hEq;exact add_right_cancel hEq
      apply φ.injective
      exact GeneralMultibrot.FatouComponentCover.power_lift_closed_of_full (by omega:0<d) hVb hVf hc γ heq
        (fun t=>show F (J.somePath t)∈V from hU (J.somePath_mem t))
    change Nat.card {w:ℂ//w∈U∧F w=y}=(if 0∈U then d else 1)
    rw[if_neg (fun h=>hc (hZ.1 h))]
    let E:{w:ℂ//w∈U∧F w=y}≃Unit:=
      ⟨fun _=>(),fun _=>⟨z,hz,he⟩,fun w=>Subtype.ext (hI hz w.2.1 (he.trans w.2.2.symm)),fun _=>rfl⟩
    exact (Nat.card_congr E).trans (by simp)

structure PseudoMarked (d p : ℕ) (c : ℂ) (φ:ℂ≃ₜℂ) where
  φ0:φ 0=0
  B : ZMod p→Set ℂ
  K : ZMod p→Set ℂ
  Bopen : ∀ i,IsOpen (B i)
  Bbounded : ∀ i,Bornology.IsBounded (B i)
  Bfull : ∀ i,IsPreconnected (B i)ᶜ
  Bconn : ∀ i,IsPreconnected (B i)
  Bdisj : Pairwise (Disjoint on B)
  Kconn : ∀ i,IsConnected (K i)
  Ksub : ∀ i,K i⊆B i
  Kmap : ∀ i,MapsTo ((criticalIter d c∘φ)) (K i) (K (i+1))
  zero : (0:ℂ)∈K 0

namespace PseudoMarked
variable {d p : ℕ} [NeZero p] {c : ℂ} {φ:ℂ≃ₜℂ} (M : PseudoMarked d p c φ)
local notation "F" => (criticalIter d c∘φ)
def pre (n : ℕ) (i : ZMod p) : Set ℂ := F^[n] ⁻¹' M.B i

theorem core_iter (n : ℕ) (j : ZMod p) : MapsTo (F^[n]) (M.K j) (M.K (j+(n:ZMod p))) := by
  induction n generalizing j with
  | zero => intro x hx;simpa using hx
  | succ n ih =>
    intro x hx
    rw [iterate_succ_apply]
    have h := ih (j+1) (M.Kmap j hx)
    simpa [Nat.cast_succ,add_assoc,add_comm,add_left_comm] using h

lemma core_pre (n : ℕ) (j : ZMod p) :
    M.K j⊆M.pre n (j+(n:ZMod p)) := fun _ hz=>M.Ksub _ (M.core_iter n j hz)

def point (j : ZMod p) : ℂ := (M.Kconn j).nonempty.choose
lemma point_mem (j : ZMod p) : M.point j∈M.K j := (M.Kconn j).nonempty.choose_spec

def level (n : ℕ) : Set (Set ℂ) :=
  {U | ∃ i : ZMod p, ∃ x∈M.pre n i,U=connectedComponentIn (M.pre n i) x}

def primary (n : ℕ) (j : ZMod p) : Set ℂ :=
  connectedComponentIn (M.pre n (j+(n:ZMod p))) (M.point j)

lemma primary_mem (n : ℕ) (j : ZMod p) : M.primary n j∈M.level n :=
  ⟨_,_,M.core_pre n j (M.point_mem j),rfl⟩

lemma core_primary (n : ℕ) (j : ZMod p) : M.K j⊆M.primary n j :=
  (M.Kconn j).isPreconnected.subset_connectedComponentIn (M.point_mem j) (M.core_pre n j)

lemma primary_pre (n : ℕ) (j : ZMod p) : M.primary n j⊆M.pre n (j+(n:ZMod p)) :=
  connectedComponentIn_subset _ _

lemma primary_inj (n : ℕ) : Injective (M.primary n) := by
  intro i j h
  have hXi := M.primary_pre n i (M.core_primary n i (M.point_mem i))
  have hXj := M.primary_pre n j (h ▸ M.core_primary n i (M.point_mem i))
  by_contra hne
  have hp : i+(n:ZMod p)≠j+(n:ZMod p) := fun he=>hne (add_right_cancel he)
  exact Set.disjoint_left.1 (M.Bdisj hp) hXi hXj

variable (hd : 2≤d)
include hd in
lemma iterate_proper (n : ℕ) : IsProperMap (F^[n]) := by
  induction n with
  | zero=>exact isProperMap_id
  | succ n ih=>
    rw [iterate_succ]
    exact ih.comp (actual_pseudo_proper_for_parts hd c φ)

include hd in
lemma iterate_open (n : ℕ) : IsOpenMap (F^[n]) := by
  induction n with
  | zero=>intro U hU;simpa using hU
  | succ n ih=>rw [iterate_succ];exact ih.comp (actual_pseudo_open_for_parts hd c φ)

include hd in
lemma pre_open (n : ℕ) (i : ZMod p) : IsOpen (M.pre n i) :=
  (M.Bopen i).preimage (iterate_proper (c:=c) (φ:=φ) hd n).continuous

include hd in
theorem parent_component (n : ℕ) (i : ZMod p) (x : ℂ) (hx : x∈M.pre (n+1) i) :
    connectedComponentIn (M.pre (n+1) i) x =
      connectedComponentIn (F ⁻¹' connectedComponentIn (M.pre n i) (F x)) x := by
  let U := connectedComponentIn (M.pre (n+1) i) x
  let V := connectedComponentIn (M.pre n i) (F x)
  have hpre : F ⁻¹' M.pre n i=M.pre (n+1) i := by simp only [pre,←preimage_comp,iterate_succ]
  have hxU : x∈U := mem_connectedComponentIn hx
  have hFx : F x∈M.pre n i := by rw [←hpre] at hx;exact hx
  have hIm : F '' U⊆V :=
    (isPreconnected_connectedComponentIn.image _ ((actual_pseudo_proper_for_parts hd c φ).continuous.continuousOn)).subset_connectedComponentIn
      (mem_image_of_mem _ hxU) (by
        rintro _ ⟨z,hz,rfl⟩
        have h := connectedComponentIn_subset (M.pre (n+1) i) x hz
        change z∈M.pre (n+1) i at h
        rw [←hpre] at h
        exact h)
  have h₁ : U⊆connectedComponentIn (F ⁻¹' V) x :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn hxU
      (fun z hz=>hIm (mem_image_of_mem _ hz))
  have h₂ : connectedComponentIn (F ⁻¹' V) x⊆U := by
    change connectedComponentIn (F ⁻¹' V) x⊆connectedComponentIn (M.pre (n+1) i) x
    rw [←hpre]
    exact connectedComponentIn_mono _ (preimage_mono (connectedComponentIn_subset _ _))
  exact h₁.antisymm h₂

include hd in
theorem actual_parent_image (n : ℕ) (i : ZMod p) (x : ℂ) (hx : x∈M.pre (n+1) i) :
    F '' connectedComponentIn (M.pre (n+1) i) x = connectedComponentIn (M.pre n i) (F x) := by
  rw [M.parent_component hd n i x hx]
  have hpre : F ⁻¹' M.pre n i=M.pre (n+1) i := by simp only [pre,←preimage_comp,iterate_succ]
  have hFx : F x∈M.pre n i := by rw [←hpre] at hx;exact hx
  exact actual_open_component_onto (actual_pseudo_proper_for_parts hd c φ) (actual_pseudo_open_for_parts hd c φ) ((M.pre_open hd n i).connectedComponentIn)
    isPreconnected_connectedComponentIn (mem_connectedComponentIn hFx)

include hd in
lemma parent_level (n : ℕ) (U : M.level (n+1)) : F '' U.val∈M.level n := by
  obtain ⟨i,x,hx,hU⟩ := U.property
  have hFx : F x∈M.pre n i := by
    change F^[n] (F x)∈M.B i
    simpa only [pre,mem_preimage,iterate_succ_apply] using hx
  refine ⟨i,F x,hFx,?_⟩
  rw [hU,M.actual_parent_image hd n i x hx]

include hd in
theorem primary_parent (n : ℕ) (j : ZMod p) : F '' M.primary (n+1) j=M.primary n (j+1) := by
  unfold primary
  rw [M.actual_parent_image hd n _ _ (M.core_pre (n+1) j (M.point_mem j))]
  have hidx : j+((n+1:ℕ):ZMod p)=(j+1)+(n:ZMod p) := by simp [Nat.cast_succ,add_assoc,add_comm,add_left_comm]
  rw [hidx]
  have hmem : F (M.point j)∈M.primary n (j+1) :=
    M.core_primary n (j+1) (M.Kmap j (M.point_mem j))
  exact (connectedComponentIn_eq hmem).symm

theorem zero_iff_primary {n : ℕ} (U : M.level n) : (0:ℂ)∈U.val↔U.val=M.primary n 0 := by
  constructor
  · intro h0
    obtain ⟨i,x,hx,hU⟩ := U.property
    have ha : F^[n] 0∈M.B i := (connectedComponentIn_subset (M.pre n i) x) (hU ▸ h0)
    have hb : F^[n] 0∈M.B (0+(n:ZMod p)) := M.core_pre n 0 M.zero
    have hi : i=0+(n:ZMod p) := by by_contra hne;exact Set.disjoint_left.1 (M.Bdisj hne) ha hb
    have h1 : U.val=connectedComponentIn (M.pre n i) 0 :=
      hU.trans (connectedComponentIn_eq (hU ▸ h0))
    have h2 : M.primary n 0=connectedComponentIn (M.pre n (0+(n:ZMod p))) 0 :=
      connectedComponentIn_eq (M.core_primary n 0 M.zero)
    rw [h1,hi,←h2]
  · intro h
    rw [h]
    exact M.core_primary n 0 M.zero

include hd in
lemma level_geometry (n : ℕ) (U : M.level n) :
    IsOpen U.val∧Bornology.IsBounded U.val∧IsPreconnected U.valᶜ∧IsPreconnected U.val := by
  obtain ⟨i,x,hx,hU⟩ := U.property
  have hb : Bornology.IsBounded (connectedComponentIn (M.pre n i) x) := by
    have hC := (iterate_proper (c:=c) (φ:=φ) hd n).isCompact_preimage (M.Bbounded i).isCompact_closure
    exact hC.isBounded.subset ((connectedComponentIn_subset _ _).trans (preimage_mono subset_closure))
  have hf := actual_open_preimage_component_full (iterate_proper (c:=c) (φ:=φ) hd n).continuous
    (iterate_open (c:=c) (φ:=φ) hd n) (M.Bopen i) (M.Bbounded i) (M.Bfull i) hb
  rw [hU]
  exact ⟨(M.pre_open hd n i).connectedComponentIn,hb,hf,isPreconnected_connectedComponentIn⟩

abbrev actualTower : Tower p where
  C n := M.level n
  f n U := ⟨F '' U.val,M.parent_level hd n U⟩
  prim n j := ⟨M.primary n j,M.primary_mem n j⟩
  prim_inj n := fun i j h=>M.primary_inj n (congrArg Subtype.val h)
  f_prim n j := Subtype.ext (M.primary_parent hd n j)

include hd in
def actualPhysicalTower : PseudoPhysicalTower d p c F where
  zeroValue:=by change criticalIter d c (φ 0)=c;rw[M.φ0,GeneralMultibrot.PolynomialCovering.criticalIter_zero (by omega)]
  finiteFiber:=fun n y=>actual_pseudo_finite_for_parts (by omega:0<d) n (finite_singleton y)
  tower := M.actualTower hd
  cell _ U := U.val
  f_maps _ _ := fun z hz=>mem_image_of_mem _ hz
  local_card n U y hy hne := by
    let V : M.level n := (M.actualTower hd).f n U
    obtain ⟨i,x,hx,hU⟩ := U.property
    have hV : V.val = connectedComponentIn (M.pre n i) (F x) := by
      change F '' U.val=_
      rw [hU,M.actual_parent_image hd n i x hx]
    have hComp : U.val=connectedComponentIn (F ⁻¹' V.val) x := by
      rw [hU,hV,M.parent_component hd n i x hx]
    have hX : F x∈V.val := by rw [hV];exact mem_connectedComponentIn (by
      change F^[n] (F x)∈M.B i
      simpa only [pre,mem_preimage,iterate_succ_apply] using hx)
    have hY : y∈V.val := hy
    have ⟨hVo,hVb,hVf,hVc⟩ := M.level_geometry hd n V
    have hh := actual_pseudo_preimage_component_local_card hd c φ M.φ0 hVo hVc hVb hVf hX hY hne
    have hEq0 : (0:ℂ)∈U.val↔U=(M.actualTower hd).prim (n+1) 0 := by
      rw [M.zero_iff_primary U]
      constructor
      · intro h;exact Subtype.ext h
      · intro h;exact congrArg Subtype.val h
    have heq : Nat.card {z:ℂ // z∈U.val∧F z=y}=
        Nat.card {z:ℂ // z∈connectedComponentIn (F ⁻¹' V.val) x∧F z=y} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _=>by rw [hComp])
    rw [heq,hh]
    by_cases h0 : U=(M.actualTower hd).prim (n+1) 0
    · have hm : (0:ℂ)∈connectedComponentIn (F ⁻¹' V.val) x := hComp ▸ hEq0.2 h0
      simp [h0,hm]
    · have hm : (0:ℂ)∉connectedComponentIn (F ⁻¹' V.val) x := fun h=>h0 (hEq0.1 (hComp.symm ▸ h))
      simp [h0,hm]

include hd in
theorem actual_iterate_component_onto (n:ℕ)(i:ZMod p)(x:ℂ)(hx:x∈M.pre n i):
    F^[n] ''connectedComponentIn (M.pre n i) x=M.B i:=
  actual_open_component_onto (iterate_proper (c:=c) (φ:=φ) hd n) (iterate_open (c:=c) (φ:=φ) hd n)
    (M.Bopen i) (M.Bconn i) hx

def «over» {n:ℕ}(W:M.level n):ZMod p:=W.property.choose

include hd in
theorem actual_over_iff {n:ℕ}(W:M.level n)(i:ZMod p):M.over W=i↔F^[n] ''W.val=M.B i:=by
  obtain ⟨x,hx,hW⟩:=W.property.choose_spec
  have hIm:F^[n] ''W.val=M.B (M.over W):=by
    rw[hW]
    exact M.actual_iterate_component_onto hd n _ _ hx
  constructor
  · intro he;rw[←he];exact hIm
  · intro he
    by_contra hn
    have hEq:M.B (M.over W)=M.B i:=hIm.symm.trans he
    have hz:=M.Ksub (M.over W) (M.point_mem (M.over W))
    exact disjoint_left.1 (M.Bdisj hn) hz (hEq▸hz)

include hd in
theorem actual_level_finite(n:ℕ):Finite (M.level n):=by
  let y:=M.point
  let J:=Σ i:ZMod p,{z:ℂ//F^[n] z=y i}
  letI(i:ZMod p):Finite {z:ℂ//F^[n] z=y i}:=(actual_pseudo_finite_for_parts (by omega:0<d) n (finite_singleton (y i))).to_subtype
  letI:Finite J:=inferInstance
  let f:J→M.level n:=fun a=>⟨connectedComponentIn (M.pre n a.1) a.2.val,
    a.1,a.2.val,by change F^[n] a.2.val∈M.B a.1;rw[a.2.2];exact M.Ksub _ (M.point_mem _),rfl⟩
  apply Finite.of_surjective f
  intro W
  obtain ⟨i,x,hx,hW⟩:=W.property
  obtain ⟨z,hz,he⟩:=show y i∈F^[n] ''connectedComponentIn (M.pre n i) x from
    (M.actual_iterate_component_onto hd n i x hx).symm▸M.Ksub i (M.point_mem i)
  refine ⟨⟨i,⟨z,he⟩⟩,Subtype.ext ?_⟩
  change connectedComponentIn (M.pre n i) z=W.val
  exact (connectedComponentIn_eq hz).symm.trans hW.symm

end PseudoMarked
end GeneralMultibrot.ActualPrimitivePseudoMarkedTower

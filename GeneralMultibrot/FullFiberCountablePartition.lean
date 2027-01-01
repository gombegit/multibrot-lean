/-
Sierpinski's countable closed partition theorem, in the planar compact
continuum form needed for parameter ray-pair fibers. This proof uses
the checked boundary-bumping theorem and nested compactness, and has
no local-connectedness hypothesis on the continuum.
-/
module
public import GeneralMultibrot.TauCeti.Topology.ConnectedComponents
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
open TauCeti
namespace GeneralMultibrot.FullFiberCountablePartition

set_option maxHeartbeats 2500000

/- Exact boundary-bumping proof from the released user-provided
   ActualNoDecorationBoundaryBumping.lean, retained here as a private
   helper so this new pure-topology file requires no extra project
   object build just to run a direct source check. Preserve the
   released LICENSE/provenance. -/
private theorem compact_boundary_bumping
    {K S:Set ℂ}(hK:IsCompact K)(hConn:IsPreconnected K)(hS:IsClosed S)
    (hMeet:(K∩S).Nonempty){x:ℂ}(hx:x∈K\S):
    ∃h∈K∩S,h∈closure (connectedComponentIn (K\S) x):=by
  let X:=connectedComponentIn (K\S) x
  have hxX:x∈X:=mem_connectedComponentIn hx
  have hXK:X⊆K:=(connectedComponentIn_subset _ _).trans (fun _ hz=>hz.1)
  have hClK:closure X⊆K:=closure_minimal hXK hK.isClosed
  by_contra! hBad
  have hAvoid:closure X⊆Sᶜ:=by
    intro z hz hzS
    exact hBad z ⟨hClK hz,hzS⟩ hz
  have hXeq:closure X=X:=by
    apply subset_antisymm _ subset_closure
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure hxX) (fun z hz=>⟨hClK hz,hAvoid hz⟩)
  have hXc:IsCompact X:=hXeq ▸ hK.of_isClosed_subset isClosed_closure hClK
  obtain ⟨O,hOo,hXO,hOCl,hOc⟩:=exists_open_between_and_isCompact_closure hXc hS.isOpen_compl
    (hXeq ▸ hAvoid)
  let B:=K∩closure O
  have hBc:IsCompact B:=hK.inter_right isClosed_closure
  have hxB:x∈B:=⟨hx.1,subset_closure (hXO hxX)⟩
  have hBX:B⊆K\S:=fun z hz=>⟨hz.1,hOCl hz.2⟩
  have hXeqB:connectedComponentIn B x=X:=
    (connectedComponentIn_mono x hBX).antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn hxX
        (fun z hz=>⟨hXK hz,subset_closure (hXO hz)⟩))
  letI:CompactSpace B:=isCompact_iff_compactSpace.1 hBc
  let b:B:=⟨x,hxB⟩
  have hImage:((↑):B→ℂ) '' connectedComponent b=X:=by
    rw[←connectedComponentIn_eq_image hxB,hXeqB]
  obtain ⟨T,hT,hBT,hTO⟩:=TauCeti.exists_isClopen_between_connectedComponent b
    (hOo.preimage continuous_subtype_val) (fun z hz=>hXO (hImage ▸ mem_image_of_mem _ hz))
  let C:Set ℂ:=((↑):B→ℂ) ''T
  have hCc:IsCompact C:=hT.isClosed.isCompact.image continuous_subtype_val
  have hCK:C⊆K:=by rintro _ ⟨z,_,rfl⟩;exact z.2.1
  have hCO:C⊆O:=by rintro _ ⟨z,hz,rfl⟩;exact hTO hz
  have hxC:x∈C:=⟨b,hBT mem_connectedComponent,rfl⟩
  obtain ⟨V,hVo,hVT⟩:=isOpen_induced_iff.1 hT.isOpen
  have hCeq:C=K∩(O∩V):=by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨w.2.1,hTO hw,?_⟩
      exact (show w∈((↑):B→ℂ)⁻¹'V by rwa[hVT])
    · rintro ⟨hzK,hzO,hzV⟩
      let w:B:=⟨z,hzK,subset_closure hzO⟩
      refine ⟨w,?_,rfl⟩
      rw[←hVT]
      exact hzV
  have hCov:K⊆(O∩V)∪Cᶜ:=by
    intro z hz
    by_cases h:z∈C
    · exact Or.inl (hCeq ▸ h).2
    · exact Or.inr h
  have hDis:K∩((O∩V)∩Cᶜ)=∅:=by
    rw[eq_empty_iff_forall_notMem]
    rintro z ⟨h,h',hn⟩
    exact hn (hCeq.symm ▸ ⟨h,h'⟩)
  rcases (isPreconnected_iff_subset_of_disjoint.1 hConn) (O∩V) Cᶜ (hOo.inter hVo)
    hCc.isClosed.isOpen_compl hCov hDis with h|h
  · obtain ⟨z,hzK,hzS⟩:=hMeet
    exact (hOCl (subset_closure (h hzK).1)) hzS
  · exact h (hx.1) hxC



/-- A nonempty compact preconnected set covered by countably many
pairwise disjoint closed sets lies wholly in one of those sets.
Empty pieces are permitted. -/
theorem exists_subset_one_of_countable_closed_partition {K : Set ℂ}
    (hK : IsCompact K) (hConn : IsPreconnected K) (hN : K.Nonempty)
    (C : ℕ → Set ℂ) (hC : ∀ n,IsClosed (C n))
    (hDis : ∀ m n,m≠n → Disjoint (C m) (C n))
    (hCov : K ⊆ ⋃ n,C n) : ∃ n,K⊆C n := by
  classical
  by_contra hNot
  have hNot' : ∀ n, ¬ K⊆C n := fun n hn => hNot ⟨n,hn⟩
  let P : Set ℂ → Prop := fun X =>
    X⊆K ∧ IsCompact X ∧ IsPreconnected X ∧ ∀ n, ¬ X⊆C n
  have hStart : P K := ⟨subset_rfl,hK,hConn,hNot'⟩
  have step (X : Set ℂ) (hX : P X) (n : ℕ) :
      ∃ Y : Set ℂ,P Y ∧ Y⊆X ∧ Disjoint Y (C n) := by
    have hNX := hX.2.2.2 n
    obtain ⟨x,hx,hxn⟩ : ∃ x∈X,x∉C n := by
      by_contra! h
      exact hNX h
    obtain ⟨j,hxj⟩ := mem_iUnion.1 (hCov (hX.1 hx))
    have hjn : j≠n := fun he=>hxn (he ▸ hxj)
    by_cases hE : Disjoint X (C n)
    · exact ⟨X,hX,subset_rfl,hE⟩
    have hMeet : (X∩C n).Nonempty := by
      by_contra h
      exact hE (Set.disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h))
    obtain ⟨u,hu⟩ := hMeet
    have hD : Disjoint (X∩C n) (X∩C j) :=
      (hDis n j hjn.symm).mono inter_subset_right inter_subset_right
    obtain ⟨O,V,hO,hV,hNO,hJV,hOV⟩ :=
      SeparatedNhds.of_isCompact_isCompact
        (hX.2.1.inter_right (hC n)) (hX.2.1.inter_right (hC j)) hD
    have hOCV : Disjoint (closure O) V := hOV.closure_left hV
    let S := closure O
    have hMeetS : (X ∩ S).Nonempty := ⟨u,hu.1,subset_closure (hNO hu)⟩
    have hxS : x∉S := fun h => disjoint_left.1 hOCV h (hJV ⟨hx,hxj⟩)
    let W := connectedComponentIn (X\S) x
    let Y := closure W
    have hxW : x∈W := mem_connectedComponentIn ⟨hx,hxS⟩
    have hWX : W⊆X := (connectedComponentIn_subset _ _).trans sdiff_subset
    have hYX : Y⊆X := closure_minimal hWX hX.2.1.isClosed
    have hYc : IsCompact Y := hX.2.1.of_isClosed_subset isClosed_closure hYX
    have hYpre : IsPreconnected Y := isPreconnected_connectedComponentIn.closure
    have hWYoff : Y⊆Oᶜ := closure_minimal (fun z hz ho =>
      (connectedComponentIn_subset _ _ hz).2 (subset_closure ho)) hO.isClosed_compl
    have hYn : Disjoint Y (C n) := disjoint_left.2 fun z hz hzn =>
      hWYoff hz (hNO ⟨hYX hz,hzn⟩)
    obtain ⟨y,hyX,hyY⟩ :=
      compact_boundary_bumping hX.2.1 hX.2.2.1
        (isClosed_closure (s:=O)) hMeetS (show x∈X\S from ⟨hx,hxS⟩)
    have hyNotj : y∉C j := fun hyj => disjoint_left.1 hOCV hyX.2 (hJV ⟨hyX.1,hyj⟩)
    have hYP : P Y := by
      refine ⟨hYX.trans hX.1,hYc,hYpre,?_⟩
      intro k hk
      have hxk : x∈C k := hk (subset_closure hxW)
      have hkj : k=j := by
        by_contra h
        exact disjoint_left.1 (hDis k j h) hxk hxj
      subst k
      exact hyNotj (hk hyY)
    exact ⟨Y,hYP,hYX,hYn⟩
  let next : ℕ → {X : Set ℂ // P X} → {X : Set ℂ // P X} :=
    fun n X => ⟨Classical.choose (step X.val X.property n),
      (Classical.choose_spec (step X.val X.property n)).1⟩
  have hnext (n : ℕ) (X : {X : Set ℂ // P X}) :
      (next n X).val⊆X.val ∧ Disjoint (next n X).val (C n) :=
    (Classical.choose_spec (step X.val X.property n)).2
  let T : ℕ → {X : Set ℂ // P X} :=
    Nat.rec ⟨K,hStart⟩ (fun n X => next n X)
  let A : ℕ → Set ℂ := fun n => (T n).val
  have hA (n : ℕ) : P (A n) := (T n).property
  have hNest (n : ℕ) : A (n+1)⊆A n := (hnext n (T n)).1
  have hAvoid (n : ℕ) : Disjoint (A (n+1)) (C n) := (hnext n (T n)).2
  have hAn (n : ℕ) : (A n).Nonempty := by
    by_contra h
    apply (hA n).2.2.2 0
    intro z hz
    exact False.elim (h ⟨z,hz⟩)
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    A hNest hAn (hA 0).2.1 (fun n=>(hA n).2.1.isClosed)
  have hzK : z∈K := (hA 0).1 (mem_iInter.1 hz 0)
  obtain ⟨n,hzn⟩ := mem_iUnion.1 (hCov hzK)
  exact disjoint_left.1 (hAvoid n) (mem_iInter.1 hz (n+1)) hzn

/-- Countably indexed version, with no assumption that the index type
is infinite, and no enumeration of the continuum's points. -/
theorem exists_subset_one_of_countable_closed_family {ι : Type*} [Countable ι]
    {K : Set ℂ} (hK : IsCompact K) (hConn : IsPreconnected K) (hN : K.Nonempty)
    (C : ι → Set ℂ) (hC : ∀ i,IsClosed (C i))
    (hDis : ∀ i j,i≠j → Disjoint (C i) (C j))
    (hCov : K⊆⋃ i,C i) : ∃ i,K⊆C i := by
  classical
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat ι
  let D : ℕ → Set ℂ := fun n =>
    if h : ∃ i,f i=n then C (Classical.choose h) else ∅
  have hD (n : ℕ) : IsClosed (D n) := by
    by_cases h : ∃ i,f i=n
    · simpa [D,h] using hC (Classical.choose h)
    · simp [D,h]
  have hDDis (m n : ℕ) (hmn : m≠n) : Disjoint (D m) (D n) := by
    by_cases hm : ∃ i,f i=m
    · by_cases hn : ∃ i,f i=n
      · have hij : Classical.choose hm≠Classical.choose hn := by
          intro he
          have hm' := Classical.choose_spec hm
          rw [he,Classical.choose_spec hn] at hm'
          exact hmn hm'.symm
        simpa [D,hm,hn] using hDis (Classical.choose hm) (Classical.choose hn) hij
      · simp [D,hn]
    · simp [D,hm]
  have hDCov : K⊆⋃n,D n := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.1 (hCov hz)
    let n := f i
    have hn : ∃ j,f j=n := ⟨i,rfl⟩
    have he : Classical.choose hn=i := hf (Classical.choose_spec hn)
    exact mem_iUnion.2 ⟨n,by simpa [D,hn,he] using hi⟩
  obtain ⟨n,hn⟩ := exists_subset_one_of_countable_closed_partition hK hConn hN D hD hDDis hDCov
  by_cases h : ∃ i,f i=n
  · exact ⟨Classical.choose h,by simpa [D,h] using hn⟩
  · obtain ⟨z,hz⟩ := hN
    exfalso
    have hzD : z∈D n := hn hz
    simpa [D,h] using hzD

end GeneralMultibrot.FullFiberCountablePartition

namespace GeneralMultibrot.FullFiberCountablePartition

/-- A compact connected set covered, except for a countable set of
points, by countably many closed sets. If any two distinct closed
sets with nontrivial intersections with the continuum intersect
inside it only possibly at its base point, and finitely many pieces
contain that base point, the continuum lies in one closed piece or
in the finite union through the base, or is a singleton.

Singleton intersections are deliberately not included as closed
pieces in the partition. Their union is countable. All intersections
through the base are merged, so the remaining partition is genuinely
pairwise disjoint. -/
theorem continuum_partition_by_closed_pieces {F : Set ℂ} {c : ℂ}
    (hF : IsCompact F) (hConn : IsPreconnected F) (hc : c∈F)
    (H : Set (Set ℂ)) (hH : H.Countable)
    (hClosed : ∀ X∈H,IsClosed X)
    (hAttached : ({X∈H | c∈X} : Set (Set ℂ)).Finite)
    (hContact : ∀ X∈H,∀ Y∈H,X≠Y →
      (F∩X).Nontrivial → (F∩Y).Nontrivial →
      F∩X∩Y⊆{c})
    (hOutside : (F\ ⋃ X∈H,X).Countable) :
    F.Subsingleton ∨ (∃ X∈H,F⊆X) ∨
      F⊆⋃ X∈({X∈H | c∈X}:Set (Set ℂ)),X := by
  classical
  let Attached : Set (Set ℂ) := {X∈H | c∈X}
  let Hub := F ∩ ⋃ X∈Attached,X
  let Good : Set (Set ℂ) := {X∈H | c∉X ∧ (F∩X).Nontrivial}
  let Small : Set (Set ℂ) := {X∈H | (F∩X).Subsingleton}
  let Residual := F\(Hub∪⋃ X∈Good,F∩X)
  have hHubC : IsClosed Hub := hF.isClosed.inter
    (hAttached.isClosed_biUnion fun X hX=>hClosed X hX.1)
  have hGoodCount : Good.Countable := hH.mono (fun _ h=>h.1)
  have hSmallCount : Small.Countable := hH.mono (fun _ h=>h.1)
  letI : Countable ↥Good := hGoodCount.to_subtype
  letI : Countable ↥Small := hSmallCount.to_subtype
  have hSmallUnion : (⋃ X : Small,F∩X.val).Countable :=
    countable_iUnion fun X=>X.property.2.countable
  have hResidualCount : Residual.Countable := (hOutside.union hSmallUnion).mono (by
    intro z hz
    by_cases hMem : z∈⋃ X∈H,X
    · obtain ⟨X,hX,hzX⟩ := mem_iUnion₂.1 hMem
      have hxc : c∉X := by
        intro hcX
        apply hz.2
        exact Or.inl ⟨hz.1,mem_iUnion₂.2 ⟨X,⟨hX,hcX⟩,hzX⟩⟩
      have hS : (F∩X).Subsingleton := by
        by_contra hNo
        have hG : X∈Good := ⟨hX,hxc,not_subsingleton_iff.1 hNo⟩
        exact hz.2 (Or.inr (mem_iUnion₂.2 ⟨X,hG,⟨hz.1,hzX⟩⟩))
      exact Or.inr (mem_iUnion.2 ⟨⟨X,hX,hS⟩,hz.1,hzX⟩)
    · exact Or.inl ⟨hz.1,hMem⟩)
  letI : Countable ↥Residual := hResidualCount.to_subtype
  have hHubGood (X : Good) : Disjoint Hub (F∩X.val) := by
    apply disjoint_left.2
    intro z hzHub hzX
    obtain ⟨Y,hY,hzY⟩ := mem_iUnion₂.1 hzHub.2
    have hYX : Y≠X.val := fun he=>X.property.2.1 (he ▸ hY.2)
    have hzEq : z=c := by
      by_cases hS : (F∩Y).Subsingleton
      · exact hS ⟨hzX.1,hzY⟩ ⟨hc,hY.2⟩
      · exact mem_singleton_iff.1 (hContact Y hY.1 X.val X.property.1 hYX
          (not_subsingleton_iff.1 hS) X.property.2.2 ⟨⟨hzX.1,hzY⟩,hzX.2⟩)
    exact X.property.2.1 (hzEq ▸ hzX.2)
  have hGoodDis (X Y : Good) (hne : X≠Y) : Disjoint (F∩X.val) (F∩Y.val) := by
    apply disjoint_left.2
    intro z hzX hzY
    have hXY : X.val≠Y.val := fun h=>hne (Subtype.ext h)
    have he := mem_singleton_iff.1 (hContact X.val X.property.1 Y.val
      Y.property.1 hXY X.property.2.2 Y.property.2.2 ⟨hzX,hzY.2⟩)
    exact X.property.2.1 (he ▸ hzX.2)
  have hHubR (z : Residual) : Disjoint Hub ({z.val}:Set ℂ) := by
    apply disjoint_left.2
    intro x hx hxz
    exact z.property.2 (Or.inl ((mem_singleton_iff.1 hxz) ▸ hx))
  have hGoodR (X : Good) (z : Residual) : Disjoint (F∩X.val) ({z.val}:Set ℂ) := by
    apply disjoint_left.2
    intro x hx hxz
    exact z.property.2 (Or.inr (mem_iUnion₂.2 ⟨X.val,X.property,(mem_singleton_iff.1 hxz) ▸ hx⟩))
  let C : Option (Good ⊕ Residual) → Set ℂ
    | none => Hub
    | some (Sum.inl X) => F∩X.val
    | some (Sum.inr z) => {z.val}
  have hC : ∀ i,IsClosed (C i) := by
    rintro (_|X|z)
    · exact hHubC
    · exact hF.isClosed.inter (hClosed X.val X.property.1)
    · exact isClosed_singleton
  have hCD : ∀ i j,i≠j → Disjoint (C i) (C j) := by
    intro i j hij
    rcases i with _|X|z <;> rcases j with _|Y|w
    · exact False.elim (hij rfl)
    · exact hHubGood Y
    · exact hHubR w
    · exact (hHubGood X).symm
    · exact hGoodDis X Y (fun e=>hij (congrArg (fun w : Good=>some (Sum.inl w)) e))
    · exact hGoodR X w
    · exact (hHubR z).symm
    · exact (hGoodR Y z).symm
    · exact disjoint_left.2 (fun x hx hx' =>
        hij (congrArg (fun w : Residual=>some (Sum.inr w)) (Subtype.ext
          ((mem_singleton_iff.1 hx).symm.trans (mem_singleton_iff.1 hx')))))
  have hCCov : F⊆⋃ i,C i := by
    intro z hz
    by_cases hHub : z∈Hub
    · exact mem_iUnion.2 ⟨none,hHub⟩
    · by_cases hG : z∈⋃ X∈Good,F∩X
      · obtain ⟨X,hX,hzX⟩ := mem_iUnion₂.1 hG
        exact mem_iUnion.2 ⟨some (Sum.inl ⟨X,hX⟩),hzX⟩
      · have hR : z∈Residual := ⟨hz,not_or_intro hHub hG⟩
        exact mem_iUnion.2 ⟨some (Sum.inr ⟨z,hR⟩),rfl⟩
  obtain ⟨i,hi⟩ := exists_subset_one_of_countable_closed_family hF hConn ⟨c,hc⟩
    C hC hCD hCCov
  rcases i with _|X|z
  · right;right
    exact hi.trans inter_subset_right
  · right;left
    exact ⟨X.val,X.property.1,hi.trans inter_subset_right⟩
  · left
    exact (subsingleton_singleton : ({z.val}:Set ℂ).Subsingleton).anti hi

end GeneralMultibrot.FullFiberCountablePartition

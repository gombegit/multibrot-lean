/-
SPDX-License-Identifier: Apache-2.0
Plane topology of actual primitive exterior accesses. Adapted from the
degree-independent MLC/Sides.lean and StarRotA.lean in Kurik's
Apache-2.0 reference, commit 1927e00ddc59.
The two classical Janiszewski theorems and non-separation by simple
arcs are explicit input propositions, not axioms.
-/
module

public import GeneralMultibrot.PrimitiveExteriorAccess
public import GeneralMultibrot.TopologyCore
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

@[expose] public section

open Set Filter Topology Function Metric
open GeneralMultibrot.PrimitiveExteriorAccess
open scoped Classical

namespace GeneralMultibrot.PrimitiveExteriorSeparation

noncomputable section

/-- First (union) nonseparation theorem of Janiszewski. -/
def FullUnion : Prop :=
  ∀ P Q : Set ℂ, IsCompact P → IsCompact Q →
    IsPreconnected Pᶜ → IsPreconnected Qᶜ →
    IsPreconnected (P ∩ Q) → IsPreconnected (P ∪ Q)ᶜ

/-- The complement of a simple finite arc in the plane is connected. -/
def ArcFull : Prop :=
  ∀ γ : ℝ→ℂ, ∀ a b : ℝ, a≤b →
    ContinuousOn γ (Icc a b) → InjOn γ (Icc a b) →
    IsPreconnected (γ '' Icc a b)ᶜ

theorem full_union_single_point (hU : FullUnion) {P Q : Set ℂ} {x : ℂ}
    (hP : IsCompact P) (hQ : IsCompact Q) (hPf : IsPreconnected Pᶜ)
    (hQf : IsPreconnected Qᶜ) (hPQ : P∩Q⊆{x}) : IsPreconnected (P∪Q)ᶜ :=
  hU P Q hP hQ hPf hQf ((subsingleton_singleton.anti hPQ).isPreconnected)

theorem same_component {X : Type*} [TopologicalSpace X] {O : Set X} {w x z : X}
    (hz : z∈O) (h : w∈connectedComponentIn O z)
    (h' : w∈connectedComponentIn O x) : z∈connectedComponentIn O x := by
  rw [connectedComponentIn_eq h',← connectedComponentIn_eq h]
  exact mem_connectedComponentIn hz

theorem component_spreads {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {O W : Set X} {x : X} (hO : IsOpen O) (hW : IsPreconnected W)
    (hm : (W∩connectedComponentIn O x).Nonempty)
    (hb : ∀ w∈W, w∉O → w∉closure (connectedComponentIn O x)) :
    W⊆connectedComponentIn O x := by
  refine hW.subset_of_closure_inter_subset hO.connectedComponentIn hm ?_
  rintro w ⟨hc,hw⟩
  have hwO : w∈O := by_contra fun h=>hb w hw h hc
  obtain ⟨z,hz,hzc⟩ := mem_closure_iff.1 hc _ hO.connectedComponentIn
    (mem_connectedComponentIn hwO)
  exact same_component hwO hz hzc

structure TwoSides (W U V : Set ℂ) : Prop where
  leftOpen : IsOpen U
  rightOpen : IsOpen V
  disjoint : Disjoint U V
  cover : U∪V=W

theorem TwoSides.no_cross {W U V K : Set ℂ} (h : TwoSides W U V)
    (hK : IsPreconnected K) (hW : K⊆W) {a b : ℂ}
    (ha : a∈K) (haU : a∈U) (hb : b∈K) (hbV : b∈V) : False := by
  exact disjoint_left.1 h.disjoint
    (hK.subset_left_of_subset_union h.leftOpen h.rightOpen h.disjoint
      (h.cover ▸ hW) ⟨a,ha,haU⟩ hb) hbV

/-- Genuine crosscut separation of a full continuum by a second continuum
meeting it at disconnected endpoints; the local two sides of the cut are
supplied and the global separation follows from Janiszewski's second
theorem. No assertion of the desired global separation is assumed. -/
theorem crosscut_two_sides (hJ : GeneralMultibrot.CutTopology.Janiszewski ℂ)
    {P Q A B : Set ℂ} (cP : IsCompact P) (pP : IsPreconnected P)
    (fP : IsPreconnected Pᶜ) (cQ : IsCompact Q) (pQ : IsPreconnected Q)
    (hPQ : ¬ IsPreconnected (P∩Q)) (pA : IsPreconnected A) (pB : IsPreconnected B)
    (nA : A.Nonempty) (nB : B.Nonempty) (hA : A⊆(P∪Q)ᶜ) (hB : B⊆(P∪Q)ᶜ)
    (near : ∀ q∈Q, q∉P → ∀ᶠ z in 𝓝 q, z∉P∪Q → z∈A∪B) :
    ∃ U V, TwoSides (P∪Q)ᶜ U V ∧ A⊆U ∧ B⊆V := by
  obtain ⟨a,ha⟩ := nA
  obtain ⟨b,hb⟩ := nB
  set W := (P∪Q)ᶜ with hW
  have oW : IsOpen W := (cP.union cQ).isClosed.isOpen_compl
  have sA : A⊆connectedComponentIn W a := pA.subset_connectedComponentIn ha hA
  have sB : B⊆connectedComponentIn W b := pB.subset_connectedComponentIn hb hB
  have cov : ∀ z∈W, z∈connectedComponentIn W a∪connectedComponentIn W b := fun z hz => by
    by_contra hn
    have off : ∀ w∈connectedComponentIn W z, w∉A∪B := fun w hw h =>
      hn (h.imp (fun h=>same_component hz hw (sA h)) (fun h=>same_component hz hw (sB h)))
    have h1 : Pᶜ⊆connectedComponentIn W z := component_spreads oW fP
      ⟨z,fun h=>hz (.inl h),mem_connectedComponentIn hz⟩ fun w hw hwW hc=>by
      obtain ⟨u,h2,h3⟩ := mem_closure_iff_nhds.1 hc _
        (near w ((not_not.1 hwW).resolve_left hw) hw)
      exact off u h3 (h2 (connectedComponentIn_subset _ _ h3))
    have h2 : Q⊆P := fun q hq=>by_contra fun h=>connectedComponentIn_subset _ _ (h1 h) (.inr hq)
    exact hPQ (by rwa [inter_eq_self_of_subset_right h2])
  refine ⟨_,_,⟨oW.connectedComponentIn,oW.connectedComponentIn,
    disjoint_left.2 fun w h1 h2=>?_,Subset.antisymm
      (union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)) cov⟩,sA,sB⟩
  have e : connectedComponentIn W a=connectedComponentIn W b :=
    (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
  have h3 : W=connectedComponentIn W b := Subset.antisymm
    (fun z hz=>(cov z hz).elim (fun h=>e ▸ h) id) (connectedComponentIn_subset _ _)
  exact hPQ (hJ P Q cP cQ pP pQ (show IsPreconnected W by rw [h3]; exact isPreconnected_connectedComponentIn))

/-- Two distinct points do not form a connected set. -/
theorem two_points {X : Type*} [TopologicalSpace X] [T1Space X] {F : Set X} {x y : X}
    (h : F⊆{x,y}) (hx : x∈F) (hy : y∈F) (hne : x≠y) : ¬ IsPreconnected F :=
  fun hF=>by
    have hcover : F⊆({x}ᶜ ∪ {y}ᶜ : Set X) := by
      intro z hz
      rcases h hz with rfl|hz
      · exact Or.inr (by simpa using hne)
      · exact Or.inl fun hh=>hne (by simpa using (show z=x from hh).symm.trans (mem_singleton_iff.mp hz))
    obtain ⟨z,hz,hzx,hzy⟩ := hF {x}ᶜ {y}ᶜ isClosed_singleton.isOpen_compl
      isClosed_singleton.isOpen_compl hcover ⟨y,hy,by simpa using hne.symm⟩
        ⟨x,hx,by simpa using hne⟩
    exact (h hz).elim hzx hzy

/-- A compact connecting subcontinuum in an open plane set. -/
theorem compact_link {W C : Set ℂ} (hW : IsOpen W) (hC : IsPreconnected C) (h : C⊆W)
    {a b : ℂ} (ha : a∈C) (hb : b∈C) :
    ∃ K⊆W, IsCompact K ∧ IsPreconnected K ∧ a∈K ∧ b∈K := by
  obtain ⟨p,hp⟩ := (hW.connectedComponentIn.isConnected_iff_isPathConnected.1
    (isConnected_connectedComponentIn_iff.2 (h ha))).joinedIn _
      (mem_connectedComponentIn (h ha)) _ (hC.subset_connectedComponentIn ha h hb)
  exact ⟨range p,by rintro _ ⟨x,rfl⟩; exact connectedComponentIn_subset _ _ (hp x),
    isCompact_range p.continuous,isPreconnected_range p.continuous,⟨0,p.source⟩,1,p.target⟩

theorem no_integer_turn {x x' : ℝ} (h : x<x') (h' : x'<x+1) (n : ℤ) :
    x'≠x+n := by
  intro e
  have h₁ : (0:ℤ)<n := by exact_mod_cast (by linarith : (0:ℝ)<n)
  have h₂ : n<(1:ℤ) := by exact_mod_cast (by linarith : (n:ℝ)<1)
  omega

/-- Boundary order: absence of alternating on/off points implies
there is just one angular component modulo a turn. -/
theorem periodic_no_alternation_single_component {S : Set ℝ}
    (hper : ∀ θ : ℝ, ∀ n : ℤ, θ+n∈S ↔ θ∈S)
    (hno : ∀ {a b α β : ℝ}, a∈S → b∈S →
      α∉S → β∉S → a<α → α<b → b<β → β<a+1 → False)
    {a b : ℝ} (ha : a∈S) (hb : b∈S) :
    ∃ n : ℤ, uIcc a (b+n) ⊆ S := by
  obtain ⟨n,hn₁,hn₂⟩ := ExteriorStrip.shifted_fundamental a b
  let k : ℤ := -n
  let θ : ℝ := b+k
  have ht₁ : a≤θ := by dsimp [θ,k]; push_cast; linarith
  have ht₂ : θ<a+1 := by dsimp [θ,k]; push_cast at *; linarith
  have hθ : θ∈S := (hper b k).mpr hb
  by_contra! hbad
  have hzero := hbad k
  rw [uIcc_of_le ht₁] at hzero
  obtain ⟨α,hα,hα'⟩ := not_subset.1 hzero
  have hα₁ : a<α := lt_of_le_of_ne hα.1 (fun he=>hα' (he ▸ ha))
  have hα₂ : α<θ := lt_of_le_of_ne hα.2 (fun he=>hα' (he.symm ▸ hθ))
  have he : b+((k+1:ℤ):ℝ)=θ+1 := by dsimp [θ]; push_cast; ring
  have hzero' := hbad (k-1)
  have he' : b+((k-1:ℤ):ℝ)=θ-1 := by dsimp [θ]; push_cast; ring
  rw [he',uIcc_of_ge (by linarith)] at hzero'
  obtain ⟨β',hβ',hβ''⟩ := not_subset.1 hzero'
  have hθ' : θ-1∈S := by
    rw [←he']; exact (hper b (k-1)).mpr hb
  have hβ₁ : θ-1<β' := lt_of_le_of_ne hβ'.1 (fun he=>hβ'' (he ▸ hθ'))
  have hβ₂ : β'<a := lt_of_le_of_ne hβ'.2 (fun he=>hβ'' (he.symm ▸ ha))
  let β : ℝ := β'+1
  have hβ : β∉S := by
    change β'+1∉S
    exact fun h=>hβ'' ((hper β' 1).mp (by simpa using h))
  exact hno ha hθ hα' hβ hα₁ hα₂ (by dsimp [β]; linarith) (by dsimp [β]; linarith)

/-! ## Actual ray families and their cut geometry -/

structure RayModel (r : ℝ→ℝ→ℂ) (T : Set ℂ) : Prop where
  cont : ContinuousOn (fun q : ℝ×ℝ=>r q.1 q.2) (univ ×ˢ Ici 0)
  opn : ∀ O : Set (ℝ×ℝ), O⊆univ ×ˢ Ioi 0 → IsOpen O →
    IsOpen ((fun q : ℝ×ℝ=>r q.1 q.2) '' O)
  inj : ∀ θ θ' t t' : ℝ, 0<t → 0<t' →
    (r θ t=r θ' t' ↔ t=t' ∧ ∃ n : ℤ, θ'=θ+n)
  top : ∀ R : ℝ, ∃ B : ℝ, ∀ θ t : ℝ, B<t → R<‖r θ t‖
  out : ∀ θ t : ℝ, 0<t → r θ t∉T
  boundary : ∀ θ : ℝ, r θ 0∈T

/-- The open-chart property of the actual exterior rays follows from the
true covering map and the open physical exterior, not from an assumed
crosscut separation property. -/
theorem rayModel_of_actual_cover {T : Set ℂ} {Ψ : ℝ×ℝ→ℂ}
    (E : ExteriorStrip T Ψ) (hT : IsClosed T)
    (hCover : IsCoveringMap (fun q : {q : ℝ×ℝ // 0<q.1} =>
      (⟨Ψ q.val, E.out _ _ q.property⟩ : ↥(Tᶜ))))
    (hFib : ∀ θ θ' t t' : ℝ, 0<t → 0<t' →
      (Ψ (t,θ)=Ψ (t',θ') ↔ t=t' ∧ ∃ n : ℤ, θ'=θ+n)) :
    RayModel (fun θ t=>Ψ (t,θ)) T := by
  refine ⟨E.cont.comp continuous_swap.continuousOn (fun q hq=>⟨hq.2,mem_univ _⟩),
    ?_,hFib,fun R=>by obtain ⟨B,hB⟩ := E.top R; exact ⟨B,fun θ t ht=>hB t θ ht⟩,
    fun θ t ht=>E.out t θ ht,fun θ=>E.boundary θ⟩
  intro O hO hOp
  let U : Set {q : ℝ×ℝ // 0<q.1} := (fun q=>Prod.swap q.val) ⁻¹' O
  have hU : IsOpen U := hOp.preimage (continuous_swap.comp continuous_subtype_val)
  have hOU := hT.isOpen_compl.isOpenMap_subtype_val _ (hCover.isOpenMap _ hU)
  convert hOU using 1
  ext z
  constructor
  · rintro ⟨⟨θ,t⟩,hq,rfl⟩
    have ht : 0<t := (hO hq).2
    exact ⟨⟨Ψ (t,θ),E.out _ _ ht⟩,⟨⟨(t,θ),ht⟩,hq,rfl⟩,rfl⟩
  · rintro ⟨z',⟨q,hq,hq'⟩,rfl⟩
    exact ⟨Prod.swap q.val,hq,congrArg Subtype.val hq'⟩

def fullRay (r : ℝ→ℝ→ℂ) (θ : ℝ) : Set ℂ := r θ '' Ici 0

def rayStub (r : ℝ→ℝ→ℂ) (θ H : ℝ) : Set ℂ := r θ '' Icc 0 H

namespace RayModel
variable {r : ℝ→ℝ→ℂ} {T : Set ℂ} (E : RayModel r T)
include E

theorem add_turn (θ : ℝ) (n : ℤ) {t : ℝ} (ht : 0<t) : r (θ+n) t = r θ t :=
  ((E.inj θ (θ+n) t t ht ht).2 ⟨rfl,n,rfl⟩).symm

theorem ray_cont (θ : ℝ) : ContinuousOn (r θ) (Ici 0) :=
  E.cont.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ h=>⟨mem_univ _,h⟩)

theorem image_preconnected {U : Set (ℝ×ℝ)} (hU : IsPreconnected U)
    (hsub : U⊆univ ×ˢ Ici 0) : IsPreconnected ((fun q : ℝ×ℝ=>r q.1 q.2) '' U) :=
  hU.image _ (E.cont.mono hsub)

theorem ray_connected (θ : ℝ) : IsPreconnected (fullRay r θ) :=
  isPreconnected_Ici.image _ (E.ray_cont θ)

theorem ray_closed (θ : ℝ) : IsClosed (fullRay r θ) := by
  apply isClosed_of_closure_subset
  intro z hz
  obtain ⟨B,hB⟩ := E.top (‖z‖+1)
  let H := max 0 B
  have hH : 0≤H := le_max_left _ _
  have hcomp : IsCompact (rayStub r θ H) :=
    isCompact_Icc.image_of_continuousOn ((E.ray_cont θ).mono (fun _ ht=>ht.1))
  have hc : z∈closure (rayStub r θ H) := by
    refine mem_closure_iff.2 fun U hU hzU=>?_ 
    obtain ⟨w,hw₁,hw₂⟩ := mem_closure_iff.1 hz _ (hU.inter isOpen_ball)
      ⟨hzU,mem_ball_self one_pos⟩
    obtain ⟨t,ht,rfl⟩ := hw₂
    have hnorm : ‖r θ t‖ < ‖z‖+1 := by
      have hn : ‖r θ t-z‖<1 := by simpa [mem_ball,dist_eq_norm] using hw₁.2
      have ht' := norm_add_le (r θ t-z) z
      rw [sub_add_cancel] at ht'
      linarith
    have htH : t≤H := by
      by_contra! hn
      exact (not_lt_of_ge hnorm.le) (hB θ t ((le_max_right _ _).trans_lt hn))
    exact ⟨r θ t,hw₁.1,⟨t,⟨ht,htH⟩,rfl⟩⟩
  rw [hcomp.isClosed.closure_eq] at hc
  exact image_mono (show Icc 0 H ⊆ Ici 0 from fun _ ht=>ht.1) hc

theorem stub_facts (hArc : ArcFull) (θ H : ℝ) (hH : 0<H) :
    IsCompact (rayStub r θ H) ∧ IsPreconnected (rayStub r θ H) ∧
      IsPreconnected (rayStub r θ H)ᶜ := by
  have hc := (E.ray_cont θ).mono (show Icc 0 H⊆Ici 0 from fun _ ht=>ht.1)
  refine ⟨isCompact_Icc.image_of_continuousOn hc,isPreconnected_Icc.image _ hc,
    hArc (r θ) 0 H hH.le hc ?_⟩
  intro t ht t' ht' he
  rcases ht.1.eq_or_lt with hz|hp <;> rcases ht'.1.eq_or_lt with hz'|hp'
  · linarith
  · exfalso
    have h := E.boundary θ
    rw [hz,he] at h
    exact E.out θ t' hp' h
  · exfalso
    have h := E.boundary θ
    rw [hz',←he] at h
    exact E.out θ t hp h
  · exact ((E.inj θ θ t t' hp hp').mp he).1

theorem fullRay_offC {C : Set ℂ} (hCT : C⊆T) {θ : ℝ} (hθ : r θ 0∉C) :
    fullRay r θ⊆Cᶜ := by
  rintro w ⟨t,ht,rfl⟩ hc
  rcases ht.eq_or_lt with hz|hp
  · exact hθ (hz ▸ hc)
  · exact E.out θ t hp (hCT hc)

theorem fullRay_disjoint_on_off {C : Set ℂ} {θ θ' : ℝ}
    (hθ : r θ 0∉C) (hθ' : r θ' 0∈C)
    (hn : ∀ n : ℤ, θ'≠θ+n) : Disjoint (fullRay r θ) (fullRay r θ') := by
  refine disjoint_left.2 ?_
  rintro w ⟨t,ht,rfl⟩ ⟨t',ht',he⟩
  rcases ht.eq_or_lt with hz|hp <;> rcases ht'.eq_or_lt with hz'|hp'
  · obtain rfl : t=0 := hz.symm
    obtain rfl : t'=0 := hz'.symm
    exact hθ (he ▸ hθ')
  · obtain rfl : t=0 := hz.symm
    exact E.out θ' t' hp' (he.symm ▸ E.boundary θ)
  · obtain rfl : t'=0 := hz'.symm
    exact E.out θ t hp (he ▸ E.boundary θ')
  · obtain ⟨_,n,h⟩ := (E.inj θ θ' t t' hp hp').mp he.symm
    exact hn n h

/-- The exact physical ray chart has a genuine planar separator: two
different accesses into a full compact continuum separate the two
intervening angular sectors. Classical plane nonseparation theorems are
the only supplied topology facts; the crosscut itself is constructed. -/
theorem separate_angular_sides
    (hJ : GeneralMultibrot.CutTopology.Janiszewski ℂ) (hUnion : FullUnion) (hArc : ArcFull)
    {C : Set ℂ} (hC : IsCompact C) (hCp : IsPreconnected C)
    (hCf : IsPreconnected Cᶜ) (hCT : C⊆T)
    {A B α β s s' : ℝ}
    (hA : r A 0∈C) (hB : r B 0∈C) (hAB : A<B) (hB1 : B<A+1)
    (hα : α∈Ioo A B) (hβ : β∈Ioo B (A+1)) (hs : 0<s) (hs' : 0<s')
    {S : Set ℂ} (hSp : IsPreconnected S) (h₁ : r α s∈S) (h₂ : r β s'∈S)
    (hd : S⊆(C∪(fullRay r A∪fullRay r B))ᶜ) : False := by
  obtain ⟨L,hL,hLc,hLp,hL₁,hL₂⟩ := compact_link
    (hC.isClosed.union ((E.ray_closed A).union (E.ray_closed B))).isOpen_compl
      hSp hd h₁ h₂
  obtain ⟨R,hR⟩ := hLc.isBounded.exists_norm_le
  obtain ⟨H₀,hH₀⟩ := E.top R
  let H := max H₀ (max s s') + 1
  have hH₀' : H₀<H := by dsimp [H]; linarith [le_max_left H₀ (max s s')]
  have hsH : s<H := by dsimp [H]; linarith [le_max_left s s',le_max_right H₀ (max s s')]
  have hsH' : s'<H := by dsimp [H]; linarith [le_max_right s s',le_max_right H₀ (max s s')]
  have hH : 0<H := hs.trans hsH
  have hnotL : ∀ θ, r θ H∉L := fun θ h=>(not_lt_of_ge (hR _ h)) (hH₀ θ H hH₀')
  obtain ⟨aC,aP,aF⟩ := E.stub_facts hArc A H hH
  obtain ⟨bC,bP,bF⟩ := E.stub_facts hArc B H hH
  let P := C∪rayStub r A H∪rayStub r B H
  let Q := (fun θ=>r θ H) '' Icc A B
  have hPsub : P⊆C∪(fullRay r A∪fullRay r B) := by
    rintro w ((hw|⟨t,ht,rfl⟩)|⟨t,ht,rfl⟩)
    · exact Or.inl hw
    · exact Or.inr (Or.inl ⟨t,ht.1,rfl⟩)
    · exact Or.inr (Or.inr ⟨t,ht.1,rfl⟩)
  have hmP : ∀ θ t : ℝ, 0<t → r θ t∈P →
      t≤H ∧ ((∃ n : ℤ, θ=A+n) ∨ ∃ n : ℤ, θ=B+n) := by
    intro θ t ht hp
    rcases hp with (hc|⟨u,hu,he⟩)|⟨u,hu,he⟩
    · exact (E.out θ t ht (hCT hc)).elim
    · rcases hu.1.eq_or_lt with hz|hpos
      · exact (E.out θ t ht (he ▸ (hz ▸ E.boundary A))).elim
      · obtain ⟨rfl,hn⟩ := (E.inj A θ u t hpos ht).mp he
        exact ⟨hu.2,Or.inl hn⟩
    · rcases hu.1.eq_or_lt with hz|hpos
      · exact (E.out θ t ht (he ▸ (hz ▸ E.boundary B))).elim
      · obtain ⟨rfl,hn⟩ := (E.inj B θ u t hpos ht).mp he
        exact ⟨hu.2,Or.inr hn⟩
  have hmQ : ∀ θ t : ℝ, 0<t → r θ t∈Q →
      t=H ∧ ∃ θ'∈Icc A B, ∃ n : ℤ, θ=θ'+n := by
    rintro θ t ht ⟨θ',hθ',he⟩
    obtain ⟨hHeight,hn⟩ := (E.inj θ' θ H t hH ht).mp he
    exact ⟨hHeight.symm,θ',hθ',hn⟩
  have hPA : C∩rayStub r A H⊆{r A 0} := by
    rintro w ⟨hw,⟨t,ht,rfl⟩⟩
    rcases ht.1.eq_or_lt with hz|hp
    · convert mem_singleton (r A 0) using 1; rw [←hz]
    · exact (E.out A t hp (hCT hw)).elim
  have hPB : (C∪rayStub r A H)∩rayStub r B H⊆{r B 0} := by
    rintro w ⟨(hc|⟨t,ht,he⟩),⟨t',ht',rfl⟩⟩
    · rcases ht'.1.eq_or_lt with hz|hp
      · rw [←hz]; exact mem_singleton _
      · exact (E.out B t' hp (hCT hc)).elim
    · rcases ht'.1.eq_or_lt with hz'|hp'
      · rw [←hz']; exact mem_singleton _
      · rcases ht.1.eq_or_lt with hz|hp
        · exact (E.out B t' hp' (he ▸ (hz ▸ E.boundary A))).elim
        · obtain ⟨_,n,hn⟩ := (E.inj A B t t' hp hp').mp he
          exact (no_integer_turn hAB hB1 n hn).elim
  have hPf : IsPreconnected Pᶜ :=
    full_union_single_point hUnion (hC.union aC) bC
      (full_union_single_point hUnion hC aC hCf aF hPA) bF hPB
  have hmA : r A 0∈rayStub r A H := ⟨0,⟨le_rfl,hH.le⟩,rfl⟩
  have hmB : r B 0∈rayStub r B H := ⟨0,⟨le_rfl,hH.le⟩,rfl⟩
  have hPc : IsPreconnected P :=
    (hCp.union (r A 0) hA hmA aP).union (r B 0)
      (Or.inl hB) hmB bP
  have hCQ : Continuous (fun θ=>r θ H) :=
    E.cont.comp_continuous (continuous_id.prodMk continuous_const)
      (fun _=>⟨mem_univ _,hH.le⟩)
  have hPQt : P∩Q⊆{r A H,r B H} := by
    rintro w ⟨hw,⟨θ,hθ,rfl⟩⟩
    rcases (hmP θ H hH hw).2 with ⟨n,hn⟩|⟨n,hn⟩
    · exact Or.inl (by change r θ H=r A H; rw [hn,E.add_turn _ _ hH])
    · exact Or.inr (by change r θ H=r B H; rw [hn,E.add_turn _ _ hH])
  have hPQ : ¬ IsPreconnected (P∩Q) := two_points hPQt
    ⟨Or.inl (Or.inr ⟨H,⟨hH.le,le_rfl⟩,rfl⟩),⟨A,⟨le_rfl,hAB.le⟩,rfl⟩⟩
    ⟨Or.inr ⟨H,⟨hH.le,le_rfl⟩,rfl⟩,⟨B,⟨hAB.le,le_rfl⟩,rfl⟩⟩
    (fun he=>by obtain ⟨_,n,hn⟩ := (E.inj A B H H hH hH).mp he; exact no_integer_turn hAB hB1 n hn)
  let Inside := (fun q : ℝ×ℝ=>r q.1 q.2) '' (Ioo A B ×ˢ Ioo 0 H)
  let Outside := (fun q : ℝ×ℝ=>r q.1 q.2) '' (({β} : Set ℝ) ×ˢ Ioi 0 ∪ univ ×ˢ Ioi H)
  have hIp : IsPreconnected Inside := E.image_preconnected
    (isPreconnected_Ioo.prod isPreconnected_Ioo) (fun q hq=>⟨mem_univ _,hq.2.1.le⟩)
  have hOp₀ : IsPreconnected (({β}:Set ℝ) ×ˢ Ioi 0 ∪ univ ×ˢ Ioi H) :=
    (isPreconnected_singleton.prod isPreconnected_Ioi).union (β,H+1)
      ⟨rfl,show 0<H+1 by linarith⟩ ⟨trivial,show H<H+1 by linarith⟩ (isPreconnected_univ.prod isPreconnected_Ioi)
  have hOp : IsPreconnected Outside := E.image_preconnected hOp₀
    (fun q hq=>⟨mem_univ _,hq.elim (fun h=>h.2.le) (fun h=>hH.le.trans h.2.le)⟩)
  have hIn : r α s∈Inside := ⟨(α,s),⟨hα,⟨hs,hsH⟩⟩,rfl⟩
  have hOut : r β s'∈Outside := ⟨(β,s'),Or.inl ⟨rfl,hs'⟩,rfl⟩
  have hId : Inside⊆(P∪Q)ᶜ := by
    rintro w ⟨⟨θ,t⟩,⟨hθ,ht⟩,rfl⟩ (hp|hq)
    · rcases (hmP θ t ht.1 hp).2 with ⟨n,hn⟩|⟨n,hn⟩
      · exact no_integer_turn hθ.1 (hθ.2.trans hB1) n hn
      · exact no_integer_turn hθ.2 (by linarith [hθ.1]) (-n) (by push_cast; linarith)
    · exact ht.2.ne ((hmQ θ t ht.1 hq).1)
  have hOd : Outside⊆(P∪Q)ᶜ := by
    rintro w ⟨⟨θ,t⟩,(⟨hθ,ht⟩|⟨_,ht⟩),rfl⟩ (hp|hq)
    · change θ=β at hθ
      subst θ
      rcases (hmP β t ht hp).2 with ⟨n,hn⟩|⟨n,hn⟩
      · exact no_integer_turn (hAB.trans hβ.1) hβ.2 n hn
      · exact no_integer_turn hβ.1 (by linarith [hβ.2]) n hn
    · change θ=β at hθ
      subst θ
      obtain ⟨_,θ',hθ',n,hn⟩ := hmQ β t ht hq
      exact no_integer_turn (hθ'.2.trans_lt hβ.1) (by linarith [hθ'.1,hβ.2]) n hn
    · exact not_le_of_gt ht (hmP θ t (hH.trans ht) hp).1
    · exact ht.ne' (hmQ θ t (hH.trans ht) hq).1
  have hnear : ∀ q∈Q, q∉P → ∀ᶠ z in 𝓝 q, z∉P∪Q → z∈Inside∪Outside := by
    rintro _ ⟨φ,hφ,rfl⟩ hnot
    have hφ' : φ∈Ioo A B := ⟨lt_of_le_of_ne hφ.1 (fun he=>hnot
      (Or.inl (Or.inr ⟨H,⟨hH.le,le_rfl⟩,by rw [he]⟩))),
      lt_of_le_of_ne hφ.2 (fun he=>hnot (Or.inr ⟨H,⟨hH.le,le_rfl⟩,by rw [he]⟩))⟩
    filter_upwards [(E.opn (Ioo A B ×ˢ Ioi 0)
      (fun q hq=>⟨mem_univ _,hq.2⟩) (isOpen_Ioo.prod isOpen_Ioi)).mem_nhds
        ⟨(φ,H),⟨hφ',hH⟩,rfl⟩]
    rintro _ ⟨⟨θ,t⟩,⟨hθ,ht⟩,rfl⟩ hw
    rcases lt_trichotomy t H with h|rfl|h
    · exact Or.inl ⟨(θ,t),⟨hθ,⟨ht,h⟩⟩,rfl⟩
    · exact (hw (Or.inr ⟨θ,Ioo_subset_Icc_self hθ,rfl⟩)).elim
    · exact Or.inr ⟨(θ,t),Or.inr ⟨trivial,h⟩,rfl⟩
  obtain ⟨U,V,hUV,hUI,hVO⟩ := crosscut_two_sides hJ ((hC.union aC).union bC) hPc hPf
    (isCompact_Icc.image hCQ) (isPreconnected_Icc.image _ hCQ.continuousOn) hPQ
    hIp hOp ⟨_,hIn⟩ ⟨_,hOut⟩ hId hOd hnear
  apply hUV.no_cross hLp _ hL₁ (hUI hIn) hL₂ (hVO hOut)
  rintro w hw (hp|hq)
  · exact hL hw (hPsub hp)
  · obtain ⟨θ,_,rfl⟩ := hq
    exact hnotL θ hw

/-- Actual fullness of a leaf disk follows from the connected
remainder of the regulated hull and the genuine exterior chart.
No Schoenflies theorem for the leaf is needed for this conclusion. -/
theorem leaf_full {C : Set ℂ} (hCT : C⊆T) (hConn : IsPreconnected (T\C))
    (honto : ∀ w∉T, ∃ θ t : ℝ, 0<t ∧ r θ t=w)
    {α : ℝ} (ho : r α 0∉C) : IsPreconnected Cᶜ := by
  have hImage : (fun q : ℝ×ℝ=>r q.1 q.2) '' (univ ×ˢ Ioi 0) = Tᶜ := by
    ext w; constructor
    · rintro ⟨⟨θ,t⟩,hq,rfl⟩
      exact E.out θ t hq.2
    · intro hw
      obtain ⟨θ,t,ht,he⟩ := honto w hw
      exact ⟨(θ,t),⟨mem_univ _,ht⟩,he⟩
  have hPre : IsPreconnected Tᶜ := by
    rw [←hImage]
    exact E.image_preconnected (isPreconnected_univ.prod isPreconnected_Ioi)
      (fun _ h=>⟨mem_univ _,h.2.le⟩)
  have hcl : r α 0∈closure Tᶜ := by
    have hcont := (E.ray_cont α) 0 (by simp)
    have hlim := hcont.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    exact mem_closure_of_tendsto hlim (by
      filter_upwards [self_mem_nhdsWithin] with t ht using E.out α t ht)
  have hPre' : IsPreconnected (insert (r α 0) Tᶜ) :=
    hPre.subset_closure (subset_insert _ _) (insert_subset hcl subset_closure)
  have hEqUnion : insert (r α 0) Tᶜ ∪ (T\C) = Cᶜ := by
    ext w; constructor
    · rintro ((rfl|hw)|hw)
      · exact ho
      · exact fun hc=>hw (hCT hc)
      · exact hw.2
    · intro hw
      by_cases hT : w∈T
      · exact Or.inr ⟨hT,hw⟩
      · exact Or.inl (Or.inr hT)
  rw [←hEqUnion]
  exact hPre'.union (r α 0) (mem_insert _ _) ⟨E.boundary α,ho⟩ hConn

/-- Actual no-alternation lemma for a leaf. The only geometric input
beyond the full exterior chart is connectedness of the hull minus
the disk. This is exactly the physical leaf property obtained in
the primitive marked finite model. -/
theorem leaf_no_alternation
    (hJ : GeneralMultibrot.CutTopology.Janiszewski ℂ) (hUnion : FullUnion) (hArc : ArcFull)
    {C : Set ℂ} (hC : IsCompact C) (hCp : IsPreconnected C) (hCT : C⊆T)
    (hConn : IsPreconnected (T\C))
    (honto : ∀ w∉T, ∃ θ t : ℝ, 0<t ∧ r θ t=w)
    {A B α β : ℝ} (hA : r A 0∈C) (hB : r B 0∈C)
    (hα : r α 0∉C) (hβ : r β 0∉C) (hAα : A<α)
    (hαB : α<B) (hBβ : B<β) (hβA : β<A+1) : False := by
  have hCf := E.leaf_full hCT hConn honto hα
  let S := (T\C)∪fullRay r α∪fullRay r β
  have hCα : r α 0∈T\C := ⟨E.boundary α,hα⟩
  have hCβ : r β 0∈T\C := ⟨E.boundary β,hβ⟩
  have hRα : r α 0∈fullRay r α := ⟨0,le_rfl,rfl⟩
  have hRβ : r β 0∈fullRay r β := ⟨0,le_rfl,rfl⟩
  have hS : IsPreconnected S :=
    (hConn.union (r α 0) hCα hRα (E.ray_connected α)).union (r β 0)
      (Or.inl hCβ) hRβ (E.ray_connected β)
  have hαA : Disjoint (fullRay r α) (fullRay r A) :=
    E.fullRay_disjoint_on_off hα hA (fun n h=>no_integer_turn hAα (by linarith) (-n) (by push_cast; linarith))
  have hαB' : Disjoint (fullRay r α) (fullRay r B) :=
    E.fullRay_disjoint_on_off hα hB (fun n h=>no_integer_turn hαB (by linarith) n h)
  have hβA' : Disjoint (fullRay r β) (fullRay r A) :=
    E.fullRay_disjoint_on_off hβ hA (fun n h=>no_integer_turn (hAα.trans (hαB.trans hBβ))
      hβA (-n) (by push_cast; linarith))
  have hβB : Disjoint (fullRay r β) (fullRay r B) :=
    E.fullRay_disjoint_on_off hβ hB (fun n h=>no_integer_turn hBβ (by linarith) (-n) (by push_cast; linarith))
  have hdisj : S⊆(C∪(fullRay r A∪fullRay r B))ᶜ := by
    rintro w ((hw|hw)|hw) (hc|(ha|hb))
    · exact hw.2 hc
    · obtain ⟨t,ht,he⟩ := ha
      rcases ht.eq_or_lt with hz|hp
      · exact hw.2 (he ▸ (hz ▸ hA))
      · exact E.out A t hp (he.symm ▸ hw.1)
    · obtain ⟨t,ht,he⟩ := hb
      rcases ht.eq_or_lt with hz|hp
      · exact hw.2 (he ▸ (hz ▸ hB))
      · exact E.out B t hp (he.symm ▸ hw.1)
    · exact E.fullRay_offC hCT hα hw hc
    · exact disjoint_left.1 hαA hw ha
    · exact disjoint_left.1 hαB' hw hb
    · exact E.fullRay_offC hCT hβ hw hc
    · exact disjoint_left.1 hβA' hw ha
    · exact disjoint_left.1 hβB hw hb
  exact E.separate_angular_sides hJ hUnion hArc hC hCp hCf hCT hA hB
    (hAα.trans hαB) (hBβ.trans hβA) ⟨hAα,hαB⟩ ⟨hBβ,hβA⟩ one_pos one_pos hS
      (Or.inl (Or.inr ⟨1,zero_le_one,rfl⟩)) (Or.inr ⟨1,zero_le_one,rfl⟩) hdisj

end RayModel

/-- A primitive leaf's actual boundary-angle set is connected modulo
full turns. This derives the angular hypothesis of the genuine access
homotopy from the connected physical hull remainder. -/
theorem actual_leaf_angular_connected
    {T C : Set ℂ} {Ψ : ℝ×ℝ→ℂ}
    (E : ExteriorStrip T Ψ) (R : RayModel (fun θ t=>Ψ (t,θ)) T)
    (hJ : GeneralMultibrot.CutTopology.Janiszewski ℂ) (hUnion : FullUnion) (hArc : ArcFull)
    (hC : IsCompact C) (hCp : IsPreconnected C) (hCT : C⊆T)
    (hConn : IsPreconnected (T\C)) (honto : ∀ z∉T, ∃ q : ℝ×ℝ, 0<q.1 ∧ Ψ q=z)
    {θ θ' : ℝ} (hθ : θ∈boundaryAngles Ψ C) (hθ' : θ'∈boundaryAngles Ψ C) :
    ∃ n : ℤ, uIcc θ (θ'+n)⊆boundaryAngles Ψ C := by
  have honto' : ∀ w∉T, ∃ θ t : ℝ, 0<t ∧ Ψ (t,θ)=w := by
    intro w hw
    obtain ⟨q,hq,he⟩ := honto w hw
    exact ⟨q.2,q.1,hq,he⟩
  exact periodic_no_alternation_single_component (fun θ n=>E.boundaryAngles_period θ n)
    (fun hA hB hα hβ hAα hαB hBβ hβA=>R.leaf_no_alternation hJ hUnion hArc hC hCp hCT
      hConn honto' hA hB hα hβ hAα hαB hBβ hβA) hθ hθ'

/-- The same leaf-access homotopy now has no assumed angular incidence.
It follows from actual charts, a connected regulated hull remainder,
and the named classical plane-topology theorems. -/
theorem actual_leaf_accesses_homotopic_of_connected_remainder
    {T C D N : Set ℂ} {Ψ : ℝ×ℝ→ℂ}
    (E : ExteriorStrip T Ψ) (A : PhysicalLowerCollar C D N)
    (hJ : GeneralMultibrot.CutTopology.Janiszewski ℂ) (hUnion : FullUnion) (hArc : ArcFull)
    (hT : IsClosed T) (hC : IsCompact C) (hCp : IsPreconnected C)
    (hCD : C⊆D) (hDT : D⊆T) (hConn : IsPreconnected (T\C))
    (hne : ∃ θ, θ∉boundaryAngles Ψ C)
    (honto : ∀ z∉T, ∃ q : ℝ×ℝ, 0<q.1 ∧ Ψ q=z)
    (hCover : IsCoveringMap (fun q : {q : ℝ×ℝ // 0<q.1} =>
      (⟨Ψ q.val,E.out _ _ q.property⟩ : ↥(Tᶜ))))
    (hFib : ∀ θ θ' t t' : ℝ, 0<t → 0<t' →
      (Ψ (t,θ)=Ψ (t',θ') ↔ t=t' ∧ ∃ n : ℤ, θ'=θ+n))
    {γ γ' : ℝ→ℂ} (g : VerticalArc D γ) (g' : VerticalArc D γ')
    (h₀ : γ 0∈C) (h₁ : γ' 0∈C)
    (ha : ∀ t∈Ioo (0:ℝ) 1, γ t∉T) (ha' : ∀ t∈Ioo (0:ℝ) 1, γ' t∉T) :
    g.toHalf.Homotopic g'.toHalf := by
  let R := rayModel_of_actual_cover E hT hCover hFib
  apply actual_leaf_accesses_homotopic E A hC.isClosed hCD hDT hne honto hCover _ g g' h₀ h₁ ha ha'
  intro θ hθ θ' hθ'
  exact actual_leaf_angular_connected E R hJ hUnion hArc hC hCp (hCD.trans hDT) hConn honto hθ hθ'

end
end GeneralMultibrot.PrimitiveExteriorSeparation

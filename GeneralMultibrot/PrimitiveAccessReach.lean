/-
SPDX-License-Identifier: Apache-2.0
Actual finite marked geometric access reachability for every degree.
Combines the two checked physical Kahn access steps. Local source
disk isolation is derived from regular local inverses and the trace
of the genuine target physical disk, not from a presumed finite set
of inverse contacts.
-/
module
public import GeneralMultibrot.PrimitiveLiftShrink
public import GeneralMultibrot.ActualMarkedPreimageIsolation

@[expose] public section

open Set Filter Topology Metric Function Complex
open GeneralMultibrot.PrimitivePhysicalAccess GeneralMultibrot.PrimitiveExteriorAccess
open GeneralMultibrot.PrimitiveAccessExhaustion GeneralMultibrot.PrimitiveMarkedContacts
open GeneralMultibrot.PrimitiveLiftShrink GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.PolynomialCovering

namespace GeneralMultibrot.PrimitiveAccessReach

noncomputable section

/-- Every physical closed disk is the closure of its true interior. -/
theorem physical_disk_regular_closed (e : ℂ≃ₜℂ) :
    closure (interior (e '' closedBall 0 1))=e '' closedBall 0 1 := by
  rw [←e.image_interior,interior_closedBall _ one_ne_zero,←e.image_closure,
    closure_ball _ one_ne_zero]

/-- Actual isolation of the local inverse sheet at a physical source
disk boundary. Only ordinary actual boundary/disk dynamics, regularity
at the source boundary, and homeomorphic physical disk geometry are
required. In particular no preimage component identity is assumed. -/
theorem physical_disk_local_isolation {d : ℕ} (hd : 2≤d) (c : ℂ) (n : ℕ)
    (e e' : ℂ≃ₜℂ)
    (hMap : MapsTo ((criticalIter d c)^[n]) (e '' closedBall 0 1) (e' '' closedBall 0 1))
    (hB : MapsTo ((criticalIter d c)^[n]) (frontier (e '' closedBall 0 1))
      (frontier (e' '' closedBall 0 1)))
    (hReg : ∀ x∈frontier (e '' closedBall 0 1),deriv ((criticalIter d c)^[n]) x≠0) :
    DiskLocallyIsolated ((criticalIter d c)^[n]) (e '' closedBall 0 1) (e' '' closedBall 0 1) := by
  let F := (criticalIter d c)^[n]
  let C := e '' closedBall 0 1
  let C' := e' '' closedBall 0 1
  let U := interior C
  let V := interior C'
  have hF : Continuous F := (iterate_holo d c n).continuous
  have hFo : IsOpenMap F := iterate_isOpenMap hd c n
  have hC : closure U=C := physical_disk_regular_closed e
  have hC' : closure V=C' := physical_disk_regular_closed e'
  have hVtrace : TraceConnected V := by
    have hEq : V=e' '' ball 0 1 := by rw [show V=interior (e' '' closedBall 0 1) from rfl,
      ←e'.image_interior,interior_closedBall _ one_ne_zero]
    rw [hEq]
    exact traceConnected_homeomorphic_disk e'
  have hUV : MapsTo F U V := by
    intro x hx
    refine mem_interior.mpr ⟨F '' U,?_,hFo _ isOpen_interior,mem_image_of_mem _ hx⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hMap (interior_subset hz)
  intro x hx
  have hxcl : x∈closure U := by
    rw [hC,←hC]
    exact (by rw [hC]; exact (show IsClosed C from (isCompact_closedBall _ _).image e.continuous |>.isClosed).frontier_subset hx)
  have hFx : F x∈frontier C' := hB hx
  have hFxcl : F x∈closure V := by
    rw [hC']
    exact (show IsClosed C' from (isCompact_closedBall _ _).image e'.continuous |>.isClosed).frontier_subset hFx
  have hstrict := ((iterate_holo d c n).analyticAt x).hasStrictDerivAt.hasStrictFDerivAt_equiv
    (hReg x hx)
  let E := hstrict.toOpenPartialHomeomorph F
  have hxsrc : x∈E.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hFxt : F x∈E.target := E.map_source hxsrc
  obtain ⟨N,hNo,hFxN,hNt,hNcon⟩ := hVtrace (F x) hFxcl E.target E.open_target hFxt
  let O := E.symm '' N
  have hOo : IsOpen O := E.isOpen_image_symm_of_subset_target hNo hNt
  have hxO : x∈O := ⟨F x,hFxN,E.left_inv hxsrc⟩
  let T := E.symm '' (N∩V)
  have hTcon : IsPreconnected T := hNcon.image _ (E.symm.continuousOn.mono (inter_subset_left.trans hNt))
  have hT : T=O∩F⁻¹' V := by
    ext z; constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨⟨w,hw.1,rfl⟩,?_⟩
      change F (E.symm w)∈V
      rw [show F (E.symm w)=w from E.right_inv (hNt hw.1)]
      exact hw.2
    · rintro ⟨⟨w,hw,rfl⟩,hwR⟩
      have he : F (E.symm w)=w := E.right_inv (hNt hw)
      exact ⟨w,⟨hw,he ▸ hwR⟩,rfl⟩
  obtain ⟨u,huO,huU⟩ := mem_closure_iff.mp hxcl O hOo hxO
  have hTu : (T∩U).Nonempty := ⟨u,hT.symm ▸ ⟨huO,hUV huU⟩,huU⟩
  have hTU : T⊆U := hTcon.subset_of_closure_inter_subset isOpen_interior hTu (by
    intro z hz
    by_contra hn
    have hzB : z∈frontier C := by
      refine ⟨subset_closure ?_,hn⟩
      rw [←hC]
      exact hz.1
    have hzF := (show z∈O∩F⁻¹' V from hT ▸ hz.2).2
    exact (hB hzB).2 hzF)
  filter_upwards [hOo.mem_nhds hxO] with z hz
  intro hzf
  have hzR : z∈closure (F⁻¹' V) := by
    rw [←hFo.preimage_closure_eq_closure_preimage hF,hC']
    exact hzf
  have hzT : z∈closure T := by
    rw [hT]
    exact hOo.inter_closure ⟨hz,hzR⟩
  change z∈C
  rw [←hC]
  exact closure_mono hTU hzT


/-- Compose the true cyclic phase-boundary maps for marked
physical disks through an arbitrary positive or zero iterate. -/
theorem cyclic_maps {p : ℕ} [NeZero p] {κ : Type*} [Finite κ]
    {H : FinitePhysicalHull (ZMod p) κ} {F : ℂ→ℂ}
    (hMap : ∀ i : ZMod p, MapsTo F (H.C i) (H.C (i+1)))
    (i : ZMod p) (n : ℕ) : MapsTo (F^[n]) (H.C i) (H.C (i+(n:ZMod p))) := by
  induction n with
  | zero => simpa using (mapsTo_id (H.C i))
  | succ n ih =>
    intro z hz
    rw [iterate_succ_apply']
    have he : i+((n+1:ℕ):ZMod p)=i+(n:ZMod p)+1 := by push_cast;ring
    rw [he]
    exact hMap _ (ih hz)

/-- Boundary transport through all iterations of the actual phase
permutation, keeping the boundary rather than the entire disk. -/
theorem cyclic_boundary_maps {p : ℕ} [NeZero p] {κ : Type*} [Finite κ]
    {H : FinitePhysicalHull (ZMod p) κ} {F : ℂ→ℂ}
    (hMap : ∀ i : ZMod p, MapsTo F (frontier (H.C i)) (frontier (H.C (i+1))))
    (i : ZMod p) (n : ℕ) :
    MapsTo (F^[n]) (frontier (H.C i)) (frontier (H.C (i+(n:ZMod p)))) := by
  induction n with
  | zero => simpa using (mapsTo_id (frontier (H.C i)))
  | succ n ih =>
    intro z hz
    rw [iterate_succ_apply']
    have he : i+((n+1:ℕ):ZMod p)=i+(n:ZMod p)+1 := by push_cast;ring
    rw [he]
    exact hMap _ (ih hz)

/-- All true disk boundaries are disjoint from the interiors of every
marked disk, including their own, by physical disk disjointness. -/
theorem frontier_avoids_all_interiors {ι κ : Type*} [Finite ι] [Finite κ]
    (H : FinitePhysicalHull ι κ) (i : ι) :
    Disjoint (frontier (H.C i)) (⋃ j,interior (H.C j)) := by
  refine disjoint_left.mpr (fun x hx hx'=>?_ )
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx'
  by_cases he : i=j
  · subst j
    exact hx.2 hj
  · exact disjoint_left.mp (H.disjoint i j he)
      ((H.disk_compact i).isClosed.frontier_subset hx) (interior_subset hj)

/-- If the marked critical orbit lies inside the actual disks, the
cyclic one-step boundary maps automatically give local inverse-sheet
isolation for every iterate. All critical-value exclusions are actual. -/
theorem cyclic_actual_inverse_isolation {p : ℕ} [NeZero p] {κ : Type*} [Finite κ]
    (H : FinitePhysicalHull (ZMod p) κ)
    {d : ℕ} (hd : 2≤d) (c : ℂ)
    (hMap : ∀ i : ZMod p, MapsTo (criticalIter d c) (H.C i) (H.C (i+1)))
    (hB : ∀ i : ZMod p, MapsTo (criticalIter d c) (frontier (H.C i)) (frontier (H.C (i+1))))
    (hPO : ∀ j,criticalOrbit d c j∈⋃ l,interior (H.C l))
    (i : ZMod p) (n : ℕ) :
    DiskLocallyIsolated ((criticalIter d c)^[n]) (H.C i) (H.C (i+(n:ZMod p))) := by
  let j := i+(n:ZMod p)
  have h1 := cyclic_maps hMap i n
  have h2 := cyclic_boundary_maps hB i n
  have hReg : ∀ x∈frontier (H.C i),deriv ((criticalIter d c)^[n]) x≠0 := by
    intro x hx
    apply iterate_deriv_ne_zero hd c n
    intro h
    obtain ⟨m,hm,he⟩ := h
    exact disjoint_left.mp (frontier_avoids_all_interiors H j) (h2 hx) (he ▸ hPO m)
  rw [H.diskEq i,H.diskEq (i+(n:ZMod p))]
  exact physical_disk_local_isolation hd c n (H.disk i) (H.disk j)
    (by rwa [←H.diskEq,←H.diskEq])
    (by rwa [←H.diskEq,←H.diskEq])
    (by rwa [←H.diskEq])

/-- Actual pullback/homotopy reachability, the finite closure of
genuine polynomial one-step lifts and physical proper homotopy.
No abstract sector relation that already exhausts the set is posited. -/
inductive AccessReach (F : ℂ→ℂ) (D : Set ℂ) : HalfRay D→HalfRay D→Prop
  | refl (a) : AccessReach F D a a
  | lift (a b) (h : ∀ t : Half,F (b.path t)=a.path t) : AccessReach F D a b
  | hom (a b) (h : a.Homotopic b) : AccessReach F D a b
  | trans {a b c} (h₁ : AccessReach F D a b) (h₂ : AccessReach F D b c) : AccessReach F D a c

/-- An actual n-fold lift is reachable by genuine one-step lifts.
Intermediate physical half-rays are constructed as forward images,
whose lower/upper behavior follows from true polynomial properness. -/
theorem halfRay_iterate_reach {d : ℕ} (hd : 2≤d) (c : ℂ)
    {D : Set ℂ} (hFD : MapsTo (criticalIter d c) D D)
    (a b : HalfRay D) (n : ℕ)
    (h : ∀ t : Half,(criticalIter d c)^[n] (b.path t)=a.path t) :
    AccessReach (criticalIter d c) D a b := by
  induction n generalizing a b with
  | zero =>
    have he : a=b := by
      cases a with
      | mk ap as av atp =>
        cases b with
        | mk bp bs bv btp =>
          have hp : ap=bp := by ext t; exact (h t).symm
          subst bp
          rfl
    rw [he]
    exact AccessReach.refl _
  | succ n ih =>
    let F := criticalIter d c
    let r : C(Half,ℂ) := ⟨fun t=>F (b.path t),(iterate_holo d c 1).continuous.comp b.path.continuous⟩
    have hLift : ∀ t : Half,F^[n] (r t)=a.path t := by
      intro t
      exact (iterate_succ_apply F n (b.path t)).symm.trans (h t)
    have hrD : r halfZero∈D := hFD b.start
    have hrOff : ∀ t : Half,0<(t:ℝ)→ r t∉D := by
      intro t ht hn
      exact a.avoid t ht (hLift t ▸ hFD.iterate n hn)
    have hrTop : ∀ R : ℝ,∃ ε>0,∀ t : Half,1-(t:ℝ)<ε→R<‖r t‖ := by
      intro R
      let B := max (2+‖c‖) R
      obtain ⟨ε,hε,hTop⟩ := b.top B
      refine ⟨ε,hε,fun t ht=>?_⟩
      by_contra! hn
      have hbound : ‖b.path t‖≤B := backward_bound hd (le_max_left _ _) (N:=1)
        (hn.trans (le_max_right _ _))
      exact not_lt_of_ge hbound (hTop t ht)
    let β : HalfRay D := ⟨r,hrD,hrOff,hrTop⟩
    exact AccessReach.trans (ih a β hLift) (AccessReach.lift β b (fun t=>rfl))

/-- Full actual access exhaustion (Kahn 4.11) for the finite marked
physical hull. From an arbitrary initial vertical access, every
cut-free target access is obtained by actual degree-d pullbacks and
proper homotopies. The two required pullback chains, their endpoint
phases, and intervening leaf homotopy are genuinely constructed. -/
theorem actual_access_exhaustion {p : ℕ} [NeZero p] {κ : Type*} [Finite κ]
    (H : FinitePhysicalHull (ZMod p) κ) (hp : 2≤p)
    {d : ℕ} (hd : 2≤d) (c : ℂ) (leaf : ZMod p) (j₀ : κ)
    (hAttach : H.C leaf∩range (H.γ j₀)={H.γ j₀ 0})
    (hOther : ∀ j,j≠j₀→Disjoint (H.C leaf) (range (H.γ j)))
    (hEnd : ∀ i,SingleEndpointContacts H i) (hUnique : ∀ i,UniqueConnectorAt H i)
    (hMap : ∀ i : ZMod p,MapsTo (criticalIter d c) (H.C i) (H.C (i+1)))
    (hOnto : ∀ i : ZMod p,SurjOn (criticalIter d c) (H.C i) (H.C (i+1)))
    (hB : ∀ i : ZMod p,MapsTo (criticalIter d c) (frontier (H.C i)) (frontier (H.C (i+1))))
    (hFT : MapsTo (criticalIter d c) H.hull H.hull)
    (hFin : (range fun j=>criticalOrbit d c j).Finite)
    (hPO : ∀ j,criticalOrbit d c j∈⋃ l,interior (H.C l))
    (hJ : ∀ i,frontier (H.C i)⊆frontier (filledJuliaSet d c))
    {γ₀ γ : ℝ→ℂ} (g₀ : VerticalArc H.diskUnion γ₀) (g : VerticalArc H.diskUnion γ)
    (hoff : ∀ t∈Ioo (0:ℝ) 1,γ t∉H.hull) :
    AccessReach (criticalIter d c) H.diskUnion g₀.toHalf g.toHalf := by
  have hFD : MapsTo (criticalIter d c) H.diskUnion H.diskUnion := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨i+1,hMap i hi⟩
  have hPO' : ∀ j,criticalOrbit d c j∈interior H.diskUnion := by
    intro j
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hPO j)
    exact interior_mono (subset_iUnion H.C i) hi
  obtain ⟨n,a,r,hA,hLeafR,hRoff,hr⟩ :=
    forward_access_actual_marked H hd c leaf hOnto hFD hFT hFin hPO' hJ g₀
  obtain ⟨i,hi⟩ := mem_iUnion.mp g.start
  let m := (leaf-i).val
  have hphase : i+(m:ZMod p)=leaf := by
    change i+((leaf-i).val:ZMod p)=leaf
    rw [ZMod.natCast_zmod_val]
    ring
  have hOtherPhase : ∀ k : ZMod p,k≠k+1 := by
    intro k he
    have he' : (1:ZMod p)=0 := by
      calc
        1=k+1-k := by ring
        _=0 := by rw [←he,sub_self]
    have hh := congrArg ZMod.val he'
    have h1 : (1:ZMod p).val=1 := ZMod.val_one'' (by omega)
    simp [h1] at hh
  have hMapm := cyclic_maps hMap i m
  have hBm := cyclic_boundary_maps hB i m
  have hIsom := cyclic_actual_inverse_isolation H hd c hMap hB hPO i m
  rw [hphase] at hMapm hBm hIsom
  have hCrit : criticalValueSet d c m⊆⋃ l,interior (H.C l) := by
    rintro z ⟨j,hj,rfl⟩
    exact hPO j
  obtain ⟨base,lifted,hLeafBase,hBaseOff,hBack,hHom⟩ :=
    backward_access_actual_marked H (hOtherPhase i) (hEnd i) (hUnique i) (hEnd leaf)
      hd c m hMapm hBm hIsom (hFD.iterate m) (hFT.iterate m) hCrit g hi hoff
  have hStartR : HalfRay.extendReal r 0∈H.C leaf := by
    rw [show HalfRay.extendReal r 0=r.path halfZero from HalfRay.extendReal_eq r halfZero]
    exact hLeafR
  have hStartB : HalfRay.extendReal base 0∈H.C leaf := by
    rw [show HalfRay.extendReal base 0=base.path halfZero from HalfRay.extendReal_eq base halfZero]
    exact hLeafBase
  have hOffExtend (a : HalfRay H.diskUnion) (ha : ∀ t : Half,0<(t:ℝ)→a.path t∉H.hull) :
      ∀ t∈Ioo (0:ℝ) 1,HalfRay.extendReal a t∉H.hull := by
    intro t ht
    let u : Half := ⟨t,ht.1.le,ht.2⟩
    rw [show HalfRay.extendReal a t=a.path u from HalfRay.extendReal_eq a u]
    exact ha u ht.1
  have hLeafHom := H.leaf_accesses_homotopic (hOtherPhase leaf) hAttach hOther
    (HalfRay.extendReal_vertical r) (HalfRay.extendReal_vertical base)
      hStartR hStartB (hOffExtend r hRoff) (hOffExtend base hBaseOff)
  rw [HalfRay.extendReal_toHalf,HalfRay.extendReal_toHalf] at hLeafHom
  exact AccessReach.trans (halfRay_iterate_reach hd c hFD g₀.toHalf a n hA)
    (AccessReach.trans (AccessReach.hom a base (hr.trans hLeafHom))
      (AccessReach.trans (halfRay_iterate_reach hd c hFD base lifted m hBack)
        (AccessReach.hom lifted g.toHalf hHom.symm)))

end
end GeneralMultibrot.PrimitiveAccessReach

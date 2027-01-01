/-
SPDX-License-Identifier: Apache-2.0
Backward propagation of actual one-connector incidence in the finite
physical regulated hull, from the designated leaf. This alternative
to the regulated-segment bra_step uses injective local polynomial
sheets and the endpoint ordering of physical connectors.
-/
module
public import GeneralMultibrot.PrimitiveAccessReach

@[expose] public section

open Set Filter Topology Metric Function Complex
open GeneralMultibrot.PrimitivePhysicalAccess GeneralMultibrot.PrimitiveExteriorAccess
open GeneralMultibrot.PrimitiveAccessExhaustion GeneralMultibrot.PrimitiveMarkedContacts
open GeneralMultibrot.PrimitiveAccessReach GeneralMultibrot.LittleCycleDynamics

namespace GeneralMultibrot.PrimitiveConnectorBranch

noncomputable section

/-- Every endpoint of a physical simple connector has nontrivial
connected short subarcs in every actual neighborhood. -/
theorem endpoint_small_arc {γ : unitInterval→ℂ} (hγ : Continuous γ) (hInj : Injective γ)
    {t : unitInterval} (ht : t=0∨t=1) {O : Set ℂ} (hO : O∈𝓝 (γ t)) :
    ∃ S : Set ℂ,IsPreconnected S ∧ S⊆range γ ∧ S⊆O ∧ γ t∈S ∧ ∃ y∈S,y≠γ t := by
  obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp (hγ.continuousAt.preimage_mem_nhds hO)
  let v := min (ε/2) (1/2)
  have hv : 0<v := lt_min (half_pos hε) (by norm_num)
  have hvε : v<ε := (min_le_left _ _).trans_lt (by linarith)
  have hv1 : v<1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨u,hu,huI⟩ : ∃ u : unitInterval,u≠t ∧ uIcc t u⊆ball t ε := by
    rcases ht with rfl|rfl
    · refine ⟨⟨v,hv.le,hv1.le⟩,fun h=>hv.ne' (congrArg Subtype.val h),?_⟩
      intro z hz
      have h : (0:unitInterval)≤(⟨v,hv.le,hv1.le⟩:unitInterval) := by
        change 0≤v
        exact hv.le
      rw [uIcc_of_le h] at hz
      change dist (z:ℝ) 0<ε
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (unitInterval.nonneg z)]
      exact (show (z:ℝ)≤v from hz.2).trans_lt hvε
    · refine ⟨⟨1-v,by linarith,by linarith⟩,fun h=>?_ ,?_⟩
      · have he : 1-v=1 := congrArg Subtype.val h
        linarith
      intro z hz
      have h : (⟨1-v,by linarith,by linarith⟩:unitInterval)≤1 := by
        change 1-v≤1
        linarith
      rw [uIcc_of_ge h] at hz
      change dist (z:ℝ) 1<ε
      rw [Real.dist_eq,abs_of_nonpos (by linarith [unitInterval.le_one z])]
      have he : 1-v≤(z:ℝ) := hz.1
      linarith
  refine ⟨γ '' uIcc t u,isPreconnected_uIcc.image _ hγ.continuousOn,
    image_subset_range _ _,?_ ,mem_image_of_mem _ left_mem_uIcc,γ u,
    mem_image_of_mem _ right_mem_uIcc,fun h=>hu (hInj h)⟩
  rintro _ ⟨z,hz,rfl⟩
  exact hB (huI hz)

/-- Two nontrivial connected subsets of a single physical simple
connector that share the same endpoint also share a distinct point.
This is the interval order in the actual embedded arc. -/
theorem endpoint_connected_overlap {γ : unitInterval→ℂ}
    (hγ : Continuous γ) (hInj : Injective γ) {t : unitInterval} (ht : t=0∨t=1)
    {A B : Set ℂ} (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hAr : A⊆range γ) (hBr : B⊆range γ) (hxA : γ t∈A) (hxB : γ t∈B)
    (hyA : ∃ y∈A,y≠γ t) (hyB : ∃ y∈B,y≠γ t) :
    ∃ z∈A∩B,z≠γ t := by
  have hEmb := (hγ.isClosedEmbedding hInj).isEmbedding
  have hA' : IsPreconnected (γ⁻¹' A) := by
    apply hEmb.toIsInducing.isPreconnected_image.mp
    rwa [image_preimage_eq_of_subset hAr]
  have hB' : IsPreconnected (γ⁻¹' B) := by
    apply hEmb.toIsInducing.isPreconnected_image.mp
    rwa [image_preimage_eq_of_subset hBr]
  obtain ⟨y,hy,hy'⟩ := hyA
  obtain ⟨u,hu⟩ := hAr hy
  obtain ⟨z,hz,hz'⟩ := hyB
  obtain ⟨v,hv⟩ := hBr hz
  have huA : u∈γ⁻¹'A := by change γ u∈A; rwa [hu]
  have hvB : v∈γ⁻¹'B := by change γ v∈B; rwa [hv]
  have hut : u≠t := fun he=>hy' (hu.symm.trans (congrArg γ he))
  have hvt : v≠t := fun he=>hz' (hv.symm.trans (congrArg γ he))
  rcases ht with rfl|rfl
  · have hu0 : (0:unitInterval)<u := lt_of_le_of_ne (by exact u.property.1) (Ne.symm hut)
    have hv0 : (0:unitInterval)<v := lt_of_le_of_ne (by exact v.property.1) (Ne.symm hvt)
    let w := min u v
    have hw : (0:unitInterval)<w := lt_min hu0 hv0
    have hwA : w∈γ⁻¹'A := hA'.ordConnected.out hxA huA ⟨hw.le,min_le_left _ _⟩
    have hwB : w∈γ⁻¹'B := hB'.ordConnected.out hxB hvB ⟨hw.le,min_le_right _ _⟩
    exact ⟨γ w,⟨hwA,hwB⟩,fun h=>hw.ne' (hInj h)⟩
  · have hu1 : u<(1:unitInterval) := lt_of_le_of_ne (by exact u.property.2) hut
    have hv1 : v<(1:unitInterval) := lt_of_le_of_ne (by exact v.property.2) hvt
    let w := max u v
    have hw : w<(1:unitInterval) := max_lt hu1 hv1
    have hwA : w∈γ⁻¹'A := hA'.ordConnected.out huA hxA ⟨le_max_left _ _,hw.le⟩
    have hwB : w∈γ⁻¹'B := hB'.ordConnected.out hvB hxB ⟨le_max_right _ _,hw.le⟩
    exact ⟨γ w,⟨hwA,hwB⟩,fun h=>hw.ne (hInj h)⟩


/-- Actual nearby points outside one disk all lie on some connector
incident with the given disk point. Finite other compact pieces are
removed from the neighborhood. -/
theorem nearby_connector_at {ι κ : Type*} [Finite ι] [Finite κ]
    (H : FinitePhysicalHull ι κ) {i : ι} {x : ℂ} (hx : x∈H.C i) :
    ∀ᶠ y in 𝓝 x,y∈H.hull\H.C i →
      ∃ l,y∈range (H.γ l) ∧ x∈range (H.γ l) := by
  let B := (⋃ k∈{k : ι | k≠i},H.C k)∪⋃ l∈{l : κ | x∉range (H.γ l)},range (H.γ l)
  have hB : IsClosed B :=
    ((toFinite {k : ι | k≠i}).isClosed_biUnion fun k _=>(H.disk_compact k).isClosed).union
      ((toFinite {l : κ | x∉range (H.γ l)}).isClosed_biUnion
        fun l _=>(isCompact_range (H.arcCont l)).isClosed)
  have hxB : x∉B := by
    rintro (h|h)
    · obtain ⟨k,hki,hxk⟩ := mem_iUnion₂.mp h
      exact disjoint_left.mp (H.disjoint k i hki) hxk hx
    · obtain ⟨l,hl,hl'⟩ := mem_iUnion₂.mp h
      exact hl hl'
  filter_upwards [hB.isOpen_compl.mem_nhds hxB] with y hy
  intro hyT
  rcases hyT.1 with h|h
  · obtain ⟨k,hk⟩ := mem_iUnion.mp h
    have hki : k≠i := fun he=>hyT.2 (he ▸ hk)
    exact (hy (Or.inl (mem_iUnion₂.mpr ⟨k,hki,hk⟩))).elim
  · obtain ⟨l,hl⟩ := mem_iUnion.mp h
    exact ⟨l,hl,not_not.mp fun he=>hy (Or.inr (mem_iUnion₂.mpr ⟨l,he,hl⟩))⟩

/-- One-step actual marked branch propagation. Two distinct incident
source connectors would yield overlapping nontrivial connected short
arcs in the single incident target connector, contradicting local
injectivity and the physical subdivision's no-overlap condition.
No global degree-two sign argument is used. -/
theorem unique_connector_step {ι κ : Type*} [Finite ι] [Finite κ]
    (H : FinitePhysicalHull ι κ) {i j : ι} {d : ℕ} (_hd : 2≤d) (c : ℂ)
    (hMap : MapsTo (criticalIter d c) (H.C i) (H.C j))
    (hFT : MapsTo (criticalIter d c) H.hull H.hull)
    (hReg : ∀ x∈frontier (H.C i),deriv (criticalIter d c) x≠0)
    (hIso : DiskLocallyIsolated (criticalIter d c) (H.C i) (H.C j))
    (hEnd_i : SingleEndpointContacts H i) (hEnd_j : SingleEndpointContacts H j)
    (hOverlap : ∀ a b : κ,a≠b→(range (H.γ a)∩range (H.γ b)).Subsingleton)
    (hUnique : UniqueConnectorAt H j) :
    UniqueConnectorAt H i := by
  intro x hx a b hxa hxb
  by_contra hab
  obtain ⟨ta,hta,haEq⟩ := hEnd_i a ⟨x,hx,hxa⟩
  obtain ⟨tb,htb,hbEq⟩ := hEnd_i b ⟨x,hx,hxb⟩
  have hxa' : x=H.γ a ta := mem_singleton_iff.mp (haEq ▸ (show x∈H.C i∩range (H.γ a) from ⟨hx,hxa⟩))
  have hxb' : x=H.γ b tb := mem_singleton_iff.mp (hbEq ▸ (show x∈H.C i∩range (H.γ b) from ⟨hx,hxb⟩))
  let F := criticalIter d c
  have hFx : F x∈H.C j := hMap hx
  have hxB : x∈frontier (H.C i) := ⟨subset_closure hx,fun hi=>
    disjoint_left.mp (H.arcAvoid i a) hi hxa⟩
  have hF : Continuous F := (iterate_holo d c 1).continuous
  have hstrict := ((iterate_holo d c 1).analyticAt x).hasStrictDerivAt.hasStrictFDerivAt_equiv
    (by simpa using hReg x hxB)
  let E := hstrict.toOpenPartialHomeomorph F
  have hxE : x∈E.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hNear := hF.continuousAt.preimage_mem_nhds (nearby_connector_at H hFx)
  have hO : {y | y∈E.source ∧ (F y∈H.C j→y∈H.C i) ∧
      (F y∈H.hull\H.C j→∃ l,F y∈range (H.γ l) ∧ F x∈range (H.γ l))}∈𝓝 x := by
    filter_upwards [E.open_source.mem_nhds hxE,hIso x hxB,hNear] with y h1 h2 h3
    exact ⟨h1,h2,h3⟩
  let O := {y | y∈E.source ∧ (F y∈H.C j→y∈H.C i) ∧
      (F y∈H.hull\H.C j→∃ l,F y∈range (H.γ l) ∧ F x∈range (H.γ l))}
  obtain ⟨A,hAc,hAr,hAO,hAx,⟨u,hu,hu'⟩⟩ := endpoint_small_arc (H.arcCont a) (H.arcInj a) hta
    (show O∈𝓝 (H.γ a ta) from hxa' ▸ hO)
  obtain ⟨B,hBc,hBr,hBO,hBx,⟨v,hv,hv'⟩⟩ := endpoint_small_arc (H.arcCont b) (H.arcInj b) htb
    (show O∈𝓝 (H.γ b tb) from hxb' ▸ hO)
  rw [←hxa'] at hAx hu'
  rw [←hxb'] at hBx hv'
  have hChoose {k : κ} (hk : H.C i∩range (H.γ k)={x}) {y : ℂ}
      (hyk : y∈range (H.γ k)) (hyO : y∈O) (hyx : y≠x) :
      ∃ l,F y∈range (H.γ l)∧F x∈range (H.γ l) := by
    have hyC : y∉H.C i := fun he=>hyx (mem_singleton_iff.mp (hk ▸ (show y∈H.C i∩range (H.γ k) from ⟨he,hyk⟩)))
    exact hyO.2.2 ⟨hFT (Or.inr (mem_iUnion.mpr ⟨k,hyk⟩)),fun he=>hyC (hyO.2.1 he)⟩
  have haEq' : H.C i∩range (H.γ a)={x} := by rwa [←hxa'] at haEq
  have hbEq' : H.C i∩range (H.γ b)={x} := by rwa [←hxb'] at hbEq
  obtain ⟨l,hul,hxl⟩ := hChoose haEq' (hAr hu) (hAO hu) hu'
  have hToL {k : κ} (hk : H.C i∩range (H.γ k)={x}) {S : Set ℂ}
      (hSr : S⊆range (H.γ k)) (hSO : S⊆O) : F '' S⊆range (H.γ l) := by
    rintro _ ⟨y,hy,rfl⟩
    by_cases hyx : y=x
    · exact hyx.symm ▸ hxl
    · obtain ⟨l',hyl',hxl'⟩ := hChoose hk (hSr hy) (hSO hy) hyx
      have he := hUnique (F x) hFx l l' hxl hxl'
      exact he.symm ▸ hyl'
  have hFA := hToL haEq' hAr hAO
  have hFB := hToL hbEq' hBr hBO
  obtain ⟨t,ht,htEq⟩ := hEnd_j l ⟨F x,hFx,hxl⟩
  have htFx : F x=H.γ l t := mem_singleton_iff.mp (htEq ▸ (show F x∈H.C j∩range (H.γ l) from ⟨hFx,hxl⟩))
  have hne (y : ℂ) (hyO : y∈O) (hyx : y≠x) : F y≠F x :=
    fun he=>hyx (E.injOn hyO.1 hxE he)
  obtain ⟨w,hw,hwne⟩ := endpoint_connected_overlap (H.arcCont l) (H.arcInj l) ht
    (hAc.image _ hF.continuousOn) (hBc.image _ hF.continuousOn) hFA hFB
    (htFx ▸ mem_image_of_mem F hAx) (htFx ▸ mem_image_of_mem F hBx)
    ⟨F u,mem_image_of_mem F hu,htFx ▸ hne u (hAO hu) hu'⟩
    ⟨F v,mem_image_of_mem F hv,htFx ▸ hne v (hBO hv) hv'⟩
  obtain ⟨z,hz,hzw⟩ := hw.1
  obtain ⟨z',hz',hz'w⟩ := hw.2
  have he : z=z' := E.injOn (hAO hz).1 (hBO hz').1 (hzw.trans hz'w.symm)
  have hzx : z=x := hOverlap a b hab ⟨hAr hz,he.symm ▸ hBr hz'⟩ ⟨hxa,hxb⟩
  exact hwne (hzw.symm.trans ((congrArg F hzx).trans htFx))


/-- A finite physical subdivision whose distinct connector labels
really have distinct ranks in its one-point-gluing ordering has no
overlapping connector segments. This proves the needed intersection
property from the actual ordered attachment hypothesis. -/
theorem connectors_overlap_subsingleton {ι κ : Type*} [Finite ι] [Finite κ]
    (H : FinitePhysicalHull ι κ) (rank : κ↪ℕ)
    (hRank : ∀ a,rank a<H.N ∧ H.ordered (rank a)=range (H.γ a)) :
    ∀ a b : κ,a≠b→(range (H.γ a)∩range (H.γ b)).Subsingleton := by
  have aux (a b : κ) (hab : rank a<rank b) :
      (range (H.γ a)∩range (H.γ b)).Subsingleton := by
    obtain ⟨w,hw⟩ := H.attach (rank b) (hRank b).1 (by omega)
    have hA : range (H.γ a)⊆GeneralMultibrot.FiniteLeafRemainder.initialPieces H.ordered (rank b) := by
      rw [←(hRank a).2]
      intro z hz
      exact mem_iUnion₂.mpr ⟨rank a,Finset.mem_range.mpr hab,hz⟩
    intro x hx y hy
    have hx' : x∈GeneralMultibrot.FiniteLeafRemainder.initialPieces H.ordered (rank b)∩H.ordered (rank b) :=
      ⟨hA hx.1,(hRank b).2.symm ▸ hx.2⟩
    have hy' : y∈GeneralMultibrot.FiniteLeafRemainder.initialPieces H.ordered (rank b)∩H.ordered (rank b) :=
      ⟨hA hy.1,(hRank b).2.symm ▸ hy.2⟩
    exact (mem_singleton_iff.mp (hw ▸ hx')).trans (mem_singleton_iff.mp (hw ▸ hy')).symm
  intro a b hab
  rcases lt_or_gt_of_ne (fun he=>hab (rank.injective he)) with h|h
  · exact aux a b h
  · rw [inter_comm]
    exact aux b a h

/-- The designated leaf of the actual physical connector subdivision
has precisely the one-connector property. -/
theorem leaf_unique_connector {ι κ : Type*} [Finite ι] [Finite κ]
    (H : FinitePhysicalHull ι κ) {leaf : ι} {j₀ : κ}
    (hOther : ∀ j,j≠j₀→Disjoint (H.C leaf) (range (H.γ j))) :
    UniqueConnectorAt H leaf := by
  intro x hx a b ha hb
  have ha₀ : a=j₀ := by_contra fun h=>disjoint_left.mp (hOther a h) hx ha
  have hb₀ : b=j₀ := by_contra fun h=>disjoint_left.mp (hOther b h) hx hb
  exact ha₀.trans hb₀.symm

/-- Backward propagation from one designated leaf through the entire
actual marked cyclic disk orbit. Regularity at the phase boundary and
local inverse-sheet isolation use the exact polynomial critical values. -/
theorem all_phases_unique_connector {p : ℕ} [NeZero p] {κ : Type*} [Finite κ]
    (H : FinitePhysicalHull (ZMod p) κ) {d : ℕ} (hd : 2≤d) (c : ℂ)
    (leaf : ZMod p) (hLeaf : UniqueConnectorAt H leaf)
    (hEnd : ∀ i,SingleEndpointContacts H i)
    (hOverlap : ∀ a b : κ,a≠b→(range (H.γ a)∩range (H.γ b)).Subsingleton)
    (hMap : ∀ i : ZMod p,MapsTo (criticalIter d c) (H.C i) (H.C (i+1)))
    (hB : ∀ i : ZMod p,MapsTo (criticalIter d c) (frontier (H.C i)) (frontier (H.C (i+1))))
    (hFT : MapsTo (criticalIter d c) H.hull H.hull)
    (hPO : ∀ j,criticalOrbit d c j∈⋃ l,interior (H.C l)) :
    ∀ i,UniqueConnectorAt H i := by
  have step (i : ZMod p) (h : UniqueConnectorAt H (i+1)) : UniqueConnectorAt H i := by
    have hIso := cyclic_actual_inverse_isolation H hd c hMap hB hPO i 1
    have hReg : ∀ x∈frontier (H.C i),deriv (criticalIter d c) x≠0 := by
      intro x hx
      have h1 : (criticalIter d c)^[1] x∉GeneralMultibrot.PolynomialCovering.criticalValueSet d c 1 := by
        intro hn
        obtain ⟨m,hm,he⟩ := hn
        change criticalOrbit d c m=criticalIter d c x at he
        exact disjoint_left.mp (frontier_avoids_all_interiors H (i+1)) (hB i hx) (he ▸ hPO m)
      exact (by simpa using iterate_deriv_ne_zero hd c 1 h1)
    exact unique_connector_step H hd c (hMap i) hFT hReg (by simpa using hIso)
      (hEnd i) (hEnd (i+1)) hOverlap h
  have key : ∀ n : ℕ,∀ i : ZMod p,i+(n:ZMod p)=leaf→UniqueConnectorAt H i := by
    intro n
    induction n with
    | zero =>
      intro i hi
      have hei : i=leaf := by simpa using hi
      exact hei.symm ▸ hLeaf
    | succ n ih =>
      intro i hi
      apply step i
      apply ih (i+1)
      push_cast at hi
      linear_combination hi
  intro i
  exact key (leaf-i).val i (by rw [ZMod.natCast_zmod_val];ring)

/-- Genuine complete actual access exhaustion from a finite marked
one-point attachment subdivision and one leaf disk. Unlike the first
integrated version, unique-connector incidence at all other disks is
now derived from leaf incidence and the actual polynomial; even the
pairwise connector non-overlap follows from their marked ranks. -/
theorem actual_access_exhaustion_from_leaf {p : ℕ} [NeZero p] {κ : Type*} [Finite κ]
    (H : FinitePhysicalHull (ZMod p) κ) (hp : 2≤p)
    {d : ℕ} (hd : 2≤d) (c : ℂ) (leaf : ZMod p) (j₀ : κ)
    (hAttach : H.C leaf∩range (H.γ j₀)={H.γ j₀ 0})
    (hOther : ∀ j,j≠j₀→Disjoint (H.C leaf) (range (H.γ j)))
    (hEnd : ∀ i,SingleEndpointContacts H i) (rank : κ↪ℕ)
    (hRank : ∀ a,rank a<H.N ∧ H.ordered (rank a)=range (H.γ a))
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
  have hUnique := all_phases_unique_connector H hd c leaf (leaf_unique_connector H hOther)
    hEnd (connectors_overlap_subsingleton H rank hRank) hMap hB hFT hPO
  exact actual_access_exhaustion H hp hd c leaf j₀ hAttach hOther hEnd hUnique hMap hOnto hB hFT hFin hPO hJ g₀ g hoff

end
end GeneralMultibrot.PrimitiveConnectorBranch

/-
SPDX-License-Identifier: Apache-2.0
Actual finite iterate inverse-hull contacts for arbitrary-degree
superattracting centers; used in the primitive safe-corner backward
access step. Adapted from Kurik KahnTreeBase.touch_fin, with true
dth-root rotations and at-most-one contact of distinct Fatou closures.
-/
module
public import GeneralMultibrot.CenterPrimitiveBranch
public import GeneralMultibrot.PrimitiveArcTrim

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveConnector GeneralMultibrot.CenterPrimitiveBranch
open GeneralMultibrot.CenterRegulatedMaps GeneralMultibrot.CenterRegulatedCollision
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.PrimitiveRegulatedTopology
open GeneralMultibrot.PrimitivePathArcs GeneralMultibrot.PrimitiveFiniteRegulatedHull
open GeneralMultibrot.PrimitiveArcTrim GeneralMultibrot.CenterFatouNull
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.PrimitiveMarkedContacts
open scoped Classical

namespace GeneralMultibrot.CenterPrimitivePreimageContacts
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

/-- Exact finite off-disk closure contacts of one genuine regulated
arc: at most the two endpoints of the arc's closed disk preimage interval. -/
theorem arc_off_closed_phase_finite {K : Set ℂ} {φ : Set ℂ→ℂ→ℂ} (H : Cont K φ)
    {V A : Set ℂ} (hV : Comp K V) {x y : ℂ} (hA : Arc x y A) (hAK : A⊆K) :
    (closure (A\closure V)∩closure V).Finite := by
  obtain ⟨γ,a,b,hab,hc,hi,rfl,rfl,rfl⟩ := hA
  have hK : MapsTo γ (Icc a b) K := fun t ht=>hAK (mem_image_of_mem γ ht)
  obtain ⟨u,hu,v,hv,hEq⟩ := closed_phase_parameter_interval H hV hab hc hi hK
  rcases hEq with hEq|hEq
  · refine finite_empty.subset ?_
    intro w hw
    have hAc := (isCompact_Icc.image_of_continuousOn hc).isClosed
    obtain ⟨t,ht,rfl⟩ := closure_minimal sdiff_subset hAc hw.1
    have hh : t∈Icc a b∩γ ⁻¹' closure V := ⟨ht,hw.2⟩
    rwa [hEq] at hh
  · let B := γ '' Icc a u∪γ '' Icc v b
    have hBcl : IsClosed B :=
      (isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc le_rfl hu.2))).isClosed.union
        (isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc hv.1 le_rfl))).isClosed
    have hAB : (γ '' Icc a b)\closure V⊆B := by
      rintro w ⟨⟨r,hr,rfl⟩,hOut⟩
      have hN : r∉Icc u v := fun h=>hOut ((hEq.symm ▸ h : r∈Icc a b∩γ ⁻¹' closure V).2)
      by_cases hru : r≤u
      · exact Or.inl ⟨r,⟨hr.1,hru⟩,rfl⟩
      · exact Or.inr ⟨r,⟨by by_contra! h;exact hN ⟨(lt_of_not_ge hru).le,h.le⟩,hr.2⟩,rfl⟩
    refine ((finite_singleton (γ v)).insert (γ u)).subset ?_
    intro w hw
    rcases closure_minimal hAB hBcl hw.1 with h|h
    · obtain ⟨r,hr,rfl⟩ := h
      have hJ : r∈Icc a b∩γ ⁻¹' closure V := ⟨Icc_subset_Icc le_rfl hu.2 hr,hw.2⟩
      rw [hEq] at hJ
      have he := le_antisymm hr.2 hJ.1
      exact Or.inl (congrArg γ he)
    · obtain ⟨r,hr,rfl⟩ := h
      have hJ : r∈Icc a b∩γ ⁻¹' closure V := ⟨Icc_subset_Icc hv.1 le_rfl hr,hw.2⟩
      rw [hEq] at hJ
      exact Or.inr (congrArg γ (le_antisymm hJ.2 hr.1))

def preVertices (d p : ℕ) (c : ℂ) (m : ℕ) : Set ℂ :=
  (criticalIter d c)^[m] ⁻¹' orbitVertices d p c

def prePhases (d p : ℕ) (c : ℂ) (m : ℕ) : Set (Set ℂ) :=
  {V | Comp (filledJuliaSet d c) V ∧ ∃ i : Fin p,(criticalIter d c)^[m] '' V=U d c i}

variable {d p : ℕ} {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
local notation "K" => filledJuliaSet d c
local notation "T" => Tr d c M.φ
local notation "F" => criticalIter d c
local notation "D(" i ")" => closure (U d c i)
local notation "⟦" x ", " y "⟧" => seg K M.φ x y

include hd hc M

theorem preVertices_finite (m : ℕ) : (preVertices d p c m).Finite := by
  have hY := (actual_orbit_fin hd hc M).fin
  have he : preVertices d p c m=⋃ y∈orbitVertices d p c,{w | F^[m] w=y} := by
    ext w;constructor
    · intro h
      exact mem_iUnion₂.2 ⟨F^[m] w,h,rfl⟩
    · intro h
      obtain ⟨y,hy,he⟩ := mem_iUnion₂.1 h
      change F^[m] w∈orbitVertices d p c
      exact he.symm ▸ hy
  rw [he]
  exact hY.biUnion fun y _=>actual_iterate_finite_fiber hd c m y

theorem prePhases_finite (m : ℕ) : (prePhases d p c m).Finite := by
  refine (finite_iUnion fun i : Fin p=>finite_component_preimages hd c m (compU hd hc i).nonempty).subset ?_
  intro V hV
  obtain ⟨hV,i,hi⟩ := hV
  exact mem_iUnion.2 ⟨i,hV,hi⟩

theorem filled_preimage_iterate (m : ℕ) : F^[m] ⁻¹' K=K := by
  induction m with
  | zero=>simp
  | succ m ih=>
    ext z
    rw [mem_preimage,iterate_succ_apply']
    change F^[m] z∈F ⁻¹' K↔_
    rw [preimage_filledJuliaSet hd c,←mem_preimage,ih]

theorem preVertices_fill (m : ℕ) : preVertices d p c m⊆K := by
  intro w hw
  have h := (actual_orbit_fin hd hc M).hY hw
  change w∈F^[m] ⁻¹' K at h
  rwa [filled_preimage_iterate hd hc M m] at h

theorem orbit_all_in_vertices (n : ℕ) : Z d c n∈orbitVertices d p c := by
  rw [zMod hc n]
  exact ⟨n%p,Nat.mod_lt _ hc.periodic.1,rfl⟩

/-- Every actual preimage of a rooted regulated segment belongs to
a rooted regulated segment ending at a true preimage of one of its
endpoints. This is valid for arbitrary d by true rotation invariance. -/
theorem lift_rooted_segment {z w : ℂ} (hz : z∈K) (hw : F w∈⟦0,z⟧) :
    ∃ v : ℂ,(F v=0∨F v=z) ∧ w∈⟦0,v⟧ := by
  have hcK : c∈K := by
    have h := zFill hd hc 1
    simpa [Z,criticalIter,zero_pow (by omega : d≠0)] using h
  have hPart : F w∈⟦c,0⟧∨F w∈⟦c,z⟧ := by
    rcases tri M (zeroFill hd hc) hz hcK hw with h|h
    · exact Or.inl (by rwa [sym M hcK (zeroFill hd hc)] )
    · exact Or.inr h
  obtain ⟨t,ht,hwt⟩ : ∃ t : ℂ,(t=0∨t=z) ∧ F w∈⟦c,t⟧ := by
    rcases hPart with h|h
    · exact ⟨0,Or.inl rfl,h⟩
    · exact ⟨z,Or.inr rfl,h⟩
  have htK : t∈K := ht.elim (fun h=>h.symm ▸ zeroFill hd hc) (fun h=>h.symm ▸ hz)
  obtain ⟨v,hv⟩ := criticalIter_surjective d (by omega) c t
  have hvK : v∈K := by
    have h : v∈F ⁻¹' K := by
      change F v∈K
      rwa [hv]
    rwa [preimage_filledJuliaSet hd c] at h
  have him := marked_seg_forward_from_zero hd M (zeroFill hd hc) hvK
  rw [hv] at him
  obtain ⟨u,hu,he⟩ : F w∈F '' ⟦0,v⟧ := him.symm ▸ hwt
  obtain ⟨ζ,hζ,hwζ⟩ := actual_fiber_rotation hd he
  have hRot := marked_seg_rotate hd M hζ (zeroFill hd hc) hvK
  rw [mul_zero] at hRot
  have hwR : w∈⟦0,ζ*v⟧ := hRot ▸ ⟨u,hu,hwζ.symm⟩
  have hF : F (ζ*v)=F v := by simp [criticalIter,mul_pow,hζ]
  refine ⟨ζ*v,?_,hwR⟩
  rw [hF,hv]
  exact ht

/-- Actual inverse image of a closed Fatou phase through a finite
iterate is covered by genuine preimage Fatou closures. -/
theorem iterate_fatou_preimage_closure {W : Set ℂ} (hW : Comp K W) (m : ℕ)
    {w : ℂ} (hw : F^[m] w∈closure W) :
    ∃ V,Comp K V ∧ F^[m] '' V=W ∧ w∈closure V := by
  induction m generalizing w with
  | zero=>exact ⟨W,hW,by simp,hw⟩
  | succ m ih=>
    rw [iterate_succ_apply] at hw
    obtain ⟨V,hV,hMap,hv⟩ := ih hw
    obtain ⟨S,hS,hSV,hs⟩ := fatou_preimage_closure hd hV hv
    refine ⟨S,hS,?_,hs⟩
    rw [iterate_succ,image_comp]
    change F^[m] '' (F '' S)=W
    rwa [hSV]

/-- Every point of the actual m-fold inverse hull is in a genuine
closed preimage phase or one of finitely many true rooted regulated
arcs. This is a cover; no nonexistent inverse-hull triangulation is
assumed. -/
theorem actual_preimage_hull_cover (m : ℕ) :
    F^[m] ⁻¹' T⊆(⋃ V∈prePhases d p c m,closure V)∪⋃ y∈preVertices d p c m,⟦0,y⟧ := by
  intro w hw
  rcases (show F^[m] w∈T from hw) with ⟨i,hi⟩|⟨i,hi⟩
  · rw [Vmod hc i] at hi
    obtain ⟨V,hV,hMap,hwV⟩ := iterate_fatou_preimage_closure hd hc M (compU hd hc (i%p)) m hi
    exact Or.inl (mem_iUnion₂.2 ⟨V,⟨hV,⟨⟨i%p,Nat.mod_lt _ hc.periodic.1⟩,hMap⟩⟩,hwV⟩)
  · right
    have hArc : ∀ m : ℕ,∀ w y : ℂ,y∈orbitVertices d p c→F^[m] w∈⟦0,y⟧→
        ∃ v∈preVertices d p c m,w∈⟦0,v⟧ := by
      intro n
      induction n with
      | zero=>intro w y hy h;exact ⟨y,hy,h⟩
      | succ n ih=>
        intro w y hy h
        rw [iterate_succ_apply] at h
        obtain ⟨z,hz,hwz⟩ := ih (F w) y hy h
        obtain ⟨v,hFv,hwv⟩ := lift_rooted_segment hd hc M (preVertices_fill hd hc M n hz) hwz
        refine ⟨v,?_,hwv⟩
        change F^[n+1] v∈orbitVertices d p c
        rw [iterate_succ_apply]
        rcases hFv with h|h
        · rw [h]
          exact orbit_all_in_vertices hd hc M n
        · rw [h]
          exact hz
    obtain ⟨v,hv,hwv⟩ := hArc m w (Z d c i) (orbit_all_in_vertices hd hc M i) hi
    exact mem_iUnion₂.2 ⟨v,hv,hwv⟩

/-- True m-fold inverse-hull outside contact set with any actual
closed phase is finite. Distinct genuine Fatou closures can meet in
at most one point; each finite rooted arc has at most two outside
contacts. No closure-disjointness of the inverse preimage phases is
needed. -/
theorem actual_iterate_hull_contacts_finite (m e : ℕ) :
    (closure (F^[m] ⁻¹' T\D(e))∩D(e)).Finite := by
  let Vs : Set (Set ℂ) := {V∈prePhases d p c m | V≠U d c e}
  let A : Set ℂ := ⋃ V∈Vs,closure V
  let B : Set ℂ := ⋃ y∈preVertices d p c m,closure (⟦0,y⟧\D(e))
  have hVs : Vs.Finite := (prePhases_finite hd hc M m).subset fun V hV=>hV.1
  have hA : IsClosed A := hVs.isClosed_biUnion fun _ _=>isClosed_closure
  have hB : IsClosed B := (preVertices_finite hd hc M m).isClosed_biUnion fun _ _=>isClosed_closure
  have hsub : F^[m] ⁻¹' T\D(e)⊆A∪B := by
    intro w hw
    rcases actual_preimage_hull_cover hd hc M m hw.1 with h|h
    · obtain ⟨V,hV,hwV⟩ := mem_iUnion₂.1 h
      exact Or.inl (mem_iUnion₂.2 ⟨V,⟨hV,fun he=>hw.2 (he ▸ hwV)⟩,hwV⟩)
    · obtain ⟨y,hy,hwY⟩ := mem_iUnion₂.1 h
      exact Or.inr (mem_iUnion₂.2 ⟨y,hy,subset_closure ⟨hwY,hw.2⟩⟩)
  have hFinA : (A∩D(e)).Finite := by
    refine (hVs.biUnion fun V hV=>(M.cont.cl_inter hV.1.1 (compU hd hc e) hV.2).finite).subset ?_
    intro w hw
    obtain ⟨V,hV,hwV⟩ := mem_iUnion₂.1 hw.1
    exact mem_iUnion₂.2 ⟨V,hV,hwV,hw.2⟩
  have hFinB : (B∩D(e)).Finite := by
    refine ((preVertices_finite hd hc M m).biUnion fun y hy=>arc_off_closed_phase_finite M.cont (compU hd hc e)
      (M.cont.seg_spec arcFact (zeroFill hd hc) (preVertices_fill hd hc M m hy)).1
      (fun w hw=>segK M (zeroFill hd hc) (preVertices_fill hd hc M m hy) hw)).subset ?_
    intro w hw
    obtain ⟨y,hy,hwY⟩ := mem_iUnion₂.1 hw.1
    exact mem_iUnion₂.2 ⟨y,hy,hwY,hw.2⟩
  apply (hFinA.union hFinB).subset
  intro w hw
  rcases closure_minimal hsub (hA.union hB) hw.1 with h|h
  · exact Or.inl ⟨h,hw.2⟩
  · exact Or.inr ⟨h,hw.2⟩

end
end GeneralMultibrot.CenterPrimitivePreimageContacts

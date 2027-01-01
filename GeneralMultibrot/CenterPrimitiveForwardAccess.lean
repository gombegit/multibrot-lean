/-
SPDX-License-Identifier: Apache-2.0
Actual primitive center forward access exhaustion for arbitrary-degree
unicritical maps. Removes the abstract FinitePhysicalHull and cyclic
surjectivity premises of the generic verified path-shrink/repair step.
-/
module
public import GeneralMultibrot.CenterPrimitiveAccessExhaustion
public import GeneralMultibrot.PrimitiveLiftShrink

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveConnector GeneralMultibrot.CenterPrimitiveAccessExhaustion
open GeneralMultibrot.CenterPrimitiveHullExterior GeneralMultibrot.CenterPrimitiveLeafAccess
open GeneralMultibrot.CenterDynamicalLC GeneralMultibrot.CenterFatouNull
open GeneralMultibrot.PrimitiveExteriorAccess GeneralMultibrot.PrimitiveHullExterior
open GeneralMultibrot.PrimitiveAccessExhaustion GeneralMultibrot.PrimitiveLiftShrink
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.PolynomialCovering
open scoped Classical

namespace GeneralMultibrot.CenterPrimitiveForwardAccess
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

variable {d p : ℕ} {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
local notation "K" => filledJuliaSet d c
local notation "T" => Tr d c M.φ
local notation "F" => criticalIter d c
local notation "D" => phaseDisks d p c
local notation "C(" i ")" => closure (U d c i)
local notation "L" => closure (U d c 1)

include hd hc M

/-- Actual true map between any two closed cyclic phases through a
finite iterate is onto, not merely locally onto its interior. -/
theorem iterate_phase_onto (e n : ℕ) : F^[n] '' C(e)=C(e+n) := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [iterate_succ',image_comp,ih,show e+(n+1)=e+n+1 by omega,VclImage hd hc M]

/-- From the genuine critical-value closed phase every point of any
other phase is accessible by a cofinal sequence of actual iterate
preimages. -/
theorem actual_leaf_preimage_cofinal (e : Fin p) {w : ℂ} (hw : w∈C(e)) (N : ℕ) :
    ∃ n≥N,∃ y∈L,F^[n] y=w := by
  let n := (e.val+p-1)+p*N
  have hn : N≤n := (Nat.le_mul_of_pos_left N hc.periodic.1).trans (Nat.le_add_left ..)
  have he : 1+n=e.val+p*(N+1) := by dsimp [n];rw [Nat.mul_succ];omega
  have hem : (1+n)%p=e.val := by
    rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt e.isLt]
  have hEq : F^[n] '' L=C(e) := by
    rw [iterate_phase_onto hd hc M 1 n,Vmod hc (1+n),hem]
  have hw' : w∈F^[n] '' L := hEq.symm ▸ hw
  exact ⟨n,hn,hw'⟩

theorem critical_orbit_in_phase_union_interior (j : ℕ) : criticalOrbit d c j∈interior D := by
  have hU : U d c j⊆D := fun w hw=>phase_subset_union hd hc M j (subset_closure hw)
  exact interior_maximal hU (compU hd hc j).isOpen (mem_connectedComponentIn (zInt hd hc j))

/-- Every true vertical access, even if its early path meets the
actual hull, has an arbitrarily deep physical iterate lift whose
small initial part can be properly homotoped off the hull, at the
actual critical-value leaf. -/
theorem actual_primitive_forward_access
    (hDisj : ∀ i<p,∀ j<p,i≠j→Disjoint (closure (U d c i)) (closure (U d c j))) (hp : 2≤p)
    {γ : ℝ→ℂ} (g : VerticalArc D γ) :
    ∀ N : ℕ,∃ n≥N,∃ lifted repaired : HalfRay D,
      (∀ t : Half,F^[n] (lifted.path t)=g.toHalf.path t) ∧
      repaired.path halfZero∈L ∧
      (∀ t : Half,0<(t:ℝ)→ repaired.path t∉T) ∧ lifted.Homotopic repaired := by
  intro N
  have hCD : L⊆D := phase_subset_union hd hc M 1
  have hDT := phase_union_subset_hull hd hc M
  obtain ⟨X⟩ := actual_primitive_center_exterior hd hc M hDisj
  obtain ⟨N',⟨A⟩⟩ := actual_primitive_leaf_collar hd hc M hDisj hp
  obtain ⟨ε,hε,hRepair⟩ := repair_small_prefix_off_hull X.strip A (Vcompact hd hc M 1)
    hCD hDT X.onto
  obtain ⟨i,hi⟩ : ∃ i : Fin p,γ 0∈C(i) := mem_iUnion.1 g.start
  have hPO := critical_orbit_in_phase_union_interior hd hc M
  have hAvoid (t : ℝ) (ht : t∈Ico (0:ℝ) 1) (j : ℕ) : γ t≠criticalOrbit d c j := by
    intro he
    rcases ht.1.eq_or_lt with hz|hz
    · rw [←hz] at he
      exact vertical_start_not_interior g (he ▸ hPO j)
    · exact g.avoid t ⟨hz,ht.2⟩ (he ▸ interior_subset (hPO j))
  obtain ⟨R,hR⟩ := (trCompact hd hc M).isBounded.exists_norm_le
  obtain ⟨η,hη,hTop⟩ := g.top R
  let b := max (1-η/2) (1/2)
  have hb : 0<b := lt_max_of_lt_right (by norm_num)
  have hb' : b<1 := max_lt (by linarith) (by norm_num)
  have hTail : ∀ t∈Ico b 1,γ t∉T := by
    intro t ht hn
    have h1 := (le_max_left (1-η/2) (1/2)).trans ht.1
    exact not_lt_of_ge (hR _ hn) (hTop t ⟨hb.trans_le ht.1,ht.2⟩ (by linarith))
  obtain ⟨hFin,_,_⟩ := center_finite_interiority hd hc
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp
    (shrink hd c hFin hb.le (g.cont.mono (fun t ht=>⟨ht.1,ht.2.trans_lt hb'⟩))
      (fun t ht=>hAvoid t ⟨ht.1,ht.2.trans_lt hb'⟩) hε)
  obtain ⟨n,hn,y,hy,hy'⟩ := actual_leaf_preimage_cofinal hd hc M i hi (max N n₀)
  have hU : ∀ t : Half,g.toHalf.path t∉criticalValueSet d c n := by
    intro t
    rw [not_mem_criticalValueSet_iff]
    exact fun j _ _=>hAvoid t t.property j
  obtain ⟨a,ha,hLift⟩ := lift_actual_polynomial_iterate_halfRay (n:=n) hd c
    (phase_union_maps hd hc M) g.toHalf hU (hCD hy) hy'
  have hA0 : a.path halfZero∈L := ha.symm ▸ hy
  have hJ' : a.path halfZero∈frontier K := by
    apply fatou_frontier_in_julia hd (compU hd hc 1)
    rw [←actual_closed_phase_boundary hd hc M 1 (by omega)]
    refine ⟨subset_closure hA0,fun h=>?_⟩
    apply vertical_start_not_interior (HalfRay.extendReal_vertical a)
    rw [show HalfRay.extendReal a 0=a.path halfZero from HalfRay.extendReal_eq a halfZero]
    exact interior_mono hCD h
  let δ := HalfRay.extendReal a
  have hδ0 : δ 0=a.path halfZero := HalfRay.extendReal_eq a halfZero
  have hδc : ContinuousOn δ (Icc 0 b) :=
    (HalfRay.extendReal_vertical a).cont.mono (fun t ht=>⟨ht.1,ht.2.trans_lt hb'⟩)
  have hδLift : ∀ t∈Icc 0 b,F^[n] (δ t)=γ t := by
    intro t ht
    let u : Half := ⟨t,ht.1,ht.2.trans_lt hb'⟩
    rw [show δ t=a.path u from HalfRay.extendReal_eq a u]
    exact hLift u
  have hδJ : δ 0∈frontier K := hδ0.symm ▸ hJ'
  have hSmall : ∀ t : Half,(t:ℝ)≤b→dist (a.path t) (a.path halfZero)<ε := by
    intro t ht
    have h := hn₀ n ((le_max_right _ _).trans hn) δ hδc hδLift hδJ t ⟨t.property.1,ht⟩
    rwa [show δ t=a.path t from HalfRay.extendReal_eq a t,hδ0] at h
  have hMapT : MapsTo F T T := fun _ h=>trImage hd hc M h
  have hTail' : ∀ t : Half,b≤(t:ℝ)→a.path t∉T := by
    intro t ht hn'
    apply hTail t ⟨ht,t.property.2⟩
    change g.toHalf.path t∈T
    rw [←hLift t]
    exact (hMapT.iterate n) hn'
  obtain ⟨r,hr,hLeaf,hoff,_⟩ := hRepair a hA0 b hb hb' hSmall hTail'
  exact ⟨n,(le_max_left _ _).trans hn,a,r,hLift,hLeaf,hoff,hr⟩

end
end GeneralMultibrot.CenterPrimitiveForwardAccess

/-
SPDX-License-Identifier: Apache-2.0
Actual unique dividing attachment of the critical-value phase in the
closure-disjoint center case, fixed by the true period return. The
other root-of-unity preimages are excluded uniformly over the finitely
many noncritical phase steps, rather than assuming a boundary lift.
-/
module
public import GeneralMultibrot.CenterPrimitiveHull
public import GeneralMultibrot.CenterUnsharedMarkPeriod

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterMarkedCoordinates GeneralMultibrot.CenterRegulatedMaps
open GeneralMultibrot.CenterContactClassification GeneralMultibrot.CenterFatouNull
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.CenterUniformExpansion
open GeneralMultibrot.CenterUnsharedMarkPeriod GeneralMultibrot.CenterInternalFixedMarks GeneralMultibrot.CenterContactDynamics
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.PrimitiveRegulatedCore
open GeneralMultibrot.PrimitiveRegulatedTopology GeneralMultibrot.PrimitivePathArcs

namespace GeneralMultibrot.CenterPrimitiveAttachment
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

variable {d p : ℕ} {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
local notation "K" => filledJuliaSet d c
local notation "F" => criticalIter d c
local notation "T" => Tr d c M.φ
local notation "⟦" x ", " y "⟧" => seg K M.φ x y
local notation "D(" i ")" => closure (U d c i)

include hd hc

/-- Actual critical Fatou component is invariant under each exact dth
root rotation because the physical center 0 is fixed. -/
theorem critical_component_rotation {ζ : ℂ} (hζ : ζ^d=1) :
    (fun w : ℂ=>ζ*w) '' fatouComponent d c 0=fatouComponent d c 0 := by
  have hzne : ζ≠0 := by intro h;simp [h,zero_pow (by omega : d≠0)] at hζ
  let e := Homeomorph.mulLeft₀ ζ hzne
  have hK : e '' K=K := actual_rotation_filled hd c hζ
  have hI : e '' interior K=interior K := by rw [e.image_interior,hK]
  have h0 : (0:ℂ)∈interior K := zInt hd hc 0
  have he := e.image_connectedComponentIn h0
  rw [hI] at he
  simpa [e,fatouComponent] using he

omit hd

/-- The actual critical phase closure at index p equals index zero. -/
theorem phaseAtPeriod : U d c p=U d c 0 := by
  unfold U
  rw [show Z d c p=0 from hc.periodic.2,show Z d c 0=0 from rfl]

include hd M

/-- All preimages of the closed critical-value phase lie in the actual
critical phase closure: the d root rotations of that disk coincide. -/
theorem no_outside_critical_preimage {w : ℂ} (hw : w∉D(p)) : F w∉D(p+1) := by
  intro h
  obtain ⟨ζ,hζ,he⟩ := Vpre hd hc M h
  rw [phaseAtPeriod hc,actual_rotation_closure hd hζ,show (fun w : ℂ=>ζ*w) '' U d c 0=U d c 0 from critical_component_rotation hd hc hζ] at he
  exact hw (by rwa [phaseAtPeriod hc])

/-- Actual iterates of phase-hull points stay in that same physical hull. -/
lemma trIter (j : ℕ) {w : ℂ} (hw : w∈T) : F^[j] w∈T := by
  induction j with
  | zero => exact hw
  | succ j ih => rw [iterate_succ_apply'];exact trImage hd hc M ih

lemma phaseIter {q : ℂ} (hq : q∈D(1)) (j : ℕ) : F^[j] q∈D(1+j) := by
  induction j with
  | zero => simpa using hq
  | succ j ih => rw [iterate_succ_apply',show 1+(j+1)=1+j+1 by omega];exact Vstep hd hc M ih

variable (hDisj : ∀ i<p,∀ j<p,i≠j→Disjoint (closure (U d c i)) (closure (U d c j)))
include hDisj

lemma zero_not_phase {e : ℕ} (he : 0<e) (hep : e<p) : (0:ℂ)∉D(e) := by
  intro h
  have hne : (0:ℕ)≠e := by omega
  have hSep := hDisj 0 hc.periodic.1 e hep hne
  have hz : (0:ℂ)∈D(0) := zV hd hc 0
  exact Set.disjoint_left.mp hSep hz h

/-- Since the critical-value phase is a leaf, its compact-hull exterior
remainder is path connected in regulated arcs and has at most one
physical attachment to that closed phase. -/
theorem primitive_leaf_contact_unique (hp : 2≤p) : (closure (T\D(1))∩D(1)).Subsingleton := by
  have hLeaf := leafOne hd hc M hDisj hp
  have h0p : (1:ℕ)<p := by omega
  have h0n := zero_not_phase hd hc M hDisj (by norm_num : 0<1) h0p
  have h0 : (0:ℂ)∈T\D(1) := ⟨Or.inl ⟨0,zV hd hc 0⟩,h0n⟩
  have hTpre : IsPreconnected (T\D(1)) := by
    refine isPreconnected_of_forall (0:ℂ) fun w hw=>?_
    have hwK := trFill hd hc M hw.1
    obtain ⟨hA,hR⟩ := M.cont.seg_spec arcFact (zeroFill hd hc) hwK
    exact ⟨⟦0,w⟧,fun t ht=>⟨trSeg hd hc M h0.1 hw.1 ht,hLeaf 0 h0.1 w hw.1 h0.2 hw.2 t ht⟩,hA.left_mem,hA.right_mem,hA.isPreconnected⟩
  have hSub : T\D(1)⊆K\D(1) := fun w hw=>⟨trFill hd hc M hw.1,hw.2⟩
  have hComp := hTpre.subset_connectedComponentIn h0 hSub
  exact (M.cont.one (U d c 1) (compU hd hc 1) 0 (hSub h0)).anti (inter_subset_inter_left _ (closure_mono hComp))

/-- There is a first physical attachment q of the true critical-value
phase along the actual regulated segment from critical point 0 to
critical value. It is a Julia point strictly between those endpoints. -/
theorem primitive_leaf_contact_exists (hp : 2≤p) : ∃ q∈⟦0,Z d c 1⟧,
    q∈closure (T\D(1))∩D(1) ∧ q∈frontier K ∧ q≠0 ∧ q≠Z d c 1 := by
  have h0K := zeroFill hd hc
  have h1K := zFill hd hc 1
  have h0D : (0:ℂ)∉D(1) := zero_not_phase hd hc M hDisj (by norm_num) (by omega)
  obtain ⟨hA,hReg⟩ := M.cont.seg_spec arcFact h0K h1K
  obtain ⟨q,hq,A',hSub,hA',hFirst⟩ := hA.first isClosed_closure (zV hd hc 1)
  have hqSeg := hSub hA'.right_mem
  have hqK := Vfill hd hc M hq
  have hq0 : q≠0 := fun h=>h0D (h ▸ hq)
  have hFirst' : ⟦0,q⟧∩D(1)={q} := by rw [M.cont.seg_eq jordanFact arcFact hA' (hReg.mono hSub)];exact hFirst
  have hqCl : q∈closure (T\D(1)) := by
    apply Metric.mem_closure_iff.2
    intro ε hε
    obtain ⟨r,hr,hr0,hrd⟩ := M.cont.seg_near arcFact hqK h0K hq0 hε
    rw [sym M hqK h0K] at hr
    have hrT : r∈T := Or.inr ⟨1,sub1 M h0K h1K hqSeg hr⟩
    have hrD : r∉D(1) := by
      intro h
      have hr' : r∈⟦0,q⟧∩D(1) := ⟨hr,h⟩
      rw [hFirst'] at hr'
      exact hr0 (mem_singleton_iff.1 hr')
    exact ⟨r,⟨hrT,hrD⟩,by rwa [dist_comm]⟩
  have hqU : q∉U d c 1 := by
    intro h
    obtain ⟨w,hwU,hwT⟩ := mem_closure_iff_nhds.1 hqCl (U d c 1) ((compU hd hc 1).isOpen.mem_nhds h)
    exact hwT.2 (subset_closure hwU)
  have hqJ : q∈frontier K := fatou_frontier_in_julia hd (compU hd hc 1) (by rw [(compU hd hc 1).isOpen.frontier_eq];exact ⟨hq,hqU⟩)
  exact ⟨q,hqSeg,⟨hqCl,hq⟩,hqJ,hq0,fun h=>hqU (h ▸ mem_connectedComponentIn (zInt hd hc 1))⟩

/-- Near the physical leaf attachment, iterating once through all phases
cannot land in the closed critical-value phase if the starting point
is outside it. At noncritical phases this is the finite Bad-set
avoidance; the last critical phase has no other rotated preimage. -/
theorem attachment_near_return_avoid (hp : 2≤p) {q : ℂ} (hq : q∈D(1)) :
    ∀ᶠ w in 𝓝 q,w∉D(1)→F^[p] w∉D(1) := by
  have hNo0 : ∀ e<p,0<e→(0:ℂ)∉D(e) := by
    intro e hep he
    exact zero_not_phase hd hc M hDisj he hep
  have hNear : ∀ᶠ w in 𝓝 q,∀ j∈Finset.range (p-1),F^[j] w∉Bad d c (1+j) := by
    refine (eventually_all_finite ((Finset.range (p-1)).finite_toSet)).2 ?_
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hqBad := V_not_bad hd hc M (hNo0 (1+j) (by omega) (by omega)) (phaseIter hd hc M hq j)
    exact (iterate_holo d c j).continuous.continuousAt.eventually ((badClosed hd hc M (1+j)).isOpen_compl.mem_nhds hqBad)
  filter_upwards [hNear] with w hw hOutside
  have hIter : ∀ j≤p-1,F^[j] w∉D(1+j) := by
    intro j
    induction j with
    | zero => intro _;simpa using hOutside
    | succ j ih =>
      intro hj
      rw [iterate_succ_apply',show 1+(j+1)=1+j+1 by omega]
      exact avoid_image hd hc M (ih (by omega)) (hw j (Finset.mem_range.2 (by omega)))
  have hLast := hIter (p-1) le_rfl
  rw [show 1+(p-1)=p by omega] at hLast
  have he := no_outside_critical_preimage hd hc M hLast
  have hVper : U d c (p+1)=U d c 1 := by
    rw [Vmod hc (p+1),show (p+1)%p=1 by simp [Nat.add_mod,Nat.mod_eq_of_lt (by omega : 1<p)]]
  rw [hVper] at he
  rw [←show (p-1).succ=p by omega,iterate_succ_apply']
  exact he

/-- The unique physical leaf attachment is genuinely fixed by the
actual pth iterate, because the hull is forward invariant and nearby
outside points stay outside the phase after one return. -/
theorem attachment_fixed (hp : 2≤p) {q : ℂ} (hq : q∈closure (T\D(1))∩D(1)) : F^[p] q=q := by
  have hqD := phaseIter hd hc M hq.2 p
  rw [Vmod hc (1+p),show (1+p)%p=1 by simp [Nat.add_mod,Nat.mod_eq_of_lt (by omega : 1<p)]] at hqD
  have hNear := attachment_near_return_avoid hd hc M hDisj hp hq.2
  have hqCl : F^[p] q∈closure (T\D(1)) := by
    apply mem_closure_iff_nhds.mpr
    intro O hO
    have hPre := (iterate_holo d c p).continuous.continuousAt.preimage_mem_nhds hO
    obtain ⟨w,hwN,hwS⟩ := mem_closure_iff_nhds.1 hq.1 _ (inter_mem hPre hNear)
    exact ⟨F^[p] w,hwN.1,⟨trIter hd hc M p hwS.1,hwN.2 hwS.2⟩⟩
  exact primitive_leaf_contact_unique hd hc M hDisj hp ⟨hqCl,hqD⟩ hq

/-- True primitive-center dividing root: a physical actual boundary
point of the critical-value phase, fixed and repelling for F^p, that
separates the critical point and critical value in the filled set. -/
theorem actual_primitive_dividing_root (hp : 2≤p) :
    ∃ q∈frontier (U d c 1),F^[p] q=q∧1<‖cycleMultiplier d c q p‖∧
      q∈⟦0,Z d c 1⟧∧Z d c 1∉connectedComponentIn (K\{q}) 0 := by
  obtain ⟨q,hqSeg,hqContact,hqJ,hq0,hq1⟩ := primitive_leaf_contact_exists hd hc M hDisj hp
  have hqF := attachment_fixed hd hc M hDisj hp hqContact
  have hPeriodic : PeriodicPointOfPeriod d c q p := ⟨hc.periodic.1,hqF⟩
  have hExact := periodicPoint_minimalPeriod hPeriodic
  have hRep := center_periodic_julia_repelling hd hc hqJ hExact
  obtain ⟨k,hk⟩ := (show IsPeriodicPt F p q from hqF).minimalPeriod_dvd
  have hk0 : k≠0 := fun h=>by rw [h,mul_zero] at hk;omega
  have hEq : cycleMultiplier d c q p=cycleMultiplier d c q (minimalPeriod F q)^k := by
    rw [hk,cycleMultiplier_multiple hExact.periodic]
  have hRep' : 1<‖cycleMultiplier d c q p‖ := by
    rw [hEq,norm_pow]
    exact one_lt_pow₀ hRep hk0
  have hqV : q∈frontier (U d c 1) := ⟨hqContact.2,fun h=>hqJ.2 ((compU hd hc 1).sub_int (interior_subset h))⟩
  exact ⟨q,hqV,hqF,hRep',hqSeg,M.cont.lemma_A_2a' jordanFact arcFact (zeroFill hd hc) (zFill hd hc 1) hqSeg hqJ hq0 hq1⟩

/-- The divider has exactly the full center period and cannot be a
contact shared between two closed phases. -/
theorem actual_primitive_dividing_exact (hp : 2≤p) :
    ∃ q∈frontier (U d c 1),ExactPeriodicPoint d c q p∧1<‖cycleMultiplier d c q p‖∧
      q∈⟦0,Z d c 1⟧∧Z d c 1∉connectedComponentIn (K\{q}) 0 := by
  obtain ⟨q,hq,hqF,hqRep,hqS,hqSep⟩ := actual_primitive_dividing_root hd hc M hDisj hp
  have hqFixed : q∈phaseBoundaryFixed d p c 1 := ⟨hq,hqF⟩
  have hqNo : q∉phaseContacts d c p 1 := by
    rintro ⟨hqi,j,hj,hne,hqj⟩
    have hji : j≠1 := fun h=>hne (by rw [h])
    exact Set.disjoint_left.mp (hDisj 1 (by omega) j hj hji.symm) hqi hqj
  exact ⟨q,hq,actual_unshared_mark_exact_period hd hc 1 (by omega) hqFixed hqNo,hqRep,hqS,hqSep⟩

end
end GeneralMultibrot.CenterPrimitiveAttachment

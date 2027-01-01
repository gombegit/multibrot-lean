/-
SPDX-License-Identifier: Apache-2.0
Physical polynomial inverse component tower: actual noncritical fiber
cardinality equals the recursively counted degree, including every
inverse component. At horizon τ p the actual degree is ≤d^τ; no
abstract scalar degree hypothesis is needed when the genuine local
one-step sheet data are supplied. Actual center instantiation follows.
-/
module
public import GeneralMultibrot.PrimitiveQuantitative
public import GeneralMultibrot.CenterPrimitiveEdgeDynamics
public import GeneralMultibrot.CriticalFatouSheet

@[expose] public section
open Set Topology Metric Filter Function
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveMarkedContacts
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveEdgeDynamics GeneralMultibrot.CenterPrimitivePreimageContacts
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.CriticalFatouSheet
open GeneralMultibrot.PrimitiveRegulatedCore
open scoped Classical BigOperators
namespace GeneralMultibrot.PrimitivePhysicalTowerDegree
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

/-- One-step physical sheet data for the actual polynomial. The local
sheet count can be supplied by actual proper unicritical component
maps. No bound on the full iterate degree is in this record. -/
structure PhysicalTower (d p : ℕ) (c : ℂ) where
  tower : Tower p
  cell : ∀ n,tower.C n→ Set ℂ
  f_maps : ∀ n Y,MapsTo (criticalIter d c) (cell (n+1) Y) (cell n (tower.f n Y))
  local_card : ∀ n Y z,z∈cell n (tower.f n Y)→ z≠c→
    Nat.card {u:ℂ // u∈cell (n+1) Y∧criticalIter d c u=z} =
      if Y=tower.prim (n+1) 0 then d else 1

namespace PhysicalTower
variable {d p : ℕ} [NeZero p] {c : ℂ} (T : PhysicalTower d p c)
local notation "F" => criticalIter d c
def bottom : ∀ n,T.tower.C n→ T.tower.C 0
  | 0,Y=>Y
  | n+1,Y=>bottom n (T.tower.f n Y)

abbrev fiber (n : ℕ) (Y : T.tower.C n) (y : ℂ) :=
  {z:ℂ // z∈T.cell n Y∧F^[n] z=y}

abbrev stepFiber (n : ℕ) (Y : T.tower.C (n+1)) (z : ℂ) :=
  {u:ℂ // u∈T.cell (n+1) Y∧F u=z}

def fiberSplit (n : ℕ) (Y : T.tower.C (n+1)) (y : ℂ) :
    T.fiber (n+1) Y y≃ Σ z : T.fiber n (T.tower.f n Y) y,T.stepFiber n Y z.val where
  toFun x := ⟨⟨F x.val,T.f_maps n Y x.property.1,by
    have h := x.property.2
    rwa [iterate_succ_apply] at h⟩,⟨x.val,x.property.1,rfl⟩⟩
  invFun z := ⟨z.2.val,z.2.property.1,by
    rw [iterate_succ_apply,z.2.property.2]
    exact z.1.property.2⟩
  left_inv x := Subtype.ext rfl
  right_inv z := by
    obtain ⟨z,u⟩ := z
    obtain ⟨z,hz,hz'⟩ := z
    obtain ⟨u,hu,hu'⟩ := u
    change F u=z at hu'
    subst z
    rfl

/-- Exact cardinality of a regular actual iterate fiber in every
component, by splitting into true one-step fibers. -/
theorem actual_fiber_count (hd : 2≤d) : ∀ (n : ℕ) (Y : T.tower.C n) (y : ℂ),
    y∈T.cell 0 (T.bottom n Y)→
    (∀ k : ℕ,0<k→ k≤n→ F^[k] 0≠y)→
    Nat.card (T.fiber n Y y)=T.tower.deg d n Y := by
  intro n
  induction n with
  | zero =>
    intro Y y hy _
    have he : T.fiber 0 Y y≃Unit := by
      refine ⟨fun _=>Unit.unit,fun _=>⟨y,hy,rfl⟩,fun z=>Subtype.ext ?_,fun z=>by cases z;rfl⟩
      exact z.property.2.symm
    exact (Nat.card_congr he).trans (by simp [Tower.deg])
  | succ n ih =>
    intro Y y hy hreg
    let V := T.tower.f n Y
    have hparent : Nat.card (T.fiber n V y)=T.tower.deg d n V :=
      ih V y hy (fun k hk hkn=>hreg k hk (by omega))
    have hFinite : {z:ℂ | z∈T.cell n V∧F^[n] z=y}.Finite :=
      (actual_iterate_finite_fiber hd c n y).subset fun _ hz=>hz.2
    letI : Finite (T.fiber n V y) := hFinite.to_subtype
    letI : Fintype (T.fiber n V y) := Fintype.ofFinite _
    have hStep (z : T.fiber n V y) : Nat.card (T.stepFiber n Y z.val)=
        (if Y=T.tower.prim (n+1) 0 then d else 1) := by
      have hne : z.val≠c := fun he=>by
        apply hreg (n+1) (by omega) le_rfl
        rw [iterate_succ_apply,show F 0=c by simp [criticalIter,zero_pow (by omega : d≠0)]]
        calc F^[n] c=F^[n] z.val := congrArg (fun x=>F^[n] x) he.symm
          _=y := z.property.2
      exact T.local_card n Y z.val z.property.1 hne
    letI (z : T.fiber n V y) : Finite (T.stepFiber n Y z.val) := by
      apply Nat.finite_of_card_ne_zero
      rw [hStep]
      split_ifs <;> omega
    calc Nat.card (T.fiber (n+1) Y y)=Nat.card (Σ z : T.fiber n V y,T.stepFiber n Y z.val) :=
          Nat.card_congr (T.fiberSplit n Y y)
      _=∑ z : T.fiber n V y,Nat.card (T.stepFiber n Y z.val) := Nat.card_sigma
      _=∑ _z : T.fiber n V y,(if Y=T.tower.prim (n+1) 0 then d else 1) := by simp only [hStep]
      _=(if Y=T.tower.prim (n+1) 0 then d else 1)*T.tower.deg d n V := by
        rw [Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,hparent,nsmul_eq_mul,mul_comm]
        rfl
      _=T.tower.deg d (n+1) Y := rfl

/-- Physical fiber-degree bound uniform in the period. -/
theorem actual_fiber_uniform (hd : 2≤d) (hp : 0<p) (τ : ℕ)
    {n : ℕ} (hn : n≤τ*p) (Y : T.tower.C n) (y : ℂ)
    (hy : y∈T.cell 0 (T.bottom n Y)) (hreg : ∀ k : ℕ,0<k→ k≤n→ F^[k] 0≠y) :
    Nat.card (T.fiber n Y y)≤d^τ :=
  (T.actual_fiber_count hd n Y y hy hreg).trans_le (T.tower.deg_le (by omega) hp hn Y)

end PhysicalTower

section CenterModel
variable {d p : ℕ} [NeZero p] {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
variable (hDisj : ∀ i : ℕ,i<p→ ∀ j : ℕ,j<p→ i≠j→ Disjoint (closure (U d c i)) (closure (U d c j)))
variable (hp : 2≤p)
local notation "F" => criticalIter d c
local notation "K" => filledJuliaSet d c
local notation "P(" m ")" => prePhases d p c m

include hd hc M in
theorem primary_prephase (m : ℕ) (j : ZMod p) : U d c j.val∈P(m) := by
  refine ⟨compU hd hc _,⟨(j.val+m)%p,Nat.mod_lt _ hc.periodic.1⟩,?_⟩
  rw [phase_image_iterate hd hc M,Vmod hc]

include hd in
theorem actual_phase_image_mem (m : ℕ) (Y : P(m+1)) : F '' Y.val∈P(m) := by
  obtain ⟨⟨z,hz,hY⟩,i,hi⟩ := Y.property
  have hI : F '' Y.val=fatouComponent d c (F z) := by rw [hY];exact image_fatouComponent hd hz
  have hFz : F z∈interior K := by
    change z∈F ⁻¹' interior K
    rwa [preimage_interior_filled hd c]
  refine ⟨⟨F z,hFz,hI⟩,i,?_⟩
  rw [←image_comp,←iterate_succ]
  exact hi

/-- The component labels are the actual open pre-Fatou components of
the center polynomial. All primary markings are the real phases. -/
abbrev actual_center_tower : Tower p where
  C n := P(n)
  f n Y := ⟨F '' Y.val,actual_phase_image_mem hd n Y⟩
  prim n j := ⟨U d c j.val,primary_prephase hd hc M n j⟩
  prim_inj n := by
    intro i j h
    by_contra hne
    have he : U d c i.val=U d c j.val := congrArg Subtype.val h
    have h0 := zV hd hc i.val
    exact Set.disjoint_left.1 (hDisj i.val (ZMod.val_lt i) j.val (ZMod.val_lt j)
      (fun h=>hne (ZMod.val_injective p h))) h0 (he ▸ h0)
  f_prim n j := by
    apply Subtype.ext
    change F '' U d c j.val=U d c (j+1).val
    haveI : Fact (1<p) := ⟨by omega⟩
    rw [Vimage hd hc,ZMod.val_add,ZMod.val_one,Vmod hc]

local notation "T₀" => actual_center_tower hd hc M hDisj hp

/-- Actual center one-step local fiber counts. A noncritical component
is bijective onto its true image, while the critical component has d
fiber points above every regular value of its true next phase. -/
theorem actual_center_local_card (n : ℕ) (Y : (T₀).C (n+1)) (z : ℂ)
    (hz : z∈((T₀).f n Y).val) (hne : z≠c) :
    Nat.card {u:ℂ // u∈Y.val∧F u=z}=(if Y=(T₀).prim (n+1) 0 then d else 1) := by
  change z∈F '' Y.val at hz
  by_cases he : Y=(T₀).prim (n+1) 0
  · rw [if_pos he]
    have hY : Y.val=U d c 0 := by simpa [actual_center_tower] using congrArg Subtype.val he
    have hz' : z∈fatouComponent d c c := by
      rw [hY] at hz
      have he' := image_fatouComponent hd (zInt hd hc 0)
      change F '' (fatouComponent d c 0)=fatouComponent d c (F 0) at he'
      have hF0 : F 0=c := by simp [criticalIter,zero_pow (by omega : d≠0)]
      rw [hF0] at he'
      exact he' ▸ hz
    rw [hY]
    exact critical_component_fiber_card hd (zInt hd hc 0) hz' hne
  · rw [if_neg he]
    obtain ⟨x,hx,hY⟩ := Y.property.1
    have h0 : (0:ℂ)∉fatouComponent d c x := by
      intro h
      have hE := connectedComponentIn_eq h
      apply he
      apply Subtype.ext
      have hprim : ((T₀).prim (n+1) 0).val=U d c 0 := by
        simp [actual_center_tower]
      rw [hprim]
      exact hY.trans hE
    have hB := noncritical_fatouComponent_bijOn hd hx h0
    obtain ⟨u,hu,hu'⟩ := hz
    have huC : u∈fatouComponent d c x := by rw [hY] at hu; exact hu
    let φ : {v:ℂ // v∈Y.val∧F v=z}≃Unit :=
      ⟨fun _=>Unit.unit,fun _=>⟨u,hu,hu'⟩,
        fun v=>Subtype.ext (hB.2.1 huC ((congrArg (fun S : Set ℂ=>v.val∈S) hY).mp v.property.1) (hu'.trans v.property.2.symm)),
        fun v=>by cases v;rfl⟩
    exact (Nat.card_congr φ).trans (by simp)

/-- True component tower has actual polynomial branch/cardinality data. -/
def actual_center_physical_tower : PhysicalTower d p c where
  tower := T₀
  cell _ Y := Y.val
  f_maps n Y := fun x hx=>mem_image_of_mem F hx
  local_card n Y z hz hne := by
    have hh := actual_center_local_card hd hc M hDisj hp n Y z hz hne
    by_cases he : Y=(T₀).prim (n+1) 0 <;> simpa [he] using hh

end CenterModel

end
end GeneralMultibrot.PrimitivePhysicalTowerDegree

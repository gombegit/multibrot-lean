/-
SPDX-License-Identifier: Apache-2.0
Actual phase hull in the arbitrary-degree center plane. Adapted from
Kaarel Kurik's Apache-2.0 pinned MLC/KahnTreeB.lean §1 (commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296). The true all-degree marked
coordinates, regulated segments and root-rotation collision proof
replace source quadratic dynamics assumptions.
-/
module
public import GeneralMultibrot.CenterRegulatedCollision

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterMarkedCoordinates GeneralMultibrot.CenterRegulatedMaps
open GeneralMultibrot.CenterRegulatedCollision GeneralMultibrot.CenterBasinChart
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.PrimitiveRegulatedCore
open GeneralMultibrot.PrimitiveRegulatedTopology GeneralMultibrot.PrimitivePathArcs

namespace GeneralMultibrot.CenterPrimitiveHull
noncomputable section
set_option maxHeartbeats 5000000

/-- Actual orbit and closed phase component. -/
def Z (d : ℕ) (c : ℂ) (i : ℕ) := (criticalIter d c)^[i] 0

def U (d : ℕ) (c : ℂ) (i : ℕ) := fatouComponent d c (Z d c i)

def Tr (d : ℕ) (c : ℂ) (φ : Set ℂ→ℂ→ℂ) : Set ℂ :=
  {w | (∃ i, w∈closure (U d c i)) ∨ ∃ i,w∈seg (filledJuliaSet d c) φ 0 (Z d c i)}

variable {d p : ℕ} {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
local notation "K" => filledJuliaSet d c
local notation "⟦" x ", " y "⟧" => seg K M.φ x y
local notation "F" => criticalIter d c
local notation "T" => Tr d c M.φ

include hd hc

lemma zInt (i : ℕ) : Z d c i∈interior K := center_orbit_interior hd hc.periodic.1 hc.periodic.2 i
lemma zFill (i : ℕ) : Z d c i∈K := interior_subset (zInt hd hc i)
lemma zeroFill : (0:ℂ)∈K := zFill hd hc 0
lemma compU (i : ℕ) : Comp K (U d c i) := ⟨Z d c i,zInt hd hc i,rfl⟩
lemma zV (i : ℕ) : Z d c i∈closure (U d c i) := subset_closure (mem_connectedComponentIn (zInt hd hc i))
include M

lemma Vfill {i : ℕ} {w : ℂ} (hw : w∈closure (U d c i)) : w∈K := M.cont.cl_sub (compU hd hc i) hw
lemma Vcompact (i : ℕ) : IsCompact (closure (U d c i)) := (isCompact_filledJuliaSet hd c).of_isClosed_subset isClosed_closure (M.cont.cl_sub (compU hd hc i))
omit hd hc M

lemma zStep (i : ℕ) : F (Z d c i)=Z d c (i+1) := (iterate_succ_apply' F i 0).symm
include hc

lemma zMod (i : ℕ) : Z d c i=Z d c (i%p) := by
  have hPer : F^[p] 0=0 := hc.periodic.2
  have hfix : ∀ k : ℕ,orbitPoint d c 0 (p*k)=0 := by
    intro k;unfold orbitPoint;rw [iterate_mul];exact Function.iterate_fixed hPer k
  change orbitPoint d c 0 i=orbitPoint d c 0 (i%p)
  nth_rw 1 [←Nat.mod_add_div i p]
  rw [orbitPoint_add,hfix]
lemma Vmod (i : ℕ) : U d c i=U d c (i%p) := by unfold U;rw [zMod hc i]

include hd

lemma Vimage (i : ℕ) : F '' U d c i=U d c (i+1) := by
  unfold U
  rw [image_fatouComponent hd (zInt hd hc i),zStep]
include M

lemma VclImage (i : ℕ) : F '' closure (U d c i)=closure (U d c (i+1)) := by
  have hF : Continuous F := by unfold criticalIter;fun_prop
  rw [←Vimage hd hc i]
  exact (image_closure_subset_closure_image hF).antisymm
    (closure_minimal (image_mono subset_closure) ((Vcompact hd hc M i).image hF).isClosed)
lemma Vstep {i : ℕ} {w : ℂ} (hw : w∈closure (U d c i)) : F w∈closure (U d c (i+1)) :=
  VclImage hd hc M i ▸ mem_image_of_mem F hw
lemma Vpre {i : ℕ} {w : ℂ} (hw : F w∈closure (U d c (i+1))) :
    ∃ ζ : ℂ,ζ^d=1∧w∈(fun z : ℂ=>ζ*z) '' closure (U d c i) := by
  obtain ⟨v,hv,he⟩ : F w∈F '' closure (U d c i) := (VclImage hd hc M i).symm ▸ hw
  obtain ⟨ζ,hζ,hwe⟩ := actual_fiber_rotation hd he
  exact ⟨ζ,hζ,v,hv,hwe.symm⟩

omit hd hc

lemma left {x y : ℂ} (hx : x∈K) (hy : y∈K) : x∈⟦x,y⟧ := (M.cont.seg_spec arcFact hx hy).1.left_mem
lemma right {x y : ℂ} (hx : x∈K) (hy : y∈K) : y∈⟦x,y⟧ := (M.cont.seg_spec arcFact hx hy).1.right_mem
lemma segK {x y w : ℂ} (hx : x∈K) (hy : y∈K) (hw : w∈⟦x,y⟧) : w∈K := (M.cont.seg_spec arcFact hx hy).2.1 hw
lemma segV {W : Set ℂ} (hW : Comp K W) {x y w : ℂ} (hx : x∈closure W) (hy : y∈closure W) (h : w∈⟦x,y⟧) : w∈closure W := by
  have hK := M.cont.cl_sub hW
  obtain ⟨⟨γ,s,t,hst,hC,hi,rfl,rfl,e⟩,h2⟩ := M.cont.seg_spec arcFact (hK hx) (hK hy)
  rw [←e] at h h2
  obtain ⟨r,hr,rfl⟩ := h
  exact M.cont.ordConn hW hC hi (fun r hr=>h2.1 ⟨r,hr,rfl⟩) (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hx hy hr.1 hr.2
lemma sym {x y : ℂ} (hx : x∈K) (hy : y∈K) : ⟦x,y⟧=⟦y,x⟧ := (M.cont.seg_symm jordanFact arcFact hx hy).symm
lemma tri {x y w u : ℂ} (hx : x∈K) (hy : y∈K) (hw : w∈K) (h : u∈⟦x,y⟧) : u∈⟦x,w⟧∨u∈⟦w,y⟧ := M.cont.seg_triangle jordanFact arcFact hx hw hy h
lemma sub1 {x y w : ℂ} (hx : x∈K) (hy : y∈K) (h : w∈⟦x,y⟧) : ⟦x,w⟧⊆⟦x,y⟧ := M.cont.seg_sub jordanFact arcFact hx hy (left M hx hy) h
lemma sub2 {x y w : ℂ} (hx : x∈K) (hy : y∈K) (h : w∈⟦x,y⟧) : ⟦w,y⟧⊆⟦x,y⟧ := M.cont.seg_sub jordanFact arcFact hx hy h (right M hx hy)

include hd hc

lemma tr0 {w : ℂ} (h : w∈T) : ⟦0,w⟧⊆T := by
  intro u hu
  rcases h with ⟨i,h⟩|⟨i,h⟩
  · rcases tri M (zeroFill hd hc) (Vfill hd hc M h) (zFill hd hc i) hu with h1|h1
    · exact Or.inr ⟨i,h1⟩
    · exact Or.inl ⟨i,segV M (compU hd hc i) (zV hd hc i) h h1⟩
  · exact Or.inr ⟨i,sub1 M (zeroFill hd hc) (zFill hd hc i) h hu⟩
lemma trFill {w : ℂ} (h : w∈T) : w∈K := by
  rcases h with ⟨i,h⟩|⟨i,h⟩
  · exact Vfill hd hc M h
  · exact segK M (zeroFill hd hc) (zFill hd hc i) h
lemma trSeg {w w' : ℂ} (h : w∈T) (h' : w'∈T) : ⟦w,w'⟧⊆T := by
  intro u hu
  have k := trFill hd hc M h
  have k' := trFill hd hc M h'
  rcases tri M k k' (zeroFill hd hc) hu with h1|h1
  · rw [sym M k (zeroFill hd hc)] at h1;exact tr0 hd hc M h h1
  · exact tr0 hd hc M h' h1

/-- True actual phase hull is forward invariant, all arbitrary d. -/
theorem trImage {w : ℂ} (h : w∈T) : F w∈T := by
  rcases h with ⟨i,h⟩|⟨i,h⟩
  · exact Or.inl ⟨i+1,Vstep hd hc M h⟩
  · have h1 := marked_seg_forward_from_zero hd M (zeroFill hd hc) (zFill hd hc i)
    have hw : F w∈⟦c,F (Z d c i)⟧ := h1 ▸ mem_image_of_mem F h
    have h1p : c=Z d c 1 := by unfold Z;simp [criticalIter,zero_pow (by omega : d≠0)]
    have h2 : c∈T := Or.inl ⟨1,(congrArg (fun w=>w∈closure (U d c 1)) h1p).mpr (zV hd hc 1)⟩
    have h3 : F (Z d c i)∈T := Or.inl ⟨i+1,Vstep hd hc M (zV hd hc i)⟩
    exact trSeg hd hc M h2 h3 hw

/-- Leaf: every regulated segment between two other physical points of
the actual hull avoids the specified closed orbit phase. -/
def Leaf (d : ℕ) (c : ℂ) (φ : Set ℂ→ℂ→ℂ) (e : ℕ) : Prop :=
  ∀ x∈Tr d c φ,∀ y∈Tr d c φ,x∉closure (U d c e)→y∉closure (U d c e)→
    ∀ q∈seg (filledJuliaSet d c) φ x y,q∉closure (U d c e)

omit hd

/-- The true orbit hull is a union of exactly the finitely indexed
actual closed phase disks and rooted regulated arcs. -/

theorem trFinite : T=(⋃ i∈Finset.range p,closure (U d c i))∪⋃ i∈Finset.range p,⟦0,Z d c i⟧ := by
  ext w
  constructor
  · rintro (⟨i,hi⟩|⟨i,hi⟩)
    · rw [Vmod hc] at hi
      exact Or.inl (mem_iUnion₂.2 ⟨i%p,Finset.mem_range.2 (Nat.mod_lt _ hc.periodic.1),hi⟩)
    · rw [zMod hc i] at hi
      exact Or.inr (mem_iUnion₂.2 ⟨i%p,Finset.mem_range.2 (Nat.mod_lt _ hc.periodic.1),hi⟩)
  · rintro (h|h)
    · obtain ⟨i,hi,hw⟩ := mem_iUnion₂.1 h
      exact Or.inl ⟨i,hw⟩
    · obtain ⟨i,hi,hw⟩ := mem_iUnion₂.1 h
      exact Or.inr ⟨i,hw⟩

include hd

theorem trCompact : IsCompact T := by
  rw [trFinite hc M]
  exact ((Finset.range p).finite_toSet.isCompact_biUnion (fun i _=>Vcompact hd hc M i)).union
    ((Finset.range p).finite_toSet.isCompact_biUnion (fun i _=>(M.cont.seg_spec arcFact (zeroFill hd hc) (zFill hd hc i)).1.isCompact))

variable (hDisj : ∀ i<p,∀ j<p,i≠j→Disjoint (closure (U d c i)) (closure (U d c j)))
include hDisj

/-- Number of distinct phase disks encountered by a rooted segment
strictly increases when it passes through another phase. -/
lemma leafCount {k l : ℕ} (hk : k<p) (hl : l<p) (hkl : k≠l) {q : ℂ} (hq : q∈⟦0,Z d c l⟧) (hq' : q∈closure (U d c k)) :
    {i | i<p ∧ (⟦0,Z d c k⟧∩closure (U d c i)).Nonempty} ⊂ {i | i<p ∧ (⟦0,Z d c l⟧∩closure (U d c i)).Nonempty} := by
  have k0 := zeroFill hd hc;have kk := zFill hd hc k;have kl := zFill hd hc l;have kq := Vfill hd hc M hq'
  have key : ∀ r∈⟦0,Z d c k⟧,r∈⟦0,q⟧∨r∈closure (U d c k) := fun r hr=>
    (tri M k0 kk kq hr).imp_right fun h=>segV M (compU hd hc k) hq' (zV hd hc k) h
  refine (ssubset_iff_of_subset ?_).2 ⟨l,⟨hl,Z d c l,right M k0 kl,zV hd hc l⟩,?_⟩
  · rintro i ⟨hi,r,hr,hr'⟩
    refine ⟨hi,?_⟩
    rcases key r hr with h|h
    · exact ⟨r,sub1 M k0 kl hq h,hr'⟩
    · obtain rfl : i=k := by by_contra hne;exact Set.disjoint_left.1 (hDisj i hi k hk hne) hr' h
      exact ⟨q,hq,hq'⟩
  · rintro ⟨-,r,hr,hr'⟩
    have h1 := (key r hr).resolve_right fun h=>Set.disjoint_left.1 (hDisj k hk l hl hkl) h hr'
    have kr := Vfill hd hc M hr'
    have h2 : q∈⟦0,r⟧ := (tri M k0 kl kr hq).resolve_right fun h=>
      Set.disjoint_left.1 (hDisj k hk l hl hkl) hq' (segV M (compU hd hc l) hr' (zV hd hc l) h)
    rw [sym M k0 kq] at h1;rw [sym M k0 kr] at h2
    have he := M.cont.seg_antisymm jordanFact arcFact kq k0 h1 h2
    exact Set.disjoint_left.1 (hDisj k hk l hl hkl) hq' (he ▸ hr')

/-- Some noncritical actual phase disk is a leaf whenever the actual
phase closures are pairwise disjoint. No combinatorial tree is assumed. -/
theorem leafEx (hp : 2≤p) : ∃ e,0<e∧e<p∧Leaf d c M.φ e := by
  have fin : ∀ l,{i | i<p∧(⟦0,Z d c l⟧∩closure (U d c i)).Nonempty}.Finite := fun l=>(finite_Iio p).subset fun i hi=>hi.1
  obtain ⟨e,he,hmax⟩ := (Finset.range p).exists_max_image (fun l=>{i | i<p∧(⟦0,Z d c l⟧∩closure (U d c i)).Nonempty}.ncard) ⟨0,Finset.mem_range.2 hc.periodic.1⟩
  rw [Finset.mem_range] at he
  have k0 := zeroFill hd hc
  have far : ∀ l<p,l≠e→∀ q∈⟦0,Z d c l⟧,q∉closure (U d c e) := fun l hl hle q hq hq'=>by
    have h1 := ncard_lt_ncard (leafCount hd hc M hDisj he hl (Ne.symm hle) hq hq') (fin l)
    exact absurd (hmax l (Finset.mem_range.2 hl)) (not_le.2 h1)
  have e0 : e≠0 := fun h=>far 1 (by omega) (by omega) 0 (left M k0 (zFill hd hc 1)) (h ▸ zV hd hc 0)
  have far' : ∀ l,l%p≠e→∀ q∈⟦0,Z d c l⟧,q∉closure (U d c e) := fun l hle q hq=>by
    rw [zMod hc l] at hq;exact far _ (Nat.mod_lt _ hc.periodic.1) hle q hq
  refine ⟨e,Nat.pos_of_ne_zero e0,he,fun a ha b hb haE hbE q hq=>?_⟩
  have h0 : ∀ w∈T,w∉closure (U d c e)→∀ q∈⟦0,w⟧,q∉closure (U d c e) := fun w hw hwE q hq hq'=>by
    have kw := trFill hd hc M hw
    rcases hw with ⟨i,h⟩|⟨i,h⟩
    · have hie : i%p≠e := fun h'=>hwE (by rw [←h',←Vmod hc];exact h)
      rcases tri M k0 kw (zFill hd hc i) hq with h1|h1
      · exact far' i hie q h1 hq'
      · have h2 := segV M (compU hd hc i) (zV hd hc i) h h1
        rw [Vmod hc i] at h2
        exact Set.disjoint_left.1 (hDisj _ (Nat.mod_lt _ hc.periodic.1) e he hie) h2 hq'
    · by_cases hie : i%p=e
      · refine hwE (segV M (compU hd hc e) hq' (zV hd hc e) ?_)
        have hz : Z d c e=Z d c i := by rw [←hie,←zMod hc i]
        rw [hz]
        have ki := zFill hd hc i
        obtain ⟨h1,h2⟩ := M.cont.seg_split jordanFact arcFact k0 ki (sub1 M k0 ki h hq)
        rcases h1 ▸ h with h3|h3
        · have he : q=w := by
            rw [sym M k0 (Vfill hd hc M hq')] at h3;rw [sym M k0 kw] at hq
            exact (M.cont.seg_antisymm jordanFact arcFact (Vfill hd hc M hq') k0 h3 hq).symm
          rw [←he];exact left M (Vfill hd hc M hq') ki
        · exact h3
      · exact far' i hie q (sub1 M k0 (zFill hd hc i) h hq) hq'
  have ka := trFill hd hc M ha;have kb := trFill hd hc M hb
  rcases tri M ka kb k0 hq with h1|h1
  · rw [sym M ka k0] at h1;exact h0 a ha haE q h1
  · exact h0 b hb hbE q h1


omit hDisj in
/-- The true polynomial is injective on the closed physical phase
when the phase does not contain the critical point. This follows from
its coherent noncritical power-one coordinate on the entire closure. -/
theorem phaseClosedInj {e : ℕ} (h0 : (0:ℂ)∉closure (U d c e)) : InjOn F (closure (U d c e)) := by
  intro x hx y hy he
  have hn : (0:ℂ)∉U d c e := fun h=>h0 (subset_closure h)
  have h1 := M.forwardPow (U d c e) (compU hd hc e) x hx
  have h2 := M.forwardPow (U d c e) (compU hd hc e) y hy
  simp only [ite_eq_right hn,pow_one] at h1 h2
  apply M.cont.inj (U d c e) (compU hd hc e) hx hy
  rw [←h1,←h2,he]

/-- The finite union of all nonidentity root rotations of one closed
phase. All other roots, not just -1, are included. -/
def Bad (d : ℕ) (c : ℂ) (e : ℕ) : Set ℂ :=
  ⋃ ζ∈{ζ : ℂ | ζ^d=1∧ζ≠1},(fun z : ℂ=>ζ*z) '' closure (U d c e)

omit hDisj in
lemma badClosed (e : ℕ) : IsClosed (Bad d c e) := by
  have hFin : {ζ : ℂ | ζ^d=1∧ζ≠1}.Finite := (GeneralMultibrot.PowerCovering.powerFiber_finite d (by omega) 1 one_ne_zero).subset fun _ hz=>hz.1
  exact (hFin.isCompact_biUnion fun ζ _=>(Vcompact hd hc M e).image (continuous_const.mul continuous_id)).isClosed

omit hDisj in
lemma V_not_bad {e : ℕ} (h0 : (0:ℂ)∉closure (U d c e)) {w : ℂ} (hw : w∈closure (U d c e)) : w∉Bad d c e := by
  intro h
  obtain ⟨ζ,⟨hζ,hζ1⟩,v,hv,he⟩ := mem_iUnion₂.1 h
  have hF : F v=F w := by rw [←he];simp [criticalIter,mul_pow,hζ]
  have hEq := phaseClosedInj hd hc M h0 hv hw hF
  have hv0 : v≠0 := fun h=>h0 (h ▸ hv)
  have he' : ζ*v=v := he.trans hEq.symm
  exact hζ1 (mul_right_cancel₀ hv0 (he'.trans (one_mul v).symm))

omit hDisj in
lemma avoid_image {e : ℕ} {w : ℂ} (hV : w∉closure (U d c e)) (hB : w∉Bad d c e) : F w∉closure (U d c (e+1)) := by
  intro h
  obtain ⟨ζ,hζ,hw⟩ := Vpre hd hc M h
  by_cases h : ζ=1
  · exact hV (by simpa [h] using hw)
  · exact hB (mem_iUnion₂.2 ⟨ζ,⟨hζ,h⟩,hw⟩)

omit hDisj in
/-- Shorten a segment just beyond its last point in a noncritical
closed phase, avoiding all other dth-root rotated copies. -/
lemma short {e : ℕ} (h0 : (0:ℂ)∉closure (U d c e)) {a q : ℂ} (ha : a∈K) (haE : a∉closure (U d c e))
    (hq : q∈closure (U d c e)) : ∃ u∈⟦q,a⟧,u∉closure (U d c e)∧u∉Bad d c e∧(0:ℂ)∉⟦q,u⟧∧q∉⟦u,a⟧ := by
  have kq := Vfill hd hc M hq
  obtain ⟨y,hy,-,hy'⟩ := M.cont.seg_last jordanFact arcFact kq ha (C:=closure (U d c e)) (v:=q)
    (isClosed_closure.inter (M.cont.seg_spec arcFact kq ha).1.isCompact.isClosed) ⟨hq,left M kq ha⟩
  have ky := Vfill hd hc M hy.1
  have hya : y≠a := fun h=>haE (h ▸ hy.1)
  have hy0 : y≠0 := fun h=>h0 (h ▸ hy.1)
  obtain ⟨η,h1,h2⟩ := M.cont.seg_small jordanFact arcFact ky ha (left M ky ha) (norm_pos_iff.2 hy0)
  obtain ⟨ε,h3,h4⟩ := Metric.isOpen_iff.1 (badClosed hd hc M e).isOpen_compl y (V_not_bad hd hc M h0 hy.1)
  obtain ⟨u,hu,huy,hud⟩ := M.cont.seg_near arcFact ky ha hya (lt_min h1 h3)
  have hu' := sub2 M kq ha hy.2 hu
  have ku := segK M kq ha hu'
  have hue : u∉closure (U d c e) := fun h=>huy (hy' u ⟨h,hu'⟩ (by
    obtain ⟨g1,g2⟩ := M.cont.seg_split jordanFact arcFact kq ha hu'
    rcases g1 ▸ hy.2 with h|h
    · exact h
    · have he := M.cont.seg_antisymm jordanFact arcFact ky ha hu h
      rw [he];exact right M kq ky))
  refine ⟨u,hu',hue,h4 (mem_ball.2 (hud.trans_le (min_le_right _ _))),?_,fun h=>hue (M.cont.seg_antisymm jordanFact arcFact kq ha hu' h ▸ hq)⟩
  intro h
  rcases tri M kq ku ky h with h|h
  · exact h0 (segV M (compU hd hc e) hq hy.1 h)
  · rw [sym M ky ku] at h
    have hh := h2 u hu (hud.trans_le (min_le_left _ _)) h
    rw [mem_ball,dist_zero_left] at hh
    exact lt_irrefl _ hh

omit hDisj in
lemma leafStep {e : ℕ} (h0 : (0:ℂ)∉closure (U d c e)) (h : Leaf d c M.φ (e+1)) : Leaf d c M.φ e := by
  intro a ha b hb haE hbE q hq hqE
  have ka := trFill hd hc M ha;have kb := trFill hd hc M hb;have kq := Vfill hd hc M hqE
  have tq : q∈T := Or.inl ⟨e,hqE⟩
  obtain ⟨u,u1,u2,u3,u4,u5⟩ := short hd hc M h0 ka haE hqE
  obtain ⟨v,v1,v2,v3,v4,v5⟩ := short hd hc M h0 kb hbE hqE
  have ku := segK M kq ka u1;have kv := segK M kq kb v1
  have tu := trSeg hd hc M tq ha u1;have tv := trSeg hd hc M tq hb v1
  have h1 : q∈⟦u,v⟧ := by
    by_contra h2
    rcases tri M ka kb ku hq with h|h
    · rw [sym M ka ku] at h;exact u5 h
    · exact (tri M ku kb kv h).elim h2 v5
  have h2 : (0:ℂ)∉⟦u,v⟧ := fun h=>by
    rcases tri M ku kv kq h with h|h
    · rw [sym M ku kq] at h;exact u4 h
    · exact v4 h
  have h3 := marked_seg_forward_avoiding_zero hd M (zeroFill hd hc) ku kv h2
  exact h _ (trImage hd hc M tu) _ (trImage hd hc M tv) (avoid_image hd hc M u2 u3) (avoid_image hd hc M v2 v3)
    (F q) (h3 ▸ mem_image_of_mem F h1) (Vstep hd hc M hqE)

/-- The critical-value phase is an actual leaf of the physical orbit
hull in the closure-disjoint (primitive) regime, in every degree. -/
theorem leafOne (hp : 2≤p) : Leaf d c M.φ 1 := by
  obtain ⟨e,h1,h2,h3⟩ := leafEx hd hc M hDisj hp
  have h : ∀ k<e,Leaf d c M.φ (e-k) := fun k=>by
    induction k with
    | zero => exact fun _=>h3
    | succ k ih =>
      intro hk
      have h4 := ih (by omega)
      rw [show e-k=e-(k+1)+1 by omega] at h4
      have h5 : e-(k+1)<p := by omega
      have h6 : e-(k+1)≠0 := by omega
      exact leafStep hd hc M (fun h=>Set.disjoint_left.1 (hDisj _ h5 0 hc.periodic.1 h6) h (zV hd hc 0)) h4
  simpa [show e-(e-1)=1 by omega] using h (e-1) (by omega)


end
end GeneralMultibrot.CenterPrimitiveHull

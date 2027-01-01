/-
SPDX-License-Identifier: Apache-2.0
Actual forward polynomial and root-of-unity rotations preserve the
coherently marked regulated sets of every Multibrot center. Uses
physical all-component charts, not an abstract rotation assumption.
-/
module
public import GeneralMultibrot.CenterMarkedCoordinates

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterMarkedCoordinates GeneralMultibrot.CenterFatouNull
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.PrimitiveRegulatedCore
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.PowerCovering

namespace GeneralMultibrot.CenterRegulatedMaps
noncomputable section
set_option maxHeartbeats 5000000

/-- True root-of-unity invariance of actual filled Julia sets. -/
theorem actual_rotation_filled {d : ℕ} (hd : 2≤d) (c : ℂ) {ζ : ℂ} (hζ : ζ^d=1) :
    (fun w : ℂ=>ζ*w) '' filledJuliaSet d c=filledJuliaSet d c := by
  have hzne : ζ≠0 := by intro h;simp [h,zero_pow (by omega : d≠0)] at hζ
  have hF (w : ℂ) : criticalIter d c (ζ*w)=criticalIter d c w := by simp [criticalIter,mul_pow,hζ]
  have hIff (w : ℂ) : criticalIter d c w∈filledJuliaSet d c↔w∈filledJuliaSet d c := by
    change w∈criticalIter d c ⁻¹' filledJuliaSet d c↔_
    rw [preimage_filledJuliaSet hd c]
  have hRot (w : ℂ) : ζ*w∈filledJuliaSet d c↔w∈filledJuliaSet d c := by rw [←hIff (ζ*w),hF,hIff]
  refine Subset.antisymm (by rintro _ ⟨w,hw,rfl⟩;exact (hRot w).2 hw) ?_
  intro w hw
  refine ⟨ζ⁻¹*w,?_,?_⟩
  · apply (hRot _).1
    rwa [←mul_assoc,mul_inv_cancel₀ hzne,one_mul]
  · change ζ*(ζ⁻¹*w)=w
    rw [←mul_assoc,mul_inv_cancel₀ hzne,one_mul]

/-- Actual physical rotation transports actual Fatou components and
their closures. -/
theorem actual_rotation_component {d : ℕ} (hd : 2≤d) {c : ℂ} {ζ : ℂ} (hζ : ζ^d=1)
    {V : Set ℂ} (hV : Comp (filledJuliaSet d c) V) :
    Comp (filledJuliaSet d c) ((fun w : ℂ=>ζ*w) '' V) := by
  have hzne : ζ≠0 := by intro h;simp [h,zero_pow (by omega : d≠0)] at hζ
  let e := Homeomorph.mulLeft₀ ζ hzne
  obtain ⟨w,hw,rfl⟩ := hV
  have hEqK : e '' filledJuliaSet d c=filledJuliaSet d c := actual_rotation_filled hd c hζ
  have hEqI : e '' interior (filledJuliaSet d c)=interior (filledJuliaSet d c) := by rw [e.image_interior,hEqK]
  have hew : e w∈interior (filledJuliaSet d c) := hEqI ▸ mem_image_of_mem e hw
  have he := e.image_connectedComponentIn hw
  rw [hEqI] at he
  exact ⟨e w,hew,he⟩

/-- Rotate any actual closed Fatou component as the closure of its
actual rotated open component. -/
theorem actual_rotation_closure {d : ℕ} (hd : 2≤d) {ζ : ℂ} (hζ : ζ^d=1) (V : Set ℂ) :
    (fun w : ℂ=>ζ*w) '' closure V=closure ((fun w : ℂ=>ζ*w) '' V) := by
  have hzne : ζ≠0 := by intro h;simp [h,zero_pow (by omega : d≠0)] at hζ
  exact (Homeomorph.mulLeft₀ ζ hzne).image_closure V

/-- Any equal polynomial fiber either coincides at the critical point
or differs by an exact dth-root rotation. -/
theorem actual_fiber_rotation {d : ℕ} (hd : 2≤d) {c v w : ℂ}
    (h : criticalIter d c v=criticalIter d c w) : ∃ ζ : ℂ,ζ^d=1∧w=ζ*v := by
  have hp : w^d=v^d := add_right_cancel h.symm
  by_cases hv : v=0
  · have hw : w=0 := eq_zero_of_pow_eq_zero (by simpa [hv,zero_pow (by omega : d≠0)] using hp)
    exact ⟨1,one_pow _,by simp [hv,hw]⟩
  · exact ⟨w/v,by rw [div_pow,hp,div_self (pow_ne_zero _ hv)],by rw [div_mul_cancel₀ _ hv]⟩

/-- If Fw lies on an actual Fatou closure, then w belongs to the closure
of one true Fatou preimage component. This uses actual surjectivity,
compactness and root-of-unity rotation rather than a boundary extension
assumption for arbitrary preimages. -/
theorem fatou_preimage_closure {d : ℕ} (hd : 2≤d) {c w : ℂ} {W : Set ℂ}
    (hW : Comp (filledJuliaSet d c) W) (hw : criticalIter d c w∈closure W) :
    ∃ V,Comp (filledJuliaSet d c) V ∧ criticalIter d c '' V=W ∧ w∈closure V := by
  let F := criticalIter d c
  obtain ⟨y,hy⟩ := hW.nonempty
  obtain ⟨x,hx⟩ := criticalIter_surjective d (by omega) c y
  have hxI : x∈interior (filledJuliaSet d c) := by
    have h : F x∈interior (filledJuliaSet d c) := by rw [show F x=y from hx];exact hW.sub_int hy
    change x∈F ⁻¹' interior (filledJuliaSet d c) at h
    simpa only [F,preimage_interior_filled hd c] using h
  let V := fatouComponent d c x
  have hV : Comp (filledJuliaSet d c) V := ⟨x,hxI,rfl⟩
  have hVW : F '' V=W := by
    calc
      _=fatouComponent d c (F x) := image_fatouComponent hd hxI
      _=fatouComponent d c y := by rw [show F x=y from hx]
      _=W := (hW.eq_comp hy).symm
  have hF : Continuous F := by unfold F criticalIter;fun_prop
  have hC : IsCompact (closure V) := (isCompact_filledJuliaSet hd c).of_isClosed_subset isClosed_closure
    (closure_minimal hV.sub (isClosed_filledJuliaSet hd c))
  have hCl : F '' closure V=closure W := by
    refine Subset.antisymm ?_ ?_
    · rw [←hVW];exact image_closure_subset_closure_image hF
    · rw [←hVW];exact closure_minimal (image_mono subset_closure) (hC.image hF).isClosed
  obtain ⟨v,hv,he⟩ : F w∈F '' closure V := hCl.symm ▸ hw
  obtain ⟨ζ,hζ,hwe⟩ := actual_fiber_rotation hd he
  let V' := (fun u : ℂ=>ζ*u) '' V
  have hEq : F '' V'=F '' V := by
    rw [image_image]
    exact EqOn.image_eq (fun z hz=>by simp [F,criticalIter,mul_pow,hζ])
  refine ⟨V',actual_rotation_component hd hζ hV,hEq.trans hVW,?_⟩
  rw [←actual_rotation_closure hd hζ]
  exact ⟨v,hv,hwe.symm⟩

/-- Every radial power of a point on a normalized ray lies on the
corresponding power ray. -/
theorem ray_power {u a : ℂ} (h : u∈ray a) (n : ℕ) : u^n∈ray (a^n) := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨t^n,pow_nonneg ht _,by push_cast;rw [mul_pow]⟩

/-- Exact forward polynomial preserves regulated sets of the true
coherently charted center. Each target component has finitely many
actual preimage Fatou components, and each finite marked ray family
is mapped to its finite family of power rays. -/
theorem marked_reg_forward {d p : ℕ} (hd : 2≤d) {c : ℂ} (M : MarkedCoordinates d p c)
    {A : Set ℂ} (hA : Reg (filledJuliaSet d c) M.φ A) :
    Reg (filledJuliaSet d c) M.φ (criticalIter d c '' A) := by
  classical
  let F := criticalIter d c
  let K := filledJuliaSet d c
  refine ⟨?_,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    have h := hA.1 hw
    rw [←preimage_filledJuliaSet hd c] at h
    exact h
  · intro W hW
    let Vs := {V | Comp K V ∧ F '' V=W}
    have hVs : Vs.Finite := by simpa using finite_component_preimages hd c 1 hW.nonempty
    letI := hVs.fintype
    choose E hEF hER using fun V:Vs=>hA.2 V (V.property.1)
    let R := ⋃ V:Vs,(fun a : ℂ=>a^(if 0∈(V:Set ℂ) then d else 1)) '' E V
    have hR : R.Finite := Set.finite_iUnion (fun V=>(hEF V).image _)
    refine ⟨R,hR,?_⟩
    rintro _ ⟨⟨w,hw,rfl⟩,hcl⟩
    obtain ⟨V,hV,hVW,hwV⟩ := fatou_preimage_closure hd hW hcl
    let v : Vs := ⟨V,hV,hVW⟩
    obtain ⟨a,ha,har⟩ := mem_iUnion₂.1 (hER v w ⟨hw,hwV⟩)
    let e := if 0∈V then d else 1
    have hEq := M.forwardPow V hV w hwV
    change M.φ (F '' V) (F w)=(M.φ V w)^e at hEq
    rw [hVW] at hEq
    rw [hEq]
    exact mem_iUnion₂.2 ⟨a^e,mem_iUnion.2 ⟨v,mem_image_of_mem _ ha⟩,ray_power har e⟩

/-- Exact root-of-unity rotations also preserve regulated sets. The
normalized coordinates may rotate, but their dth powers agree because
their true polynomial images agree. Finite root rotations of each
finite ray family suffice for regulatedness. -/
theorem marked_reg_rotate {d p : ℕ} (hd : 2≤d) {c : ℂ} (M : MarkedCoordinates d p c)
    {ζ : ℂ} (hζ : ζ^d=1) {A : Set ℂ} (hA : Reg (filledJuliaSet d c) M.φ A) :
    Reg (filledJuliaSet d c) M.φ ((fun w : ℂ=>ζ*w) '' A) := by
  classical
  let F := criticalIter d c
  let K := filledJuliaSet d c
  have hzne : ζ≠0 := by intro h;simp [h,zero_pow (by omega : d≠0)] at hζ
  have hζ' : (ζ⁻¹)^d=1 := by rw [inv_pow,hζ,inv_one]
  have hF (w : ℂ) : F (ζ*w)=F w := by simp [F,criticalIter,mul_pow,hζ]
  refine ⟨(image_mono hA.1).trans (actual_rotation_filled hd c hζ).le,?_⟩
  intro W hW
  let V := (fun w : ℂ=>ζ⁻¹*w) '' W
  have hV : Comp K V := actual_rotation_component hd hζ' hW
  have hVW : (fun w : ℂ=>ζ*w) '' V=W := by
    simp only [V,image_image,←mul_assoc,mul_inv_cancel₀ hzne,one_mul]
    exact image_id' _
  have hCl : (fun w : ℂ=>ζ*w) '' closure V=closure W := by rw [actual_rotation_closure hd hζ,hVW]
  have hFW : F '' W=F '' V := by
    rw [←hVW,image_image]
    exact EqOn.image_eq (fun z _=>hF z)
  have hcrit : 0∈V↔0∈W := by
    constructor
    · intro h
      have he := hVW ▸ mem_image_of_mem (fun w : ℂ=>ζ*w) h
      simpa using he
    · intro h
      exact ⟨0,h,by simp⟩
  obtain ⟨E,hEF,hER⟩ := hA.2 V hV
  let R := (fun q : ℂ × ℂ=>q.1*q.2) '' ({a : ℂ | a^d=1}×ˢ E)
  have hR : R.Finite := ((powerFiber_finite d (by omega) 1 one_ne_zero).prod hEF).image _
  refine ⟨R,hR,?_⟩
  rintro _ ⟨⟨w,hw,rfl⟩,hwW⟩
  obtain ⟨w',hw',he⟩ : ζ*w∈(fun w : ℂ=>ζ*w) '' closure V := hCl.symm ▸ hwW
  have hwV : w∈closure V := mul_left_cancel₀ hzne he ▸ hw'
  have hPow := M.forwardPow V hV w hwV
  have hPow' := M.forwardPow W hW (ζ*w) hwW
  have hEqPow : (M.φ V w)^d=(M.φ W (ζ*w))^d := by
    change M.φ (F '' V) (F w)=(M.φ V w)^(if 0∈V then d else 1) at hPow
    change M.φ (F '' W) (F (ζ*w))=(M.φ W (ζ*w))^(if 0∈W then d else 1) at hPow'
    rw [hFW,hF] at hPow'
    by_cases h : 0∈V
    · have h' := hcrit.1 h
      rw [if_pos h] at hPow
      rw [if_pos h'] at hPow'
      exact hPow.symm.trans hPow'
    · have h' := fun hW=>h (hcrit.2 hW)
      rw [if_neg h,pow_one] at hPow
      rw [if_neg h',pow_one] at hPow'
      rw [hPow.symm.trans hPow']
  obtain ⟨η,hη,heq⟩ := actual_fiber_rotation (c:=(0:ℂ)) hd
    (show criticalIter d 0 (M.φ V w)=criticalIter d 0 (M.φ W (ζ*w)) from by simpa [criticalIter] using hEqPow)
  obtain ⟨a,ha,har⟩ := mem_iUnion₂.1 (hER w ⟨hw,hwV⟩)
  obtain ⟨t,ht,heq'⟩ := har
  have hEta : η*a∈R := ⟨(η,a),⟨hη,ha⟩,rfl⟩
  refine mem_iUnion₂.2 ⟨η*a,hEta,t,ht,?_⟩
  rw [heq,heq'];ring

/-- Rotation therefore carries the actual unique regulated segment to
the actual segment between its rotated endpoints. -/
theorem marked_seg_rotate {d p : ℕ} (hd : 2≤d) {c : ℂ} (M : MarkedCoordinates d p c)
    {ζ : ℂ} (hζ : ζ^d=1) {x y : ℂ} (hx : x∈filledJuliaSet d c) (hy : y∈filledJuliaSet d c) :
    (fun w : ℂ=>ζ*w) '' seg (filledJuliaSet d c) M.φ x y=
      seg (filledJuliaSet d c) M.φ (ζ*x) (ζ*y) := by
  have hzne : ζ≠0 := by intro h;simp [h,zero_pow (by omega : d≠0)] at hζ
  obtain ⟨hA,hR⟩ := M.cont.seg_spec GeneralMultibrot.PrimitivePathArcs.arcFact hx hy
  have hImage := hA.image (show ContinuousOn (fun w : ℂ=>ζ*w) _ from (by fun_prop : Continuous _).continuousOn)
    (fun a _ b _ he=>mul_left_cancel₀ hzne he)
  exact (M.cont.seg_eq GeneralMultibrot.PrimitiveRegulatedTopology.jordanFact GeneralMultibrot.PrimitivePathArcs.arcFact hImage
    (marked_reg_rotate hd M hζ hR)).symm


end
end GeneralMultibrot.CenterRegulatedMaps

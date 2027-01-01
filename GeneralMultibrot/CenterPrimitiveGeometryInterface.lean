/-
SPDX-License-Identifier: Apache-2.0
Single actual primitive-center vertical/horizontal generation
interface. Horizontal joint cut-avoidance is explicit (the remaining
simultaneous-position theorem), not a disguised conclusion. Once
jointly cut-avoiding, the actual proper path aligns to a true Ed
connector or becomes trivial through real fixed-endpoint homotopy.
-/
module
public import GeneralMultibrot.PrimitiveConnectorHomotopy

@[expose] public section
open Set Filter Topology Metric Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveConnector GeneralMultibrot.CenterPrimitiveFiniteCuts
open GeneralMultibrot.CenterPrimitiveVerticalRelation GeneralMultibrot.CenterPrimitiveHullExterior
open GeneralMultibrot.PrimitiveConnectorHomotopy GeneralMultibrot.PrimitiveFiniteRegulatedHull
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.PrimitiveHullExterior
open GeneralMultibrot.PrimitiveExteriorAccess GeneralMultibrot.PrimitiveHorizontalRetraction
open GeneralMultibrot.PrimitiveFiniteCutSystem GeneralMultibrot.PrimitiveAccessExhaustion

namespace GeneralMultibrot.CenterPrimitiveGeometryInterface
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

/-- Paste two actual horizontal homotopies with fixed endpoints,
when the first last slice is still proper. -/
theorem paste_horizontal_homotopies {D : Set ℂ}
    (H G : C(unitInterval×unitInterval,ℂ)) (hJoin : ∀ t,G (0,t)=H (1,t))
    (hHP : ∀ s : unitInterval,HorizontalProper D (fun t=>H (s,t)))
    (hGP : ∀ s : unitInterval,s≠1→HorizontalProper D (fun t=>G (s,t)))
    (hHends : ∀ s,H (s,0)=H (0,0) ∧ H (s,1)=H (0,1))
    (hGends : ∀ s,G (s,0)=G (0,0) ∧ G (s,1)=G (0,1)) :
    ∃ J : C(unitInterval×unitInterval,ℂ),
      (∀ t,J (0,t)=H (0,t)) ∧ (∀ t,J (1,t)=G (1,t)) ∧
      (∀ s,J (s,0)=H (0,0) ∧ J (s,1)=H (0,1)) ∧
      ∀ s,s≠1→HorizontalProper D (fun t=>J (s,t)) := by
  let f : unitInterval→unitInterval := fun s=>⟨min (2*(s:ℝ)) 1,
    ⟨le_min (mul_nonneg (by norm_num) s.property.1) zero_le_one,min_le_right _ _⟩⟩
  let g : unitInterval→unitInterval := fun s=>⟨max (2*(s:ℝ)-1) 0,
    ⟨le_max_right _ _,max_le (by linarith [s.property.2]) zero_le_one⟩⟩
  have hf : Continuous f := Continuous.subtype_mk (by fun_prop) _
  have hg : Continuous g := Continuous.subtype_mk (by fun_prop) _
  have hf0 : f 0=0 := by ext;norm_num [f]
  have hg1 : g 1=1 := by ext;norm_num [g]
  have hJoin' (u : unitInterval×unitInterval) (h : (u.1:ℝ)=1/2) :
      H (f u.1,u.2)=G (g u.1,u.2) := by
    have h1 : f u.1=1 := by ext;simp [f,h]
    have h0 : g u.1=0 := by ext;simp [g,h]
    rw [h1,h0]
    exact (hJoin _).symm
  let J : C(unitInterval×unitInterval,ℂ) :=
    ⟨fun u=>if (u.1:ℝ)≤1/2 then H (f u.1,u.2) else G (g u.1,u.2),
      Continuous.if_le (H.continuous.comp ((hf.comp continuous_fst).prodMk continuous_snd))
        (G.continuous.comp ((hg.comp continuous_fst).prodMk continuous_snd))
        (continuous_subtype_val.comp continuous_fst) continuous_const hJoin'⟩
  have hJ0 (t : unitInterval) : J (0,t)=H (0,t) := by
    change (if ((0:unitInterval):ℝ)≤1/2 then H (f 0,t) else G (g 0,t))=_
    rw [if_pos (by norm_num),hf0]
  have hJ1 (t : unitInterval) : J (1,t)=G (1,t) := by
    change (if ((1:unitInterval):ℝ)≤1/2 then H (f 1,t) else G (g 1,t))=_
    rw [if_neg (by norm_num),hg1]
  refine ⟨J,hJ0,hJ1,?_,?_⟩
  · intro s
    by_cases hs : (s:ℝ)≤1/2
    · change (if (s:ℝ)≤1/2 then H (f s,0) else G (g s,0))=H (0,0) ∧
        (if (s:ℝ)≤1/2 then H (f s,1) else G (g s,1))=H (0,1)
      rw [if_pos hs,if_pos hs]
      exact hHends (f s)
    · change (if (s:ℝ)≤1/2 then H (f s,0) else G (g s,0))=H (0,0) ∧
        (if (s:ℝ)≤1/2 then H (f s,1) else G (g s,1))=H (0,1)
      rw [if_neg hs,if_neg hs,(hGends (g s)).1,(hGends (g s)).2,hJoin,hJoin]
      exact hHends 1
  · intro s hs
    by_cases hs' : (s:ℝ)≤1/2
    · have hEq : (fun t : unitInterval=>J (s,t))=(fun t=>H (f s,t)) := by
        funext t
        change (if (s:ℝ)≤1/2 then H (f s,t) else G (g s,t))=_
        rw [if_pos hs']
      rw [hEq]
      exact hHP (f s)
    · have hgNe : g s≠1 := by
        intro he
        have hlt : (s:ℝ)<1 := lt_of_le_of_ne s.property.2 (fun h=>hs (Subtype.ext h))
        have hval : max (2*(s:ℝ)-1) 0=1 := congrArg Subtype.val he
        have hh : max (2*(s:ℝ)-1) 0<1 := max_lt (by linarith) zero_lt_one
        linarith
      have hEq : (fun t : unitInterval=>J (s,t))=(fun t=>G (g s,t)) := by
        funext t
        change (if (s:ℝ)≤1/2 then H (f s,t) else G (g s,t))=_
        rw [if_neg hs']
      rw [hEq]
      exact hGP (g s) hgNe

variable {d p : ℕ} {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
local notation "T" => Tr d c M.φ
local notation "D" => phaseDisks d p c
local notation "Q" => hull (filledJuliaSet d c) M.φ 0 (orbitVertices d p c)
local notation "F" => criticalIter d c
local notation "L" => closure (U d c 1)
variable (hDisj : ∀ i<p,∀ j<p,i≠j→Disjoint (closure (U d c i)) (closure (U d c j)))
include hd hc M hDisj

/-- Actual cut-avoiding horizontal arc reduces directly to its genuine
regulated connector or an actual trivial path, with endpoint-preserving
proper homotopy. No abstract contracted graph or connector existence
premise occurs. -/
theorem actual_primitive_horizontal_aligned (X : ActualHullExterior T)
    (b : C(unitInterval,ℂ)) (hb : HorizontalProper D b)
    (hCut : ∀ θ∈canonicalAngles X.Ψ D,∀ t : unitInterval,t≠0→t≠1→b t∉positiveRay X.Ψ θ) :
    ∃ H : C(unitInterval×unitInterval,ℂ),
      (∀ t,H (0,t)=b t) ∧
      (∀ s,H (s,0)=b 0 ∧ H (s,1)=b 1) ∧
      (∀ s,s≠1→HorizontalProper D (fun t=>H (s,t))) ∧
      ((∀ t,H (1,t)∈D)∨
        (Ed (filledJuliaSet d c) M.φ 0 (orbitVertices d p c) D (b 0) (b 1) ∧
          HorizontalProper D (fun t=>H (1,t)) ∧
          range (fun t : unitInterval=>H (1,t))=seg (filledJuliaSet d c) M.φ (b 0) (b 1))) := by
  obtain ⟨H,h0,hEnds,hProper,hHull,hFinal⟩ :=
    actual_primitive_horizontal_retraction hd hc M hDisj X b hb hCut
  rcases hFinal with hTriv|hP
  · exact ⟨H,h0,hEnds,hProper,Or.inl hTriv⟩
  · let b' : C(unitInterval,ℂ) :=
      ⟨fun t=>H (1,t),H.continuous.comp (continuous_const.prodMk continuous_id)⟩
    obtain ⟨G,hG0,hGEnds,hGProper,hGQ,hGFinal⟩ :=
      actual_center_horizontal_connector hd hc M hDisj b' hP hHull
    have hHP (s : unitInterval) : HorizontalProper D (fun t=>H (s,t)) := by
      by_cases hs : s=1
      · subst s;exact hP
      · exact hProper s hs
    have hHends' (s : unitInterval) : H (s,0)=H (0,0)∧H (s,1)=H (0,1) := by rw [h0,h0];exact hEnds s
    have hGends' (s : unitInterval) : G (s,0)=G (0,0)∧G (s,1)=G (0,1) := by rw [hG0,hG0];exact hGEnds s
    obtain ⟨J,hJ0,hJ1,hJends,hJProper⟩ := paste_horizontal_homotopies H G hG0 hHP hGProper hHends' hGends'
    refine ⟨J,fun t=>(hJ0 t).trans (h0 t),fun s=>⟨(hJends s).1.trans (h0 0),(hJends s).2.trans (h0 1)⟩,hJProper,?_⟩
    rcases hGFinal with ⟨he,hTriv⟩|⟨hEd,hGp,hRange⟩
    · exact Or.inl (fun t=>by rw [hJ1,hTriv];exact hP.1)
    · have hE0 : b' 0=b 0 := (hEnds 1).1
      have hE1 : b' 1=b 1 := (hEnds 1).2
      rw [hE0,hE1] at hEd hRange
      have he : (fun t : unitInterval=>J (1,t))=(fun t=>G (1,t)) := funext hJ1
      rw [he]
      exact Or.inr ⟨hEd,hGp,hRange⟩

/-- The genuine center admits simultaneously the actual finite
canonical cut system, the actual Kahn vertical relation, and the
exact physical horizontal alignment for jointly avoiding paths.
This is a single interface for the remaining simultaneous-position
and measured width argument. -/
theorem actual_primitive_geometry_interface (hp : 2≤p) :
    ∃ X : ActualHullExterior T,
      (canonicalAngles X.Ψ D).Finite ∧
      (∀ a∈canonicalAngles X.Ψ D,∀ b∈canonicalAngles X.Ψ D,a≠b→
        Disjoint (positiveRay X.Ψ a) (positiveRay X.Ψ b)) ∧
      (∀ a∈canonicalAngles X.Ψ D,VerticalArc D (radialAccess X.Ψ a) ∧
        (∀ t∈Ioo (0:ℝ) 1,radialAccess X.Ψ a t∉T)) ∧
      (∀ {γ₀ γ : ℝ→ℂ} (g₀ : VerticalArc D γ₀) (g : VerticalArc D γ),
        (∀ t∈Ioo (0:ℝ) 1,γ t∉T)→
        ∀ N : ℕ,∃ n≥N,∃ m<p,∃ a b a' : HalfRay D,
          (∀ t : Half,F^[n] (a.path t)=g₀.toHalf.path t) ∧ a.Homotopic b ∧
          b.path halfZero∈L ∧ (∀ t : Half,0<(t:ℝ)→b.path t∉T) ∧
          (∀ t : Half,F^[m] (a'.path t)=b.path t) ∧ a'.Homotopic g.toHalf) ∧
      (∀ (b : C(unitInterval,ℂ)),HorizontalProper D b→
        (∀ θ∈canonicalAngles X.Ψ D,∀ t : unitInterval,t≠0→t≠1→b t∉positiveRay X.Ψ θ)→
        ∃ H : C(unitInterval×unitInterval,ℂ),
          (∀ t,H (0,t)=b t) ∧
          (∀ s,H (s,0)=b 0 ∧ H (s,1)=b 1) ∧
          (∀ s,s≠1→HorizontalProper D (fun t=>H (s,t))) ∧
          ((∀ t,H (1,t)∈D)∨
            (Ed (filledJuliaSet d c) M.φ 0 (orbitVertices d p c) D (b 0) (b 1) ∧
             HorizontalProper D (fun t=>H (1,t)) ∧
             range (fun t : unitInterval=>H (1,t))=seg (filledJuliaSet d c) M.φ (b 0) (b 1)))) := by
  obtain ⟨X⟩ := actual_primitive_center_exterior hd hc M hDisj
  obtain ⟨hFin,hSep,hV⟩ := actual_primitive_canonical_cuts hd hc M hDisj X
  exact ⟨X,hFin,hSep,fun a ha=>⟨(hV a ha).1,(hV a ha).2.1⟩,
    fun g₀ g h=>actual_primitive_vertical_relation hd hc M hDisj hp g₀ g h,
    fun b hb h=>actual_primitive_horizontal_aligned hd hc M hDisj X b hb h⟩

end
end GeneralMultibrot.CenterPrimitiveGeometryInterface

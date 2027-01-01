/-
SPDX-License-Identifier: Apache-2.0
Actual radial contraction of the exterior of a physical primitive
hull. Degree-independent adaptation of KahnTreeB.lean comp_quot,
Un.push and Un.retract, pinned Apache-2.0 Kurik source.
The cut avoidance and resulting horizontal proper homotopy are real
planar paths; no abstract arc-system disjointness theorem is assumed.
-/
module
public import GeneralMultibrot.PrimitiveAngularBoundary

@[expose] public section

open Set Filter Topology Metric Function Complex
open GeneralMultibrot.PrimitiveExteriorAccess GeneralMultibrot.PrimitiveHullExterior

namespace GeneralMultibrot.PrimitiveHorizontalRetraction

noncomputable section

/-- Descending a continuous function from a compact presentation
onto its actual image. This is an exact topological quotient argument. -/
theorem continuousOn_compact_image {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [T2Space A] [T2Space B]
    {K : Set A} (hK : IsCompact K) {G : A→B} (hG : Continuous G) {R : B→C}
    (h : ContinuousOn (fun y=>R (G y)) K) : ContinuousOn R (G '' K) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨G '' (K∩(fun y=>R (G y))⁻¹'t),
    ((hK.of_isClosed_subset (h.preimage_isClosed_of_isClosed hK.isClosed ht) inter_subset_left).image hG).isClosed,?_⟩
  ext z;constructor
  · rintro ⟨hR,⟨y,hy,rfl⟩⟩
    exact ⟨⟨y,⟨hy,hR⟩,rfl⟩,y,hy,rfl⟩
  · rintro ⟨⟨y,⟨hy,hR⟩,rfl⟩,h2⟩
    exact ⟨hR,h2⟩

/-- Every bounded outside point has a true strip representative in
a single compact fundamental rectangle. -/
theorem bounded_exterior_box {T : Set ℂ} (X : ActualHullExterior T) (B : ℝ) :
    ∃ C : ℝ,∀ w∉T,‖w‖≤B→∃ x θ : ℝ,0<x∧x≤C∧θ∈Icc 0 1∧X.Ψ (x,θ)=w := by
  obtain ⟨C,hC⟩ := X.strip.top B
  refine ⟨max C 0,fun w hw hb=>?_⟩
  obtain ⟨q,hq,hqw⟩ := X.onto w hw
  obtain ⟨n,hn₁,hn₂⟩ := ExteriorStrip.shifted_fundamental 0 q.2
  refine ⟨q.1,q.2-(n:ℝ),hq,?_ ,⟨by linarith,by push_cast at hn₂;linarith⟩,?_⟩
  · by_contra! ht
    exact (not_lt_of_ge hb) (hqw ▸ hC _ _ ((le_max_left _ _).trans_lt ht))
  · have h := X.strip.period q.1 (q.2-(n:ℝ)) n
    rw [sub_add_cancel,Prod.eta,hqw] at h
    exact h.symm

/-- The true radial push contracts each positive logarithmic height,
fixing the hull pointwise. Continuity at the entire hull, including
multiply accessible points, follows from a compact presentation and
closed-set gluing, not from a nonexistent continuous inverse landing
angle. -/
theorem exterior_radial_push {T : Set ℂ} (hT : IsCompact T) (X : ActualHullExterior T)
    (B : ℝ) :
    ∃ R : (ℝ × ℂ) → ℂ,ContinuousOn R (Icc 0 1×ˢ closedBall 0 B) ∧
      (∀ s w,w∈T→ R (s,w)=w) ∧
      ∀ s x θ : ℝ,0≤x→ R (s,X.Ψ (x,θ))=X.Ψ ((1-s)*x,θ) := by
  classical
  obtain ⟨C,hC⟩ := bounded_exterior_box X B
  let R := fun q : ℝ × ℂ=>if h : q.2∈T then q.2 else
    X.Ψ ((1-q.1)*(X.onto q.2 h).choose.1,(X.onto q.2 h).choose.2)
  have h1 (s : ℝ) (w : ℂ) (hw : w∈T) : R (s,w)=w := dite_eq_left hw
  have h2 (s x θ : ℝ) (hx : 0≤x) :
      R (s,X.Ψ (x,θ))=X.Ψ ((1-s)*x,θ) := by
    rcases hx.eq_or_lt with hz|hp
    · subst x;rw [h1 _ _ (X.strip.boundary θ),mul_zero]
    · have ho := X.strip.out x θ hp
      rw [show R (s,X.Ψ (x,θ))=
        X.Ψ ((1-s)*(X.onto _ ho).choose.1,(X.onto _ ho).choose.2) from dite_eq_right ho]
      obtain ⟨hpos,heq⟩ := (X.onto _ ho).choose_spec
      obtain ⟨hEq,n,hn⟩ := (X.fibers _ _ _ _ hpos hp).mp heq
      rw [hEq]
      calc
        X.Ψ ((1-s)*x,(X.onto _ ho).choose.2)=X.Ψ ((1-s)*x,(X.onto _ ho).choose.2+n) := (X.strip.period _ _ n).symm
        _=X.Ψ ((1-s)*x,θ) := congrArg (fun a : ℝ=>X.Ψ ((1-s)*x,a)) hn.symm
  refine ⟨R,?_ ,h1,h2⟩
  let K : Set (ℝ × ℝ × ℝ) := Icc 0 1×ˢ Icc 0 C×ˢ Icc 0 1
  let G := fun q : ℝ × ℝ × ℝ=>(q.1,X.Ψ (|q.2.1|,q.2.2))
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hG : Continuous G := continuous_fst.prodMk (X.strip.absolute_height_continuous.comp continuous_snd)
  have hRG : ContinuousOn R (G '' K) := by
    refine continuousOn_compact_image hK hG ?_
    have hc : Continuous (fun q : ℝ × ℝ × ℝ=>X.Ψ (|(1-q.1)*q.2.1|,q.2.2)) :=
      X.strip.absolute_height_continuous.comp (by fun_prop : Continuous
        (fun q : ℝ × ℝ × ℝ=>((1-q.1)*q.2.1,q.2.2)))
    refine hc.continuousOn.congr (fun q hq=>?_ )
    change R (q.1,X.Ψ (|q.2.1|,q.2.2))=X.Ψ (|(1-q.1)*q.2.1|,q.2.2)
    rw [h2 _ _ _ (abs_nonneg _),abs_of_nonneg hq.2.1.1,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hq.1.2) hq.2.1.1)]
  have hRt : ContinuousOn R (Icc 0 1×ˢ T) := continuousOn_snd.congr fun q hq=>h1 q.1 q.2 hq.2
  refine (hRt.union_of_isClosed hRG (isClosed_Icc.prod hT.isClosed) (hK.image hG).isClosed).mono ?_
  rintro ⟨s,w⟩ ⟨hs,hw⟩
  by_cases ht : w∈T
  · exact Or.inl ⟨hs,ht⟩
  · obtain ⟨x,θ,hx,hxc,hθ,he⟩ := hC w ht (mem_closedBall_zero_iff.mp hw)
    exact Or.inr ⟨(s,x,θ),⟨hs,⟨hx.le,hxc⟩,hθ⟩,by simp [G,abs_of_nonneg hx.le,he]⟩


/-- True proper horizontal arcs have two finite disk endpoints,
with entire interior outside the actual marked disks. -/
def HorizontalProper (D : Set ℂ) (b : unitInterval→ℂ) : Prop :=
  b 0∈D ∧ b 1∈D ∧ ∀ t,t≠0→t≠1→b t∉D

/-- Real exterior points with boundary angle in an open angular
subset form an actual open set in the plane, from the true covering
and openness of the physical hull complement. -/
theorem exterior_open_angular_image {T : Set ℂ} (hT : IsClosed T)
    (X : ActualHullExterior T) {A : Set ℝ} (hA : IsOpen A) :
    IsOpen {w : ℂ | ∃ x θ : ℝ,0<x∧θ∈A∧X.Ψ (x,θ)=w} := by
  let P := {q : ℝ × ℝ // 0<q.1}
  let S : Set P := (fun q : P=>q.val.2)⁻¹'A
  have hS : IsOpen S := hA.preimage (continuous_snd.comp continuous_subtype_val)
  let G : P→↥(Tᶜ) := fun q=>⟨X.Ψ q.val,X.strip.out _ _ q.property⟩
  have hO := hT.isOpen_compl.isOpenMap_subtype_val _ (X.cover.isOpenMap S hS)
  convert hO using 1
  ext w; constructor
  · rintro ⟨x,θ,hx,hθ,he⟩
    let q : P := ⟨(x,θ),hx⟩
    exact ⟨G q,⟨q,hθ,rfl⟩,he⟩
  · rintro ⟨u,⟨q,hq,rfl⟩,he⟩
    exact ⟨q.val.1,q.val.2,q.property,hq,he⟩

/-- Actual horizontal retraction away from the boundary-ray cuts.
Every continuous proper horizontal arc avoiding all positive rays
of the actual angular frontier pushes radially into the true hull;
all intermediate slices remain proper with fixed finite endpoints.
At the last slice either the entire path is in the disks (trivial),
or it remains proper and is an actual hull arc. -/
theorem retract_away_angular_boundary {T D : Set ℂ}
    (hT : IsCompact T) (X : ActualHullExterior T)
    (hD : IsClosed D) (hDT : D⊆T) (b : C(unitInterval,ℂ))
    (hb : HorizontalProper D b)
    (hCut : ∀ θ∈frontier (boundaryAngles X.Ψ D),∀ x : ℝ,0<x→
      ∀ t : unitInterval,t≠0→t≠1→b t≠X.Ψ (x,θ)) :
    ∃ K : C(unitInterval × unitInterval,ℂ),
      (∀ t,K (0,t)=b t) ∧
      (∀ s,K (s,0)=b 0 ∧ K (s,1)=b 1) ∧
      (∀ s,s≠1→HorizontalProper D (fun t=>K (s,t))) ∧
      (∀ t,K (1,t)∈T) ∧
      ((∀ t,K (1,t)∈D)∨HorizontalProper D (fun t=>K (1,t))) := by
  obtain ⟨B,hB⟩ := (isCompact_range b.continuous).isBounded.exists_norm_le
  have hbB : ∀ t,‖b t‖≤B := fun t=>hB _ ⟨t,rfl⟩
  obtain ⟨R,hR,hFix,hPush⟩ := exterior_radial_push hT X B
  let K : C(unitInterval × unitInterval,ℂ) :=
    ⟨fun q=>R (q.1,b q.2),hR.comp_continuous (by fun_prop) (fun q=>⟨q.1.property,
      mem_closedBall_zero_iff.mpr (hbB _)⟩)⟩
  have hK (s t : unitInterval) : K (s,t)=R (s,b t) := rfl
  have hK0 : ∀ t,K (0,t)=b t := by
    intro t
    rw [hK]
    by_cases ht : b t∈T
    · exact hFix _ _ ht
    · obtain ⟨q,hq,he⟩ := X.onto (b t) ht
      rw [←he,hPush _ _ _ hq.le]
      simp
  have hKD (s t : unitInterval) (ht : b t∈D) : K (s,t)=b t := hFix _ _ (hDT ht)
  have hEnds : ∀ s : unitInterval,K (s,0)=b 0 ∧ K (s,1)=b 1 :=
    fun s=>⟨hKD s 0 hb.1,hKD s 1 hb.2.1⟩
  have hProper (s : unitInterval) (hs : s≠1) : HorizontalProper D (fun t=>K (s,t)) := by
    refine ⟨?_,?_,?_⟩
    · change K (s,0)∈D; rw [(hEnds s).1]; exact hb.1
    · change K (s,1)∈D; rw [(hEnds s).2]; exact hb.2.1
    intro t ht0 ht1 htD
    change K (s,t)∈D at htD
    by_cases ht : b t∈T
    · exact hb.2.2 t ht0 ht1 (hFix _ _ ht ▸ htD)
    · obtain ⟨q,hq,he⟩ := X.onto (b t) ht
      have hs' : (s:ℝ)<1 := lt_of_le_of_ne (unitInterval.le_one s) (fun he=>hs (Subtype.ext he))
      rw [hK,←he,hPush _ _ _ hq.le] at htD
      exact X.strip.out _ _ (mul_pos (sub_pos.mpr hs') hq) (hDT htD)
  have hFinal (t : unitInterval) (x θ : ℝ) (hx : 0≤x) (he : X.Ψ (x,θ)=b t) :
      K (1,t)=X.Ψ (0,θ) := by
    rw [hK,←he,hPush _ _ _ hx]
    simp
  have hFinalT : ∀ t,K (1,t)∈T := by
    intro t
    by_cases ht : b t∈T
    · rw [hK,hFix _ _ ht];exact ht
    · obtain ⟨q,hq,he⟩ := X.onto (b t) ht
      rw [hFinal t q.1 q.2 hq.le he]
      exact X.strip.boundary q.2
  refine ⟨K,hK0,hEnds,hProper,hFinalT,?_⟩
  let A := boundaryAngles X.Ψ D
  have hAc : IsClosed A := X.strip.boundaryAngles_closed hD
  let W : Set ℂ := {w | ∃ x θ : ℝ,0<x∧θ∈interior A∧X.Ψ (x,θ)=w}
  have hW : IsOpen W := exterior_open_angular_image hT.isClosed X isOpen_interior
  let Good : Set unitInterval := {t | t≠0∧t≠1∧K (1,t)∈D}
  let Bad : Set unitInterval := {t | K (1,t)∉D}
  have hBad : IsOpen Bad := hD.isOpen_compl.preimage (K.continuous.comp (by fun_prop))
  have hGood : IsOpen Good := by
    have he : Good=({0}ᶜ∩{1}ᶜ)∩b⁻¹'W := by
      ext t;constructor
      · rintro ⟨ht0,ht1,htD⟩
        have ht : b t∉T := fun ht=>hb.2.2 t ht0 ht1 (hFix _ _ ht ▸ htD)
        obtain ⟨q,hq,he⟩ := X.onto (b t) ht
        have hθ : q.2∈A := by
          change X.Ψ (0,q.2)∈D
          rwa [←hFinal t q.1 q.2 hq.le he]
        have hθint : q.2∈interior A := by
          by_contra h
          have hF : q.2∈frontier A := ⟨subset_closure hθ,h⟩
          exact hCut q.2 hF q.1 hq t ht0 ht1 he.symm
        exact ⟨⟨ht0,ht1⟩,q.1,q.2,hq,hθint,he⟩
      · rintro ⟨⟨ht0,ht1⟩,x,θ,hx,hθ,he⟩
        exact ⟨ht0,ht1,(hFinal t x θ hx.le he).symm ▸ (show X.Ψ (0,θ)∈D from (interior_subset hθ : θ∈A))⟩
    rw [he]
    exact (isOpen_compl_singleton.inter isOpen_compl_singleton).inter (hW.preimage b.continuous)
  by_cases hNon : Good.Nonempty
  · left
    obtain ⟨t,ht0,ht1,htD⟩ := hNon
    have hInside : (Ioo (0:unitInterval) 1)⊆Good := by
      refine isPreconnected_Ioo.subset_right_of_subset_union hBad hGood
        (disjoint_left.mpr (fun t ht ht'=>ht ht'.2.2)) (fun t ht=>?_ ) ⟨t,?_ ,ht0,ht1,htD⟩
      · by_cases h : K (1,t)∈D
        · exact Or.inr ⟨ht.1.ne',ht.2.ne,h⟩
        · exact Or.inl h
      · exact ⟨lt_of_le_of_ne (by exact t.property.1) (Ne.symm ht0),
          lt_of_le_of_ne (by exact t.property.2) ht1⟩
    intro t
    by_cases ht0 : t=0
    · rw [ht0,(hEnds 1).1];exact hb.1
    by_cases ht1 : t=1
    · rw [ht1,(hEnds 1).2];exact hb.2.1
    exact (hInside ⟨lt_of_le_of_ne (by exact t.property.1) (Ne.symm ht0),
      lt_of_le_of_ne (by exact t.property.2) ht1⟩).2.2
  · right
    refine ⟨?_,?_,?_⟩
    · change K (1,0)∈D; rw [(hEnds 1).1]; exact hb.1
    · change K (1,1)∈D; rw [(hEnds 1).2]; exact hb.2.1
    intro t ht0 ht1 htD
    change K (1,t)∈D at htD
    exact hNon ⟨t,ht0,ht1,htD⟩

end
end GeneralMultibrot.PrimitiveHorizontalRetraction

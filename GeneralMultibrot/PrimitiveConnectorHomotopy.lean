/-
SPDX-License-Identifier: Apache-2.0
Actual proper horizontal connector homotopy in the finite regulated
hull. Continuous interpolation is along real regulated segments;
the one-contact and through-component properties keep every interior
point off the physical phase disks until a trivial last slice.
-/
module
public import GeneralMultibrot.PrimitiveRegulatedInterpolation
public import GeneralMultibrot.CenterPrimitiveFiniteCuts

@[expose] public section
open Set Filter Topology Metric Function
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.PrimitiveFiniteRegulatedHull
open GeneralMultibrot.PrimitiveRegulatedInterpolation GeneralMultibrot.PrimitiveHorizontalRetraction
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterPrimitiveConnector
open GeneralMultibrot.CenterPrimitiveBranch GeneralMultibrot.CenterMarkedCoordinates
open scoped Classical

namespace GeneralMultibrot.PrimitiveConnectorHomotopy
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

variable {K : Set ℂ} {φ : Set ℂ→ℂ→ℂ} {o : ℂ} {Y E : Set ℂ}
variable (B : Dk K φ o Y E)
local notation "Q" => hull K φ o Y
local notation "⟦" x ", " y "⟧" => seg K φ x y

include B

/-- Every point of the actual proper horizontal path through the
union of true phase disks and true finite rooted hull lies in the
closure of one off-phase component of the rooted hull. -/
theorem horizontal_single_component (b : C(unitInterval,ℂ)) (hb : HorizontalProper E b)
    (hullB : ∀ t,b t∈E∪Q) :
    ∃ X,IsX K φ o Y E X ∧ (∀ t∈Ioo (0:unitInterval) 1,b t∈X) ∧ ∀ t,b t∈closure X := by
  let I := Ioo (0:unitInterval) 1
  let R := b '' I
  have hR : IsPreconnected R := isPreconnected_Ioo.image _ b.continuous.continuousOn
  have hRQ : R⊆Q\E := by
    rintro _ ⟨t,ht,rfl⟩
    have htE := hb.2.2 t ht.1.ne' ht.2.ne
    exact ⟨(hullB t).resolve_left htE,htE⟩
  let s₀ : unitInterval := ⟨1/2,by norm_num⟩
  have hs₀ : s₀∈I := by
    change (0:ℝ)<1/2 ∧ (1/2:ℝ)<1
    norm_num
  have hsR : b s₀∈R := mem_image_of_mem b hs₀
  let X := connectedComponentIn (Q\E) (b s₀)
  have hX : IsX K φ o Y E X := ⟨b s₀,hRQ hsR,rfl⟩
  have hRX : R⊆X := hR.subset_connectedComponentIn hsR hRQ
  refine ⟨X,hX,fun t ht=>hRX (mem_image_of_mem b ht),?_⟩
  intro t
  have ht : t∈closure I := by
    dsimp [I]
    rw [closure_Ioo (by exact zero_ne_one)]
    exact ⟨t.property.1,t.property.2⟩
  exact closure_mono hRX (image_closure_subset_closure_image b.continuous (mem_image_of_mem b ht))

/-- An actual proper path in the rooted hull is properly homotopic
relative to both actual endpoints to the genuine regulated connector,
or to the constant degenerate connector when endpoints coincide.
No finite-edge order or arbitrary path contraction is assumed. -/
theorem actual_horizontal_connector (b : C(unitInterval,ℂ)) (hb : HorizontalProper E b)
    (hullB : ∀ t,b t∈E∪Q) :
    ∃ H : C(unitInterval×unitInterval,ℂ),
      (∀ t,H (0,t)=b t) ∧
      (∀ s,H (s,0)=b 0 ∧ H (s,1)=b 1) ∧
      (∀ s,s≠1→HorizontalProper E (fun t=>H (s,t))) ∧
      (∀ t,H (1,t)∈Q) ∧
      ((b 0=b 1∧∀ t,H (1,t)=b 0)∨
        (Ed K φ o Y E (b 0) (b 1) ∧ HorizontalProper E (fun t=>H (1,t)) ∧
          range (fun t : unitInterval=>H (1,t))=⟦b 0,b 1⟧)) := by
  obtain ⟨X,hX,hOff,hCl⟩ := horizontal_single_component B b hb hullB
  have hAllQ : ∀ t,b t∈Q := fun t=>B.cl_X hX (hCl t)
  let bQ : C(unitInterval,Q) := ⟨fun t=>⟨b t,hAllQ t⟩,b.continuous.subtype_mk _⟩
  let x := bQ 0
  let y := bQ 1
  obtain ⟨I,hSeg,h0,h1,hStrict⟩ := actual_segment_interpolation B.A
  have hSelf (s : unitInterval) (u : Q) : I (s,(u,u))=u := by
    have h := hSeg s u u
    rw [B.A.self (B.A.sub u.property)] at h
    exact Subtype.ext (mem_singleton_iff.1 h)
  let r : C(unitInterval,Q) := ⟨fun t=>I (t,(x,y)),I.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hr0 : r 0=x := h0 x y
  have hr1 : r 1=y := h1 x y
  let H : C(unitInterval×unitInterval,ℂ) :=
    ⟨fun u=>(I (u.1,(bQ u.2,r u.2)):ℂ),
      continuous_subtype_val.comp (I.continuous.comp
        (continuous_fst.prodMk ((bQ.continuous.comp continuous_snd).prodMk (r.continuous.comp continuous_snd))))⟩
  have hH0 (t : unitInterval) : H (0,t)=b t := congrArg Subtype.val (h0 (bQ t) (r t))
  have hH1 (t : unitInterval) : H (1,t)=(r t:ℂ) := congrArg Subtype.val (h1 (bQ t) (r t))
  have hEnds (s : unitInterval) : H (s,0)=b 0∧H (s,1)=b 1 := by
    constructor
    · change (I (s,(x,r 0)):ℂ)=b 0
      rw [hr0,hSelf]
      rfl
    · change (I (s,(y,r 1)):ℂ)=b 1
      rw [hr1,hSelf]
      rfl
  have hHQ (t : unitInterval) : H (1,t)∈Q := by rw [hH1];exact (r t).property
  have hOrd (t : unitInterval) (ht0 : t≠0) (ht1 : t≠1) : t∈Ioo (0:unitInterval) 1 :=
    ⟨lt_of_le_of_ne t.property.1 ht0.symm,lt_of_le_of_ne t.property.2 ht1⟩
  have hResult : (∀ s : unitInterval,s≠1→HorizontalProper E (fun t=>H (s,t))) ∧
      ((b 0=b 1∧∀ t,H (1,t)=b 0)∨
        (Ed K φ o Y E (b 0) (b 1) ∧ HorizontalProper E (fun t=>H (1,t)) ∧
          range (fun t : unitInterval=>H (1,t))=⟦b 0,b 1⟧)) := by
    by_cases hxy : x=y
    · have hrAll (t : unitInterval) : r t=x := by
        change I (t,(x,y))=x
        rw [←hxy,hSelf]
      refine ⟨?_,?_⟩
      · intro s hs
        refine ⟨?_,?_,?_⟩
        · change H (s,0)∈E;rw [(hEnds s).1];exact hb.1
        · change H (s,1)∈E;rw [(hEnds s).2];exact hb.2.1
        intro t ht0 ht1 hE
        have htX := hOff t (hOrd t ht0 ht1)
        have hbx : bQ t≠x := fun h=>hb.2.2 t ht0 ht1 (by
          have he := congrArg Subtype.val h
          change b t=b 0 at he
          rw [he];exact hb.1)
        have hMem : H (s,t)∈⟦b t,b 0⟧ := by
          change (I (s,(bQ t,r t)):ℂ)∈_
          rw [hrAll]
          exact hSeg s (bQ t) x
        have hNot : H (s,t)≠b 0 := by
          by_cases hsz : s=0
          · rw [hsz,hH0]
            exact fun h=>hbx (Subtype.ext h)
          · have hpos : 0<(s:ℝ) := lt_of_le_of_ne s.property.1 (fun h=>hsz (Subtype.ext h.symm))
            have hlt : (s:ℝ)<1 := lt_of_le_of_ne s.property.2 (fun h=>hs (Subtype.ext h))
            intro h
            apply (hStrict s (bQ t) x hpos hlt hbx).2
            apply Subtype.ext
            change (I (s,(bQ t,x)):ℂ)=b 0
            rwa [←hrAll t]
        exact (hX.sub (B.half hX htX (hCl 0) hMem hNot)).2 hE
      · exact Or.inl ⟨congrArg Subtype.val hxy,fun t=>by rw [hH1,hrAll];rfl⟩
    · have hxy' : b 0≠b 1 := fun h=>hxy (Subtype.ext h)
      have hrX (t : unitInterval) (ht0 : t≠0) (ht1 : t≠1) : (r t:ℂ)∈X := by
        have ht := hOrd t ht0 ht1
        have hNe := hStrict t x y ht.1 ht.2 hxy
        refine B.thru hX (hCl 0) (hCl 1) (hSeg t x y) ?_ ?_
        · exact fun h=>hNe.1 (Subtype.ext h)
        · exact fun h=>hNe.2 (Subtype.ext h)
      have hProper (s : unitInterval) : HorizontalProper E (fun t=>H (s,t)) := by
        refine ⟨?_,?_,?_⟩
        · change H (s,0)∈E;rw [(hEnds s).1];exact hb.1
        · change H (s,1)∈E;rw [(hEnds s).2];exact hb.2.1
        intro t ht0 ht1 hE
        have hSeg' := hSeg s (bQ t) (r t)
        exact (hX.sub (B.A.conv hX.pre (hX.sub.trans sdiff_subset)
          (hOff t (hOrd t ht0 ht1)) (hrX t ht0 ht1) hSeg')).2 hE
      refine ⟨?_,?_⟩
      · exact fun s _=>hProper s
      · have hEd := B.ed hX (hCl 0) (hCl 1) hb.1 hb.2.1 hxy'
        refine Or.inr ⟨hEd,hProper 1,?_⟩
        let R := range (fun t : unitInterval=>H (1,t))
        have hRc : IsPreconnected R := isPreconnected_range (H.continuous.comp (continuous_const.prodMk continuous_id))
        have hRQ : R⊆Q := by rintro _ ⟨t,rfl⟩;exact hHQ t
        apply Subset.antisymm
        · rintro _ ⟨t,rfl⟩
          change H (1,t)∈_
          rw [hH1]
          exact hSeg t x y
        · exact B.A.conv hRc hRQ ⟨0,(hEnds 1).1⟩ ⟨1,(hEnds 1).2⟩
  exact ⟨H,hH0,hEnds,hResult.1,hHQ,hResult.2⟩

omit B

/-- The actual primitive center final connector reduction, ready to
compose with the actual exterior finite-cut horizontal retraction. -/
theorem actual_center_horizontal_connector {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
    (hDisj : ∀ i<p,∀ j<p,i≠j→Disjoint (closure (U d c i)) (closure (U d c j)))
    (b : C(unitInterval,ℂ)) (hb : HorizontalProper (phaseDisks d p c) b)
    (hHull : ∀ t,b t∈Tr d c M.φ) :
    ∃ H : C(unitInterval×unitInterval,ℂ),
      (∀ t,H (0,t)=b t) ∧
      (∀ s,H (s,0)=b 0 ∧ H (s,1)=b 1) ∧
      (∀ s,s≠1→HorizontalProper (phaseDisks d p c) (fun t=>H (s,t))) ∧
      (∀ t,H (1,t)∈hull (filledJuliaSet d c) M.φ 0 (orbitVertices d p c)) ∧
      ((b 0=b 1∧∀ t,H (1,t)=b 0)∨
       (Ed (filledJuliaSet d c) M.φ 0 (orbitVertices d p c) (phaseDisks d p c) (b 0) (b 1) ∧
        HorizontalProper (phaseDisks d p c) (fun t=>H (1,t)) ∧
        range (fun t : unitInterval=>H (1,t))=seg (filledJuliaSet d c) M.φ (b 0) (b 1))) := by
  exact actual_horizontal_connector (actual_primitive_connector_data hd hc M hDisj) b hb
    (fun t=>tr_eq_disk_union_hull hd hc M ▸ hHull t)

end
end GeneralMultibrot.PrimitiveConnectorHomotopy

/-
Two genuine dynamical ray sectors, with no extra bounded complementary
component. The actual positive-height part of each sector is identified
by its exact angular interval. The compactness argument also works
after an additional equipotential cutoff.
-/
module
public import GeneralMultibrot.ActualDynamicalSectorSeparation
public import GeneralMultibrot.ActualTubeSheetSelection

@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.PrimitiveExteriorSeparation
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays
open GeneralMultibrot.LittleCycleFullness
open Classical
namespace GeneralMultibrot.ActualDynamicalRaySectors

set_option maxHeartbeats 1500000

theorem physicalStrip_as_ray {d : ℕ} (hd : 2≤d) (c : ℂ) (a t : ℝ) :
    physicalStrip hd c (t,a) =
      rayPt (fun p:ℂ × ℂ=>globalChi d hd p.1 p.2) c (stripExp (0,a)) t := by
  change globalChi d hd c (stripExp (t,a)) =
    globalChi d hd c ((Real.exp t:ℂ)*stripExp (0,a))
  congr 1
  rw [stripExp,stripExp,Complex.ofReal_exp,← exp_add]
  congr 1
  apply Complex.ext <;> simp [stripComplex]

theorem completed_closedRay_eq {d : ℕ} (hd : 2≤d) (c : ℂ) (a : ℝ) (q : ℂ) :
    actualClosedRay hd c a q =
      closedRay (fun p:ℂ × ℂ=>globalChi d hd p.1 p.2) c (stripExp (0,a)) q := by
  ext z; constructor
  · rintro ⟨t,ht,rfl⟩
    rcases ht.eq_or_lt with h|h
    · subst t; exact Or.inl (by simp [completedRay,extendLanding])
    · refine Or.inr ⟨t,h,?_⟩
      rw [completedRay,extendLanding,ite_eq_left h,physicalStrip_as_ray]
  · rintro (h|⟨t,ht,rfl⟩)
    · exact ⟨0,le_rfl,by simpa [completedRay,extendLanding] using h.symm⟩
    · exact ⟨t,ht.le,by rw [completedRay,extendLanding,ite_eq_left (show 0<t from ht),physicalStrip_as_ray]⟩

theorem actual_closed_pair_line {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {A B : ℝ} {q : ℂ}
    (hlandA : Tendsto (fun u => physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u => physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q)) :
    CutTopology.Line (filledJuliaSet d c)
      (actualClosedRay hd c A q ∪ actualClosedRay hd c B q) q := by
  have hAu : ‖stripExp (0,A)‖=1 := by rw [stripExp_norm]; simp
  have hBu : ‖stripExp (0,B)‖=1 := by rw [stripExp_norm]; simp
  rw [completed_closedRay_eq,completed_closedRay_eq]
  exact actual_dynamical_ray_pair_line hd (globalChart d hd) hc hAu hBu
    (by simpa only [physicalStrip_as_ray] using hlandA)
    (by simpa only [physicalStrip_as_ray] using hlandB)

/-- A positive-height physical point lies on a given closed landed ray
    exactly when its angle has the expected integer deck difference. -/
theorem mem_completedRay_iff_angle {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {a θ t : ℝ} {q : ℂ} (ht : 0<t)
    (hland : Tendsto (fun u=>physicalStrip hd c (u,a)) (𝓝[>] 0) (𝓝 q)) :
    physicalStrip hd c (t,θ) ∈ actualClosedRay hd c a q ↔
      ∃ j : ℤ,θ=a+j := by
  constructor
  · rintro ⟨u,hu,he⟩
    have hg := congrArg (greenPotential d c) he
    rw [completedRay_green hd hc hland u hu,physicalStrip_green hd hc ht] at hg
    subst u
    rw [completedRay,extendLanding,ite_eq_left ht] at he
    exact ((physicalStrip_fibers hd hc ht ht).mp he).2
  · rintro ⟨j,rfl⟩
    exact ⟨t,ht.le,by rw [completedRay,extendLanding,ite_eq_left ht,physical_turn]⟩

/-- Every component off a closed cut meeting a compact set only at one
    point contains a point outside the compact set. No local connectivity
    of that compact set is presumed. -/
theorem one_point_cut_component_meets_outside {K G : Set ℂ} (hK : IsCompact K)
    {q x : ℂ} (hG : CutTopology.Line K G q) (hx : x∉G) :
    ∃ z∈connectedComponentIn Gᶜ x,z∉K := by
  let U := connectedComponentIn Gᶜ x
  by_contra! hall
  have hUo : IsOpen U := hG.1.isOpen_compl.connectedComponentIn
  have hxU : x∈U := mem_connectedComponentIn hx
  have hUK : U⊆K := hall
  have hcl : closure U⊆U∪G := CutTopology.closure_comp hG.1 x
  have hfr : frontier U⊆{q} := by
    intro z hz
    have hzG := (hcl hz.1).resolve_left (fun h => hz.2 (hUo.interior_eq.symm ▸ h))
    have hzK := closure_minimal hUK hK.isClosed hz.1
    exact hG.2 ▸ ⟨hzK,hzG⟩
  have hfill : TauCeti.filledHull ({q}:Set ℂ)={q} :=
    TauCeti.filledHull_eq_self
      (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) q).isPreconnected
      (unbounded_compl_of_bounded (isCompact_singleton (x:=q)).isBounded)
  have hsub := TauCeti.subset_filledHull_of_frontier_subset (hK.isBounded.subset hUK) hfr
  rw [hfill] at hsub
  have hxq : x=q := hsub hxU
  have hqG : q∈G := (hG.2.symm ▸ mem_singleton q : q∈K∩G).2
  exact hx (hxq.symm ▸ hqG)

/-- The physical exterior angular strip between the two marked rays. -/
noncomputable def exteriorSector {d : ℕ} (hd : 2≤d) (c : ℂ) (A B : ℝ) : Set ℂ :=
  physicalStrip hd c '' (Ioi 0 ×ˢ Ioo A B)

theorem exteriorSector_preconnected {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    (A B : ℝ) : IsPreconnected (exteriorSector hd c A B) :=
  (isPreconnected_Ioi.prod isPreconnected_Ioo).image _
    ((continuousOn_physicalStrip hd hc).mono (fun _ h=>h.1))

theorem exteriorSector_avoid_pair {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {A B : ℝ} {q : ℂ} (hAB : A<B) (hB1 : B<A+1)
    (hlandA : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q)) :
    exteriorSector hd c A B ⊆ (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ ∧
    exteriorSector hd c B (A+1) ⊆ (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ := by
  constructor
  · rintro _ ⟨⟨t,θ⟩,⟨ht,hθ⟩,rfl⟩ (hA|hB)
    · obtain ⟨j,hj⟩ := (mem_completedRay_iff_angle hd hc ht hlandA).mp hA
      exact no_integer_turn hθ.1 (hθ.2.trans hB1) j hj
    · obtain ⟨j,hj⟩ := (mem_completedRay_iff_angle hd hc ht hlandB).mp hB
      exact no_integer_turn hθ.2 (by linarith [hθ.1]) (-j) (by push_cast; linarith)
  · rintro _ ⟨⟨t,θ⟩,⟨ht,hθ⟩,rfl⟩ (hA|hB)
    · obtain ⟨j,hj⟩ := (mem_completedRay_iff_angle hd hc ht hlandA).mp hA
      exact no_integer_turn (hAB.trans hθ.1) hθ.2 j hj
    · obtain ⟨j,hj⟩ := (mem_completedRay_iff_angle hd hc ht hlandB).mp hB
      exact no_integer_turn hθ.1 (by linarith [hθ.2]) j hj

/-- Every exterior point avoiding the actual landed pair lies in one of
    the two genuine exterior angular intervals, modulo a deck turn. -/
theorem exterior_point_on_one_side {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {A B : ℝ} {q z : ℂ} (hAB : A<B) (hB1 : B<A+1)
    (hlandA : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q))
    (hzG : 0<greenPotential d c z)
    (hz : z∉actualClosedRay hd c A q ∪ actualClosedRay hd c B q) :
    z∈exteriorSector hd c A B ∨ z∈exteriorSector hd c B (A+1) := by
  obtain ⟨p,hp,_,hpz⟩ := physicalStrip_onto hd hc hzG
  obtain ⟨j,hj,hj'⟩ := GeneralMultibrot.PrimitiveExteriorAccess.ExteriorStrip.shifted_fundamental A p.2
  let θ := p.2-(j:ℝ)
  have hθA : A≤θ := by dsimp [θ]; linarith
  have hθ1 : θ<A+1 := by dsimp [θ]; push_cast at hj'; linarith
  have hz' : physicalStrip hd c (p.1,θ)=z := by
    have h := physical_turn hd c p.1 θ j
    rw [show θ+(j:ℝ)=p.2 by dsimp [θ]; ring] at h
    exact h.symm.trans hpz
  have hθA' : A<θ := by
    by_contra h
    have he : θ=A := le_antisymm (le_of_not_gt h) hθA
    apply hz
    exact Or.inl ⟨p.1,hp.le,by
      rw [completedRay,extendLanding,ite_eq_left hp,← he,hz']⟩
  rcases lt_trichotomy θ B with h|h|h
  · exact Or.inl ⟨(p.1,θ),⟨hp,⟨hθA',h⟩⟩,hz'⟩
  · exact (hz (Or.inr ⟨p.1,hp.le,by rw [completedRay,extendLanding,ite_eq_left hp,← h,hz']⟩)).elim
  · exact Or.inr ⟨(p.1,θ),⟨hp,⟨h,hθ1⟩⟩,hz'⟩

/-- Both and only the actual two complementary components exist. The
    explicit reference points are true rays, not a schematic partition. -/
theorem dynamical_ray_pair_two_components {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {A B : ℝ} {q : ℂ} (hAB : A<B) (hB1 : B<A+1)
    (hlandA : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q)) :
    let G := actualClosedRay hd c A q ∪ actualClosedRay hd c B q
    let U := connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
    let W := connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
    IsOpen U ∧ IsOpen W ∧ Disjoint U W ∧ U∪W=Gᶜ ∧
      exteriorSector hd c A B ⊆ U ∧ exteriorSector hd c B (A+1) ⊆ W := by
  dsimp only
  let G := actualClosedRay hd c A q ∪ actualClosedRay hd c B q
  let a := physicalStrip hd c (1,(A+B)/2)
  let b := physicalStrip hd c (1,(B+A+1)/2)
  let U := connectedComponentIn Gᶜ a
  let W := connectedComponentIn Gᶜ b
  let E := exteriorSector hd c A B
  let H := exteriorSector hd c B (A+1)
  have hLine := actual_closed_pair_line hd hc hlandA hlandB
  have hG : IsClosed G := hLine.1
  have hUo : IsOpen U := hG.isOpen_compl.connectedComponentIn
  have hWo : IsOpen W := hG.isOpen_compl.connectedComponentIn
  have haE : a∈E := ⟨(1,(A+B)/2),⟨one_pos,⟨by linarith,by linarith⟩⟩,rfl⟩
  have hbH : b∈H := ⟨(1,(B+A+1)/2),⟨one_pos,⟨by linarith,by linarith⟩⟩,rfl⟩
  obtain ⟨hEG,hHG⟩ := exteriorSector_avoid_pair hd hc hAB hB1 hlandA hlandB
  have hEU : E⊆U := (exteriorSector_preconnected hd hc A B).subset_connectedComponentIn haE hEG
  have hHW : H⊆W := (exteriorSector_preconnected hd hc B (A+1)).subset_connectedComponentIn hbH hHG
  have hne : U≠W := by
    intro he
    exact actual_ray_pair_separates_angular_sides hd hc hAB hB1
      ⟨show A<(A+B)/2 by linarith,show (A+B)/2<B by linarith⟩
      ⟨show B<(B+A+1)/2 by linarith,show (B+A+1)/2<A+1 by linarith⟩
      one_pos one_pos hlandA hlandB (S:=U) isPreconnected_connectedComponentIn
      (hEU haE) (he.symm ▸ hHW hbH) (connectedComponentIn_subset _ _)
  have hDis : Disjoint U W := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    exact hne ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm)
  refine ⟨hUo,hWo,hDis,subset_antisymm (union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)) ?_,hEU,hHW⟩
  intro x hx
  obtain ⟨z,hzx,hzK⟩ := one_point_cut_component_meets_outside (isCompact_filledJuliaSet hd c) hLine hx
  have hzG : 0<greenPotential d c z := greenPotential_pos_of_not_mem_filled hd hzK
  have hzcut : z∉G := connectedComponentIn_subset _ _ hzx
  rcases exterior_point_on_one_side hd hc hAB hB1 hlandA hlandB hzG hzcut with hzE|hzH
  · have hEq : connectedComponentIn Gᶜ x = U :=
      (connectedComponentIn_eq hzx).trans (connectedComponentIn_eq (hEU hzE)).symm
    apply Or.inl
    change x∈U
    rw [← hEq]; exact mem_connectedComponentIn hx
  · have hEq : connectedComponentIn Gᶜ x = W :=
      (connectedComponentIn_eq hzx).trans (connectedComponentIn_eq (hHW hzH)).symm
    apply Or.inr
    change x∈W
    rw [← hEq]; exact mem_connectedComponentIn hx


/-- The genuine angular sector below a positive equipotential is
    connected. Cutting off the upper potential cannot leave a hidden
    bounded component in the filled set: its frontier there would be
    contained in the one landing mark. -/
theorem actual_truncated_left_sector_preconnected {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {A B cap : ℝ} {q : ℂ} (hAB : A<B) (hB1 : B<A+1)
    (hcap : 0<cap)
    (hlandA : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q)) :
    IsPreconnected (connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
      (physicalStrip hd c (1,(A+B)/2)) ∩ {z : ℂ | greenPotential d c z<cap}) := by
  let G := actualClosedRay hd c A q ∪ actualClosedRay hd c B q
  let U := connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
  let W := connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
  let T := U ∩ {z : ℂ | greenPotential d c z<cap}
  let E := exteriorSector hd c A B
  let H := exteriorSector hd c B (A+1)
  obtain ⟨hUo,hWo,hDis,_,hEU,hHW⟩ :=
    dynamical_ray_pair_two_components hd hc hAB hB1 hlandA hlandB
  have hLine := actual_closed_pair_line hd hc hlandA hlandB
  have hgc : Continuous (fun z : ℂ=>greenPotential d c z) :=
    (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  let G' := G ∪ {z : ℂ | cap≤greenPotential d c z}
  have hG' : IsClosed G' := hLine.1.union (isClosed_le continuous_const hgc)
  have hLine' : CutTopology.Line (filledJuliaSet d c) G' q := by
    refine ⟨hG',?_⟩
    have he : filledJuliaSet d c ∩ {z : ℂ | cap≤greenPotential d c z}=∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro z ⟨hz,hzg⟩
      have h0 := greenPotential_zero_of_mem_filled hd hz
      exact (not_le_of_gt hcap) (h0 ▸ hzg)
    change filledJuliaSet d c ∩ (G ∪ {z : ℂ | cap≤greenPotential d c z})={q}
    rw [inter_union_distrib_left,he,union_empty,hLine.2]
  let J : Set ℂ := physicalStrip hd c '' (Ioo 0 cap ×ˢ Ioo A B)
  have hJcon : IsPreconnected J := (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    ((continuousOn_physicalStrip hd hc).mono (fun _ h=>h.1.1))
  have hJsub : J⊆T := by
    rintro _ ⟨⟨s,θ⟩,⟨hs,hθ⟩,rfl⟩
    exact ⟨hEU ⟨(s,θ),⟨hs.1,hθ⟩,rfl⟩,by
      change greenPotential d c (physicalStrip hd c (s,θ))<cap
      rw [physicalStrip_green hd hc hs.1]; exact hs.2⟩
  have hTsub : T⊆G'ᶜ := by
    intro z hz hbad
    rcases hbad with h|h
    · exact connectedComponentIn_subset _ _ hz.1 h
    · have hh : greenPotential d c z<cap := hz.2
      exact (not_le_of_gt hh) h
  let b := physicalStrip hd c (cap/2,(A+B)/2)
  have hbJ : b∈J :=
    ⟨(cap/2,(A+B)/2),⟨⟨half_pos hcap,half_lt_self hcap⟩,⟨by linarith,by linarith⟩⟩,rfl⟩
  refine isPreconnected_of_forall b ?_
  intro x hx
  let C := connectedComponentIn G'ᶜ x
  have hxC : x∈C := mem_connectedComponentIn (hTsub hx)
  have hCcon : IsPreconnected C := isPreconnected_connectedComponentIn
  have hCsub : C⊆G'ᶜ := connectedComponentIn_subset _ _
  have hCG : C⊆Gᶜ := fun z hz hzG => hCsub hz (Or.inl hzG)
  have hCU : C⊆U := by
    have h := hCcon.subset_connectedComponentIn hxC hCG
    rwa [← connectedComponentIn_eq hx.1] at h
  have hCT : C⊆T := by
    intro z hz
    refine ⟨hCU hz,?_⟩
    change greenPotential d c z<cap
    exact lt_of_not_ge (fun hh => hCsub hz (Or.inr hh))
  obtain ⟨z,hzC,hzK⟩ := one_point_cut_component_meets_outside (isCompact_filledJuliaSet hd c)
    hLine' (hTsub hx)
  have hzG := greenPotential_pos_of_not_mem_filled hd hzK
  have hzE : z∈E := (exterior_point_on_one_side hd hc hAB hB1 hlandA hlandB hzG (hCG hzC)).resolve_right
    (fun hzH => Set.disjoint_left.mp hDis (hCU hzC) (hHW hzH))
  have hzJ : z∈J := by
    obtain ⟨⟨s,θ⟩,⟨hs,hθ⟩,rfl⟩ := hzE
    have hsc : s<cap := by
      have hh := (hCT hzC).2
      change greenPotential d c (physicalStrip hd c (s,θ))<cap at hh
      rwa [physicalStrip_green hd hc hs] at hh
    exact ⟨(s,θ),⟨⟨hs,hsc⟩,hθ⟩,rfl⟩
  have hJC := hJcon.subset_connectedComponentIn hzJ (hJsub.trans hTsub)
  rw [← connectedComponentIn_eq hzC] at hJC
  exact ⟨C,hCT,hJC hbJ,hxC,hCcon⟩

end GeneralMultibrot.ActualDynamicalRaySectors

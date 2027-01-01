module

public import GeneralMultibrot.ActualParameterSectorSeparation
public import GeneralMultibrot.ActualDynamicalRaySectors
public import GeneralMultibrot.ActualParameterBoettcher

@[expose] public section

open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.PrimitiveExteriorSeparation
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualDynamicalSectorSeparation (extendLanding)
open GeneralMultibrot.ActualDynamicalRaySectors (one_point_cut_component_meets_outside)

namespace GeneralMultibrot.ActualParameterRaySectors

set_option maxHeartbeats 1500000

theorem parameterStrip_turn {d : ℕ} (E : ExteriorData d) (t θ : ℝ) (j : ℤ) :
    parameterStrip E (t,θ+j)=parameterStrip E (t,θ) :=
  congrArg E.chart.symm (stripExp_period t θ j)

theorem parameterStrip_onto {d : ℕ} (hd : 2≤d) (E : ExteriorData d)
    {z : ℂ} (hz : 0<scaledPotential d z) :
    ∃ q : ℝ×ℝ,0<q.1 ∧ q.1=scaledPotential d z ∧ parameterStrip E q=z := by
  have hzM : z∉multibrotSet d := by
    change z∈(multibrotSet d)ᶜ
    rw [← scaled_positive_eq_exterior hd E]
    exact hz
  have hzS : z∈E.chart.source := by rwa [E.source_eq]
  have hφ : ‖E.chart z‖=Real.exp (scaledPotential d z) := E.modulus_eq _ hzM
  have hφ0 : E.chart z≠0 := by
    intro h; rw [h,norm_zero] at hφ; exact (Real.exp_pos _).ne' hφ.symm
  obtain ⟨q,hq,hq'⟩ := stripExp_onto hφ0
  rw [hφ,Real.log_exp] at hq
  refine ⟨q,hq.symm ▸ hz,hq,?_⟩
  unfold parameterStrip
  rw [hq']; exact E.chart.left_inv hzS

theorem completed_parameterRay_eq {d : ℕ} (hd : 2≤d) (E : ExteriorData d) (a : ℝ) (q : ℂ) :
    actualClosedParameterRay E a q=ParameterRaysCore.closedRay E (stripExp (0,a)) q := by
  ext z; constructor
  · rintro ⟨t,ht,rfl⟩
    rcases ht.eq_or_lt with h|h
    · subst t; exact Or.inl (by simp [completedParameterRay,extendLanding])
    · refine Or.inr ⟨t/(d:ℝ),div_pos h (by exact_mod_cast (by omega : 0<d)),?_⟩
      rw [completedParameterRay,extendLanding,ite_eq_left h,parameterStrip_as_ray hd E]
  · rintro (h|⟨t,ht,rfl⟩)
    · exact ⟨0,le_rfl,by simpa [completedParameterRay,extendLanding] using h.symm⟩
    · have hdt : 0<(d:ℝ)*t := mul_pos (by exact_mod_cast (by omega : 0<d)) ht
      refine ⟨(d:ℝ)*t,hdt.le,?_⟩
      rw [completedParameterRay,extendLanding,ite_eq_left hdt,parameterStrip_as_ray hd E]
      congr 1
      field_simp

theorem rayPt_lands_of_parameterStrip_lands {d : ℕ} (hd : 2≤d) (E : ExteriorData d)
    {a : ℝ} {q : ℂ}
    (h : Tendsto (fun t=>parameterStrip E (t,a)) (𝓝[>] 0) (𝓝 q)) :
    Tendsto (ParameterRaysCore.rayPt E (stripExp (0,a))) (𝓝[>] 0) (𝓝 q) := by
  have hd0 : 0<(d:ℝ) := by exact_mod_cast (by omega : 0<d)
  have hscale : Tendsto (fun t : ℝ=>(d:ℝ)*t) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_,?_⟩
    · have hc : Continuous (fun t : ℝ=>(d:ℝ)*t) := by fun_prop
      have hh : Tendsto (fun t : ℝ=>(d:ℝ)*t) (𝓝[>] 0) (𝓝 ((d:ℝ)*0)) := (hc.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using hh
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos hd0 ht
  apply (h.comp hscale).congr
  intro t
  rw [Function.comp_apply,parameterStrip_as_ray hd E]
  congr 1
  field_simp

theorem actual_parameter_closed_pair_line {d : ℕ} (hd : 2≤d) (E : ExteriorData d)
    {A B : ℝ} {q : ℂ}
    (hlandA : Tendsto (fun u=>parameterStrip E (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>parameterStrip E (u,B)) (𝓝[>] 0) (𝓝 q)) :
    CutTopology.Line (multibrotSet d)
      (actualClosedParameterRay E A q ∪ actualClosedParameterRay E B q) q := by
  have hAu : ‖stripExp (0,A)‖=1 := by rw [stripExp_norm]; simp
  have hBu : ‖stripExp (0,B)‖=1 := by rw [stripExp_norm]; simp
  rw [completed_parameterRay_eq hd E,completed_parameterRay_eq hd E]
  exact ParameterRaysCore.actual_ray_pair_line hd E hAu hBu
    (rayPt_lands_of_parameterStrip_lands hd E hlandA) (rayPt_lands_of_parameterStrip_lands hd E hlandB)

theorem mem_completed_parameterRay_iff_angle {d : ℕ} (hd : 2≤d) (E : ExteriorData d)
    {a θ t : ℝ} {q : ℂ} (ht : 0<t)
    (hland : Tendsto (fun u=>parameterStrip E (u,a)) (𝓝[>] 0) (𝓝 q)) :
    parameterStrip E (t,θ) ∈ actualClosedParameterRay E a q ↔
      ∃ j : ℤ,θ=a+j := by
  constructor
  · rintro ⟨u,hu,he⟩
    have hg := congrArg (scaledPotential d) he
    rw [completedParameterRay_potential hd E hland u hu,parameterStrip_potential E ht] at hg
    subst u
    rw [completedParameterRay,extendLanding,ite_eq_left ht] at he
    exact ((parameterStrip_fibers E ht ht).mp he).2
  · rintro ⟨j,rfl⟩
    exact ⟨t,ht.le,by rw [completedParameterRay,extendLanding,ite_eq_left ht,parameterStrip_turn]⟩


noncomputable def parameterExteriorSector {d : ℕ} (E : ExteriorData d) (A B : ℝ) : Set ℂ :=
  parameterStrip E '' (Ioi 0 ×ˢ Ioo A B)

theorem parameterExteriorSector_preconnected {d : ℕ} (hd : 2≤d) (E : ExteriorData d)
    (A B : ℝ) : IsPreconnected (parameterExteriorSector E A B) :=
  (isPreconnected_Ioi.prod isPreconnected_Ioo).image _
    ((continuousOn_parameterStrip E).mono (fun _ h=>h.1))

theorem parameterExteriorSector_avoid_pair {d : ℕ} (hd : 2≤d) (E : ExteriorData d)
    {A B : ℝ} {q : ℂ} (hAB : A<B) (hB1 : B<A+1)
    (hlandA : Tendsto (fun u=>parameterStrip E (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>parameterStrip E (u,B)) (𝓝[>] 0) (𝓝 q)) :
    parameterExteriorSector E A B ⊆ (actualClosedParameterRay E A q ∪ actualClosedParameterRay E B q)ᶜ ∧
    parameterExteriorSector E B (A+1) ⊆ (actualClosedParameterRay E A q ∪ actualClosedParameterRay E B q)ᶜ := by
  constructor
  · rintro _ ⟨⟨t,θ⟩,⟨ht,hθ⟩,rfl⟩ (hA|hB)
    · obtain ⟨j,hj⟩ := (mem_completed_parameterRay_iff_angle hd E ht hlandA).mp hA
      exact no_integer_turn hθ.1 (hθ.2.trans hB1) j hj
    · obtain ⟨j,hj⟩ := (mem_completed_parameterRay_iff_angle hd E ht hlandB).mp hB
      exact no_integer_turn hθ.2 (by linarith [hθ.1]) (-j) (by push_cast; linarith)
  · rintro _ ⟨⟨t,θ⟩,⟨ht,hθ⟩,rfl⟩ (hA|hB)
    · obtain ⟨j,hj⟩ := (mem_completed_parameterRay_iff_angle hd E ht hlandA).mp hA
      exact no_integer_turn (hAB.trans hθ.1) hθ.2 j hj
    · obtain ⟨j,hj⟩ := (mem_completed_parameterRay_iff_angle hd E ht hlandB).mp hB
      exact no_integer_turn hθ.1 (by linarith [hθ.2]) j hj

/-- Every exterior point avoiding the actual landed pair lies in one of
    the two genuine exterior angular intervals, modulo a deck turn. -/
theorem parameter_exterior_point_on_one_side {d : ℕ} (hd : 2≤d) (E : ExteriorData d)
    {A B : ℝ} {q z : ℂ} (hAB : A<B) (hB1 : B<A+1)
    (hlandA : Tendsto (fun u=>parameterStrip E (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>parameterStrip E (u,B)) (𝓝[>] 0) (𝓝 q))
    (hzG : 0<scaledPotential d z)
    (hz : z∉actualClosedParameterRay E A q ∪ actualClosedParameterRay E B q) :
    z∈parameterExteriorSector E A B ∨ z∈parameterExteriorSector E B (A+1) := by
  obtain ⟨p,hp,_,hpz⟩ := parameterStrip_onto hd E hzG
  obtain ⟨j,hj,hj'⟩ := GeneralMultibrot.PrimitiveExteriorAccess.ExteriorStrip.shifted_fundamental A p.2
  let θ := p.2-(j:ℝ)
  have hθA : A≤θ := by dsimp [θ]; linarith
  have hθ1 : θ<A+1 := by dsimp [θ]; push_cast at hj'; linarith
  have hz' : parameterStrip E (p.1,θ)=z := by
    have h := parameterStrip_turn E p.1 θ j
    rw [show θ+(j:ℝ)=p.2 by dsimp [θ]; ring] at h
    exact h.symm.trans hpz
  have hθA' : A<θ := by
    by_contra h
    have he : θ=A := le_antisymm (le_of_not_gt h) hθA
    apply hz
    exact Or.inl ⟨p.1,hp.le,by
      rw [completedParameterRay,extendLanding,ite_eq_left hp,← he,hz']⟩
  rcases lt_trichotomy θ B with h|h|h
  · exact Or.inl ⟨(p.1,θ),⟨hp,⟨hθA',h⟩⟩,hz'⟩
  · exact (hz (Or.inr ⟨p.1,hp.le,by rw [completedParameterRay,extendLanding,ite_eq_left hp,← h,hz']⟩)).elim
  · exact Or.inr ⟨(p.1,θ),⟨hp,⟨h,hθ1⟩⟩,hz'⟩

/-- Both and only the actual two complementary components exist. The
    explicit reference points are true rays, not a schematic partition. -/
theorem parameter_ray_pair_two_components {d : ℕ} (hd : 2≤d) (E : ExteriorData d)
    {A B : ℝ} {q : ℂ} (hAB : A<B) (hB1 : B<A+1)
    (hlandA : Tendsto (fun u=>parameterStrip E (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>parameterStrip E (u,B)) (𝓝[>] 0) (𝓝 q)) :
    let G := actualClosedParameterRay E A q ∪ actualClosedParameterRay E B q
    let U := connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
    let W := connectedComponentIn Gᶜ (parameterStrip E (1,(B+A+1)/2))
    IsOpen U ∧ IsOpen W ∧ Disjoint U W ∧ U∪W=Gᶜ ∧
      parameterExteriorSector E A B ⊆ U ∧ parameterExteriorSector E B (A+1) ⊆ W := by
  dsimp only
  let G := actualClosedParameterRay E A q ∪ actualClosedParameterRay E B q
  let a := parameterStrip E (1,(A+B)/2)
  let b := parameterStrip E (1,(B+A+1)/2)
  let U := connectedComponentIn Gᶜ a
  let W := connectedComponentIn Gᶜ b
  let ES := parameterExteriorSector E A B
  let H := parameterExteriorSector E B (A+1)
  have hLine := actual_parameter_closed_pair_line hd E hlandA hlandB
  have hG : IsClosed G := hLine.1
  have hUo : IsOpen U := hG.isOpen_compl.connectedComponentIn
  have hWo : IsOpen W := hG.isOpen_compl.connectedComponentIn
  have haE : a∈ES := ⟨(1,(A+B)/2),⟨one_pos,⟨by linarith,by linarith⟩⟩,rfl⟩
  have hbH : b∈H := ⟨(1,(B+A+1)/2),⟨one_pos,⟨by linarith,by linarith⟩⟩,rfl⟩
  obtain ⟨hEG,hHG⟩ := parameterExteriorSector_avoid_pair hd E hAB hB1 hlandA hlandB
  have hEU : ES⊆U := (parameterExteriorSector_preconnected hd E A B).subset_connectedComponentIn haE hEG
  have hHW : H⊆W := (parameterExteriorSector_preconnected hd E B (A+1)).subset_connectedComponentIn hbH hHG
  have hne : U≠W := by
    intro he
    exact actual_parameter_ray_pair_separates_angular_sides hd E hAB hB1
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
  obtain ⟨z,hzx,hzK⟩ := one_point_cut_component_meets_outside (isCompact_multibrotSet_of_two_le hd) hLine hx
  have hzG : 0<scaledPotential d z := by
    change z∈{z | 0<scaledPotential d z}
    rwa [scaled_positive_eq_exterior hd E]
  have hzcut : z∉G := connectedComponentIn_subset _ _ hzx
  rcases parameter_exterior_point_on_one_side hd E hAB hB1 hlandA hlandB hzG hzcut with hzE|hzH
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

/-- The closed parameter wake on either side of a genuine one-point
cut is a continuum, even if the chosen exterior reference point
does not itself belong to the parameter set. -/
theorem actual_parameter_wake_connected {d : ℕ} (hd : 2≤d) {G : Set ℂ} {q x : ℂ}
    (hG : CutTopology.Line (multibrotSet d) G q) :
    IsCompact (multibrotSet d∩CutTopology.side G x) ∧
      IsConnected (multibrotSet d∩CutTopology.side G x) := by
  have hM := (GeneralMultibrot.ActualParameterBoettcher.actual_parameter_chart_bij_and_connected d hd).2
  have hMc := isCompact_multibrotSet_of_two_le hd
  have hq : q∈multibrotSet d∩G := by rw [hG.2]; exact mem_singleton q
  have hq' : q∈multibrotSet d∩CutTopology.side G x := ⟨hq.1,Or.inr hq.2⟩
  have hclosed := CutTopology.isClosed_side hG.1 x
  refine ⟨hMc.inter_right hclosed,⟨⟨q,hq'⟩,?_⟩⟩
  by_cases h : (multibrotSet d∩connectedComponentIn Gᶜ x).Nonempty
  · obtain ⟨c,hcM,hcx⟩ := h
    have heq : CutTopology.side G x=CutTopology.side G c := by
      unfold CutTopology.side
      rw [connectedComponentIn_eq hcx]
    rw [heq]
    exact CutTopology.cut_conn (M:=multibrotSet d) subset_rfl hM.isPreconnected hMc.isClosed hG hcM
  · have heq : multibrotSet d∩CutTopology.side G x={q} := by
      ext z
      constructor
      · rintro ⟨hz,hzC|hzG⟩
        · exact (h ⟨z,hz,hzC⟩).elim
        · exact hG.2 ▸ (show z∈multibrotSet d∩G from ⟨hz,hzG⟩)
      · rintro rfl; exact hq'
    rw [heq]
    exact isPreconnected_singleton

/-- The genuine parameter wakes form two closed continua meeting
exactly at the common landing parameter and exhausting M_d. -/
theorem actual_two_parameter_wakes {d : ℕ} (hd : 2≤d) (E : ExteriorData d)
    {A B : ℝ} {q : ℂ} (hAB : A<B) (hB1 : B<A+1)
    (hlandA : Tendsto (fun u=>parameterStrip E (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>parameterStrip E (u,B)) (𝓝[>] 0) (𝓝 q)) :
    let G := actualClosedParameterRay E A q∪actualClosedParameterRay E B q
    let W₁ := multibrotSet d∩CutTopology.side G (parameterStrip E (1,(A+B)/2))
    let W₂ := multibrotSet d∩CutTopology.side G (parameterStrip E (1,(B+A+1)/2))
    IsCompact W₁ ∧ IsConnected W₁ ∧ IsCompact W₂ ∧ IsConnected W₂ ∧
      W₁∪W₂=multibrotSet d ∧ W₁∩W₂={q} := by
  dsimp only
  let G := actualClosedParameterRay E A q∪actualClosedParameterRay E B q
  let a := parameterStrip E (1,(A+B)/2)
  let b := parameterStrip E (1,(B+A+1)/2)
  let U := connectedComponentIn Gᶜ a
  let V := connectedComponentIn Gᶜ b
  let W₁ := multibrotSet d∩CutTopology.side G a
  let W₂ := multibrotSet d∩CutTopology.side G b
  have hG := actual_parameter_closed_pair_line hd E hlandA hlandB
  obtain ⟨hU,hV,hDis,hCover,hleft,hright⟩ := parameter_ray_pair_two_components hd E hAB hB1 hlandA hlandB
  obtain ⟨hW₁c,hW₁conn⟩ := actual_parameter_wake_connected (x:=a) hd hG
  obtain ⟨hW₂c,hW₂conn⟩ := actual_parameter_wake_connected (x:=b) hd hG
  refine ⟨hW₁c,hW₁conn,hW₂c,hW₂conn,?_ ,?_⟩
  · change W₁∪W₂=multibrotSet d
    ext z;constructor
    · rintro (h|h); exact h.1; exact h.1
    · intro hz
      by_cases hzg : z∈G
      · exact Or.inl ⟨hz,Or.inr hzg⟩
      · have hu : z∈U∪V := by rw [hCover]; exact hzg
        rcases hu with h|h
        · exact Or.inl ⟨hz,Or.inl h⟩
        · exact Or.inr ⟨hz,Or.inl h⟩
  · change W₁∩W₂={q}
    ext z;constructor
    · rintro ⟨⟨hzM,hzU|hzG⟩,⟨_,hzV|hzg⟩⟩
      · exact False.elim (Set.disjoint_left.1 hDis hzU hzV)
      · exact hG.2 ▸ (show z∈multibrotSet d∩G from ⟨hzM,hzg⟩)
      · exact hG.2 ▸ (show z∈multibrotSet d∩G from ⟨hzM,hzG⟩)
      · exact hG.2 ▸ (show z∈multibrotSet d∩G from ⟨hzM,hzG⟩)
    · intro hz
      have he : z=q := hz
      subst z
      have hq : q∈multibrotSet d∩G := by rw [hG.2]; exact mem_singleton q
      exact ⟨⟨hq.1,Or.inr hq.2⟩,⟨hq.1,Or.inr hq.2⟩⟩


/-- Strict angular nesting of two true landed parameter-ray pairs
implies inclusion of the associated closed physical wakes. Their
landing parameters may coincide; no MLC or boundary parametrization
of the whole parameter set is assumed. -/
theorem actual_nested_parameter_wakes {d : ℕ} (hd : 2≤d) (E : ExteriorData d)
    {A B C D : ℝ} {q p : ℂ} (hAC : A<C) (hCD : C<D) (hDB : D<B) (hB1 : B<A+1)
    (hA : Tendsto (fun u=>parameterStrip E (u,A)) (𝓝[>] 0) (𝓝 q))
    (hB : Tendsto (fun u=>parameterStrip E (u,B)) (𝓝[>] 0) (𝓝 q))
    (hC : Tendsto (fun u=>parameterStrip E (u,C)) (𝓝[>] 0) (𝓝 p))
    (hD : Tendsto (fun u=>parameterStrip E (u,D)) (𝓝[>] 0) (𝓝 p)) :
    let G₁ := actualClosedParameterRay E A q∪actualClosedParameterRay E B q
    let G₂ := actualClosedParameterRay E C p∪actualClosedParameterRay E D p
    CutTopology.side G₂ (parameterStrip E (1,(C+D)/2))⊆
      CutTopology.side G₁ (parameterStrip E (1,(A+B)/2)) := by
  dsimp only
  have hAB : A<B := hAC.trans (hCD.trans hDB)
  have hD1 : D<C+1 := by linarith
  let G₁ := actualClosedParameterRay E A q∪actualClosedParameterRay E B q
  let G₂ := actualClosedParameterRay E C p∪actualClosedParameterRay E D p
  let a₁ := parameterStrip E (1,(A+B)/2)
  let b₁ := parameterStrip E (1,(B+A+1)/2)
  let a₂ := parameterStrip E (1,(C+D)/2)
  let b₂ := parameterStrip E (1,(D+C+1)/2)
  let U₁ := connectedComponentIn G₁ᶜ a₁
  let V₁ := connectedComponentIn G₁ᶜ b₁
  let U₂ := connectedComponentIn G₂ᶜ a₂
  let V₂ := connectedComponentIn G₂ᶜ b₂
  obtain ⟨_,_,hdis₁,hcov₁,hleft₁,hright₁⟩ := parameter_ray_pair_two_components hd E hAB hB1 hA hB
  obtain ⟨_,_,hdis₂,hcov₂,hleft₂,hright₂⟩ := parameter_ray_pair_two_components hd E hCD hD1 hC hD
  have hline₁ := actual_parameter_closed_pair_line hd E hA hB
  have hpcl : p∈closure U₁ := by
    apply mem_closure_of_tendsto hC
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hleft₁ ⟨(t,C),⟨ht,⟨hAC,hCD.trans hDB⟩⟩,rfl⟩
  have hp₁ : p∈U₁∪G₁ := CutTopology.closure_comp hline₁.1 a₁ hpcl
  have hG₂ : G₂⊆U₁∪G₁ := by
    rintro z (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · rcases ht.eq_or_lt with h|h
      · subst t; simpa [completedParameterRay,extendLanding] using hp₁
      · rw [completedParameterRay,extendLanding,ite_eq_left h]
        exact Or.inl (hleft₁ ⟨(t,C),⟨h,⟨hAC,hCD.trans hDB⟩⟩,rfl⟩)
    · rcases ht.eq_or_lt with h|h
      · subst t; simpa [completedParameterRay,extendLanding] using hp₁
      · rw [completedParameterRay,extendLanding,ite_eq_left h]
        exact Or.inl (hleft₁ ⟨(t,D),⟨h,⟨hAC.trans hCD,hDB⟩⟩,rfl⟩)
  have hV₁G₂ : V₁⊆G₂ᶜ := by
    intro z hz hzg
    rcases hG₂ hzg with hU|hG
    · exact Set.disjoint_left.1 hdis₁ hU hz
    · exact connectedComponentIn_subset G₁ᶜ b₁ hz hG
  have hb₁V₂ : b₁∈V₂ := hright₂
    ⟨(1,(B+A+1)/2),⟨one_pos,⟨by linarith,by linarith⟩⟩,rfl⟩
  have hb₁V₁ : b₁∈V₁ := mem_connectedComponentIn
    ((parameterExteriorSector_avoid_pair hd E hAB hB1 hA hB).2
      ⟨(1,(B+A+1)/2),⟨one_pos,⟨by linarith,by linarith⟩⟩,rfl⟩)
  have hV₁V₂ : V₁⊆V₂ := by
    have h := isPreconnected_connectedComponentIn.subset_connectedComponentIn hb₁V₁ hV₁G₂
    rw [← connectedComponentIn_eq hb₁V₂] at h
    exact h
  have hU₂ : U₂⊆U₁∪G₁ := by
    intro z hz
    by_cases hzg : z∈G₁
    · exact Or.inr hzg
    · have hz' : z∈U₁∪V₁ := by rw [hcov₁]; exact hzg
      rcases hz' with h|h
      · exact Or.inl h
      · exact (Set.disjoint_left.1 hdis₂ hz (hV₁V₂ h)).elim
  exact union_subset hU₂ hG₂


end GeneralMultibrot.ActualParameterRaySectors

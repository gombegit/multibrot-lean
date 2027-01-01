/- A finite fan of actual landed parameter rays. Every physical
complementary component is the sector of two consecutive angular
rays, and has preconnected local approach to the landing point. -/
module
public import GeneralMultibrot.ActualParameterSectorApproach
public import GeneralMultibrot.UnramifiedRaySwitch
public import GeneralMultibrot.ActualShortestPortraitSector

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function TauCeti
open GeneralMultibrot.PrimitiveHullInversion GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualParameterRaySectors GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualParameterSectorApproach GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.UnramifiedRaySwitch GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualDynamicalRaySectors (one_point_cut_component_meets_outside)

namespace GeneralMultibrot.ActualParameterRayFan
set_option maxHeartbeats 1000000

def rayFan {d : ℕ} (E : ExteriorData d) (c : ℂ) (A : Set ℂ) : Set ℂ :=
  ⋃ u∈A,closedRay E u c

theorem rayFan_line {d : ℕ} (hd : 2≤d) (E : ExteriorData d) {c : ℂ} {A : Set ℂ}
    (hA : A.Finite) (hne : A.Nonempty)
    (hRay : ∀ u∈A,PeriodicLanded E c u) :
    CutTopology.Line (multibrotSet d) (rayFan E c A) c := by
  refine ⟨hA.isClosed_biUnion (fun u hu=>isClosed_closedRay hd E (hRay u hu).1 (hRay u hu).2.2),?_⟩
  ext z; constructor
  · rintro ⟨hzM,hzR⟩
    obtain ⟨u,hu⟩ := mem_iUnion.mp hzR
    obtain ⟨huA,huz⟩ := mem_iUnion.mp hu
    have he := closedRay_inter_multibrot hd E (hRay u huA).1 (hRay u huA).2.2
    exact he ▸ (show z∈multibrotSet d∩closedRay E u c from ⟨hzM,huz⟩)
  · intro hz
    have he : z=c := hz
    subst z
    obtain ⟨u,hu⟩ := hne
    exact ⟨ray_landing_mem hd E (hRay u hu).1 (hRay u hu).2.2,
      mem_iUnion.2 ⟨u,mem_iUnion.2 ⟨hu,Or.inl rfl⟩⟩⟩

/-- Finite unit phases have two consecutive angular lifts around
any angle not in the finite set. -/
theorem finite_neighbors {F : Set ℂ} (hF : F.Finite)
    (hUnit : ∀ u∈F,‖u‖=1)
    (hTwo : ∃ a∈F,∃ b∈F,a≠b)
    {θ : ℝ} (hθ : stripExp (0,θ)∉F) :
    ∃ A B : ℝ,A<θ ∧ θ<B ∧ B<A+1 ∧
      stripExp (0,A)∈F ∧ stripExp (0,B)∈F ∧
      ∀ α∈Ioo A B,stripExp (0,α)∉F := by
  classical
  let S : Set ℝ := {a|a∈Ico (θ-1) θ ∧ stripExp (0,a)∈F}
  have hInj : InjOn (fun a : ℝ=>stripExp (0,a)) S := by
    intro a ha b hb he
    obtain ⟨_,j,hj⟩ := (stripExp_fibers a b 0 0).mp he
    have h1 : θ-1≤a := ha.1.1
    have h2 : a<θ := ha.1.2
    have h3 : θ-1≤b := hb.1.1
    have h4 : b<θ := hb.1.2
    have hj0 : j=0 := by
      have ha' : (-1:ℝ)<(j:ℝ) := by linarith
      have hb' : (j:ℝ)<1 := by linarith
      exact_mod_cast (show j=0 by
        have h₁ : -1<j := by exact_mod_cast ha'
        have h₂ : j<1 := by exact_mod_cast hb'
        omega)
    rw [hj,hj0]; simp
  have hSfin : S.Finite := (hF.subset (by rintro _ ⟨a,ha,rfl⟩; exact ha.2)).of_finite_image hInj
  have hRep (u : ℂ) (hu : u∈F) : ∃ a∈S,stripExp (0,a)=u := by
    have hu0 : u≠0 := by intro he; have hh := hUnit u hu; rw [he,norm_zero] at hh; norm_num at hh
    obtain ⟨a,ha,he⟩ := stripExp_onto hu0
    have h0 : a.1=0 := by rw [hUnit _ hu,Real.log_one] at ha; exact ha
    have hEq : stripExp (0,a.2)=u := by rw [← h0]; exact he
    obtain ⟨k,hk0,hk1⟩ := normalize_angle_interval (θ-1) a.2
    have hS : a.2+(k:ℝ)∈Ico (θ-1) θ := ⟨hk0,by linarith⟩
    refine ⟨a.2+(k:ℝ),⟨hS,?_⟩,?_⟩ <;> rw [stripExp_period,hEq]
    exact hu
  obtain ⟨u,hu,v,hv,huv⟩ := hTwo
  obtain ⟨x,hxS,hx⟩ := hRep u hu
  obtain ⟨y,hyS,hy⟩ := hRep v hv
  let f := hSfin.toFinset
  have hfne : f.Nonempty := ⟨x,hSfin.mem_toFinset.mpr hxS⟩
  let A := f.max' hfne
  let C := f.min' hfne
  have hA : A∈S := hSfin.mem_toFinset.mp (Finset.max'_mem f hfne)
  have hC : C∈S := hSfin.mem_toFinset.mp (Finset.min'_mem f hfne)
  have hMax (a : ℝ) (ha : a∈S) : a≤A := Finset.le_max' f a (hSfin.mem_toFinset.mpr ha)
  have hMin (a : ℝ) (ha : a∈S) : C≤a := Finset.min'_le f a (hSfin.mem_toFinset.mpr ha)
  have hCA : C<A := by
    by_contra! h
    have he : x=y := by linarith [hMax x hxS,hMax y hyS,hMin x hxS,hMin y hyS]
    exact huv (hx.symm.trans (he ▸ hy))
  have hCmin : θ-1<C := by
    refine lt_of_le_of_ne hC.1.1 ?_
    intro he
    apply hθ
    have h := stripExp_period 0 C 1
    rw [← he,Int.cast_one,sub_add_cancel] at h
    have hcF := hC.2
    rw [← he] at hcF
    rw [h]; exact hcF
  let B := C+1
  have hB : stripExp (0,B)∈F := by
    change stripExp (0,C+1)∈F
    have he : stripExp (0,C+1)=stripExp (0,C) := by simpa using stripExp_period 0 C 1
    rw [he]; exact hC.2
  have hAB : A<θ := hA.1.2
  have hθB : θ<B := by dsimp [B]; linarith
  have hB1 : B<A+1 := by dsimp [B]; linarith
  refine ⟨A,B,hAB,hθB,hB1,hA.2,hB,?_⟩
  intro α hα hαF
  by_cases hαθ : α<θ
  · have haS : α∈S := ⟨⟨hA.1.1.trans hα.1.le,hαθ⟩,hαF⟩
    exact hα.1.not_ge (hMax _ haS)
  · have hαθ' : θ≤α := le_of_not_gt hαθ
    have he : stripExp (0,α-1)=stripExp (0,α) := by simpa [sub_eq_add_neg] using stripExp_period 0 α (-1)
    have hαC : α<C+1 := hα.2
    have haS : α-1∈S := ⟨⟨by linarith,by linarith [hC.1.2]⟩,he.symm ▸ hαF⟩
    have h := hMin _ haS
    linarith

/-- No ray in an angularly empty open gap can meet the physical
sector except the two delimiting rays on its frontier. -/
theorem parameter_ray_outside_gap {d : ℕ} (hd : 2≤d) (E : ExteriorData d)
    {c : ℂ} {A B α : ℝ} (hAB : A<B) (hB1 : B<A+1)
    (hA : Tendsto (fun t=>parameterStrip E (t,A)) (𝓝[>] 0) (𝓝 c))
    (hB : Tendsto (fun t=>parameterStrip E (t,B)) (𝓝[>] 0) (𝓝 c))
    (hα : ∀ j : ℤ,α+j∉Ioo A B) :
    Disjoint (actualClosedParameterRay E α c)
      (connectedComponentIn (actualClosedParameterRay E A c∪actualClosedParameterRay E B c)ᶜ
        (parameterStrip E (1,(A+B)/2))) := by
  let G := actualClosedParameterRay E A c∪actualClosedParameterRay E B c
  let U := connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
  obtain ⟨_,_,hDis,_,_,hRight⟩ := parameter_ray_pair_two_components hd E hAB hB1 hA hB
  obtain ⟨k,hk0,hk1⟩ := normalize_angle_interval A α
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨t,ht,rfl⟩ hz
  rcases ht.eq_or_lt with he|ht
  · subst t
    exact connectedComponentIn_subset _ _ hz (Or.inl ⟨0,le_rfl,by simp [completedParameterRay,ActualDynamicalSectorSeparation.extendLanding]⟩)
  have hz' : parameterStrip E (t,α)∈U := by
    change completedParameterRay E α c t∈U at hz
    rwa [completedParameterRay,ActualDynamicalSectorSeparation.extendLanding,ite_eq_left ht] at hz
  rw [← parameterStrip_turn E t α k] at hz'
  by_cases heA : α+(k:ℝ)=A
  · rw [heA] at hz'
    exact connectedComponentIn_subset _ _ hz' (Or.inl ⟨t,ht.le,by simp [completedParameterRay,ActualDynamicalSectorSeparation.extendLanding,ht]⟩)
  have hgtA : A<α+(k:ℝ) := lt_of_le_of_ne hk0 (Ne.symm heA)
  have hleB : B≤α+(k:ℝ) := le_of_not_gt (fun he=>hα k ⟨hgtA,he⟩)
  rcases hleB.eq_or_lt with heB|hltB
  · rw [← heB] at hz'
    exact connectedComponentIn_subset _ _ hz' (Or.inr ⟨t,ht.le,by simp [completedParameterRay,ActualDynamicalSectorSeparation.extendLanding,ht]⟩)
  · exact Set.disjoint_left.mp hDis hz' (hRight ⟨(t,α+k),⟨ht,⟨hltB,hk1⟩⟩,rfl⟩)

/-- Every actual finite-ray-fan component is one open sector
between consecutive incident ray angles. -/
theorem finite_ray_fan_component_sector {d : ℕ} (hd : 2≤d) (E : ExteriorData d)
    {c : ℂ} {F : Set ℂ} (hF : F.Finite) (hTwo : ∃ a∈F,∃ b∈F,a≠b)
    (hRay : ∀ u∈F,PeriodicLanded E c u)
    {x : ℂ} (hx : x∉rayFan E c F) :
    ∃ A B : ℝ,A<B ∧ B<A+1 ∧ stripExp (0,A)∈F ∧ stripExp (0,B)∈F ∧
      (∀ α∈Ioo A B,stripExp (0,α)∉F) ∧
      connectedComponentIn (rayFan E c F)ᶜ x=
        connectedComponentIn (actualClosedParameterRay E A c∪actualClosedParameterRay E B c)ᶜ
          (parameterStrip E (1,(A+B)/2)) := by
  obtain ⟨u,hu,v,hv,huv⟩ := hTwo
  have hLine := rayFan_line hd E hF ⟨u,hu⟩ hRay
  let W := connectedComponentIn (rayFan E c F)ᶜ x
  obtain ⟨z,hzW,hzK⟩ := one_point_cut_component_meets_outside (isCompact_multibrotSet_of_two_le hd) hLine hx
  have hzG : 0<scaledPotential d z := mul_pos (by exact_mod_cast (show 0<d by omega)) (greenPotential_pos_of_not_mem hd hzK)
  obtain ⟨p,hpPos,hpG,hpz⟩ := parameterStrip_onto hd E hzG
  have hθ : stripExp (0,p.2)∉F := by
    intro he
    have hzcut : z∈rayFan E c F := mem_iUnion.2 ⟨_,mem_iUnion.2 ⟨he,Or.inr
      ⟨p.1/(d:ℝ),div_pos hpPos (by exact_mod_cast (show 0<d by omega)),by
        rw [← hpz,parameterStrip_as_ray hd E]⟩⟩⟩
    exact connectedComponentIn_subset _ _ hzW hzcut
  obtain ⟨A,B,hAθ,hθB,hB1,hAF,hBF,hEmpty⟩ := finite_neighbors hF (fun u hu=>(hRay u hu).1) (by exact ⟨u,hu,v,hv,huv⟩) hθ
  have hAB : A<B := hAθ.trans hθB
  have hAL := parameterStrip_lands hd E (hRay _ hAF).2.2
  have hBL := parameterStrip_lands hd E (hRay _ hBF).2.2
  let G := actualClosedParameterRay E A c∪actualClosedParameterRay E B c
  let U := connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
  obtain ⟨_,_,_,_,hEU,_⟩ := parameter_ray_pair_two_components hd E hAB hB1 hAL hBL
  have hzU : z∈U := hpz ▸ hEU ⟨p,⟨hpPos,⟨hAθ,hθB⟩⟩,rfl⟩
  have hGF : G⊆rayFan E c F := by
    intro w hw
    rcases hw with h|h
    · rw [completed_parameterRay_eq hd E] at h
      exact mem_iUnion.2 ⟨_,mem_iUnion.2 ⟨hAF,h⟩⟩
    · rw [completed_parameterRay_eq hd E] at h
      exact mem_iUnion.2 ⟨_,mem_iUnion.2 ⟨hBF,h⟩⟩
  have hUsub : U⊆(rayFan E c F)ᶜ := by
    intro w hw
    rintro hfan
    obtain ⟨a,ha⟩ := mem_iUnion.mp hfan
    obtain ⟨haF,hwa⟩ := mem_iUnion.mp ha
    have ha0 : a≠0 := by intro he; have hh := (hRay a haF).1; rw [he,norm_zero] at hh; norm_num at hh
    obtain ⟨q,hq,hEq⟩ := stripExp_onto ha0
    rw [(hRay a haF).1,Real.log_one] at hq
    have haEq : stripExp (0,q.2)=a := by rw [← hq]; exact hEq
    have hNo (j : ℤ) : q.2+(j:ℝ)∉Ioo A B := by
      intro hh
      exact hEmpty _ hh (by rw [stripExp_period,haEq]; exact haF)
    have hDis := parameter_ray_outside_gap hd E hAB hB1 hAL hBL hNo
    rw [completed_parameterRay_eq hd E,haEq] at hDis
    exact Set.disjoint_left.mp hDis hwa hw
  have hWU : W⊆U := by
    have hWG : W⊆Gᶜ := fun w hw=>fun hG=>connectedComponentIn_subset _ _ hw (hGF hG)
    have hh := isPreconnected_connectedComponentIn.subset_connectedComponentIn hzW hWG
    rwa [← connectedComponentIn_eq hzU] at hh
  have hUW : U⊆W := by
    have hh := isPreconnected_connectedComponentIn.subset_connectedComponentIn hzU hUsub
    rwa [← connectedComponentIn_eq hzW] at hh
  exact ⟨A,B,hAB,hB1,hAF,hBF,hEmpty,subset_antisymm hWU hUW⟩

end GeneralMultibrot.ActualParameterRayFan

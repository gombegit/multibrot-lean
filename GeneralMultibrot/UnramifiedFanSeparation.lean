/- A genuine separating consecutive angular gap at a satellite
unramified branch switch, among the complete actual incident fan. -/
module
public import GeneralMultibrot.ActualParameterRayFan
public import GeneralMultibrot.ParabolicParameterPhaseExact

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function TauCeti
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.PeriodicParameterLanding GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ActualPeriodicParameterLanding GeneralMultibrot.RepellingRayStability
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.PeriodicLandingMonodromy GeneralMultibrot.PeriodicParameterConverse
open GeneralMultibrot.RepellingAccessibility GeneralMultibrot.RationalRayLanding
open GeneralMultibrot.UnramifiedRaySwitch GeneralMultibrot.ActualParameterRayFan
open GeneralMultibrot.PrimitiveHullInversion GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualParameterSectorApproach

namespace GeneralMultibrot.UnramifiedFanSeparation
set_option maxHeartbeats 1500000

theorem eventually_landingDomain_outside_fan {d : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {c₀ u : ℂ} {F : Set ℂ} (hc₀ : c₀∈multibrotSet d) (hu : ‖u‖=1)
    {m : ℕ} (hm : 0<m) (hper : u^(d^m)=u)
    (hAllRays : ∀ v,PeriodicLanded E c₀ v→v∈F) (hFne : F.Nonempty) :
    ∀ᶠ c in 𝓝 c₀,c∉rayFan E c₀ F→
      c∈LandingDomain d (fun p=>globalPhi d hd p.1 p.2) u m := by
  have hPhase (i : Fin m) : ∀ᶠ c in 𝓝 c₀,
      c∉rayFan E c₀ F→c∉phaseParameters d
        (fun p=>globalPhi d hd p.1 p.2) (u^(d^i.val)) := by
    have hui : ‖u^(d^i.val)‖=1 := by rw [norm_pow,hu,one_pow]
    have hpi : (u^(d^i.val))^(d^m)=u^(d^i.val) := by
      rw [← pow_mul,mul_comm,pow_mul,hper]
    obtain ⟨c,hc,_,hland⟩ := actual_periodic_parameter_ray_lands hd E hE hui hm hpi
    by_cases he : c=c₀
    · have ha : u^(d^i.val)∈F := hAllRays _ ⟨hui,⟨m,hm,hpi⟩,he ▸ hland⟩
      refine Eventually.of_forall fun w hw hp=>hw (mem_iUnion.2 ⟨_,mem_iUnion.2 ⟨ha,Or.inr ?_⟩⟩)
      rw [← phaseParameters_eq_ray hd E hE hui]
      exact hp
    · have hcl : c₀∉closure
        (phaseParameters d (fun p=>globalPhi d hd p.1 p.2) (u^(d^i.val))) := by
        rw [phaseParameters_eq_ray hd E hE hui,← closedRay_eq_closure hd E hui hland]
        intro hz
        have hh : c₀∈({c}:Set ℂ) := by
          rw [← closedRay_inter_multibrot hd E hui hland]
          exact ⟨hc₀,hz⟩
        exact he (mem_singleton_iff.mp hh).symm
      have hEv : ∀ᶠ c in 𝓝 c₀,c∉closure (phaseParameters d (fun p=>globalPhi d hd p.1 p.2) (u^(d^i.val))) :=
        isClosed_closure.isOpen_compl.mem_nhds hcl
      exact hEv.mono fun _ hx _ hy=>hx (subset_closure hy)
  have hAll : ∀ᶠ c in 𝓝 c₀,∀ i : Fin m,c∉rayFan E c₀ F→
      c∉phaseParameters d (fun p=>globalPhi d hd p.1 p.2) (u^(d^i.val)) :=
    Filter.eventually_all.2 hPhase
  let S : Set ℂ := {c | ∃ z,PeriodicPointOfPeriod d c z m ∧ cycleMultiplier d c z m=1}
  have hS : S.Finite := finite_parameters_of_period_multiplier hd hm 1
  have hn : c₀∉S\{c₀} := by simp
  have hAvoid : ∀ᶠ c in 𝓝 c₀,c∉S\{c₀} :=
    (hS.sdiff (t:={c₀})).isClosed.isOpen_compl.mem_nhds hn
  filter_upwards [hAll,hAvoid] with c hP hA hcut
  refine ⟨?_,?_⟩
  · intro i
    rw [periodic_phase_mod hd hper i]
    exact hP ⟨i%m,Nat.mod_lt _ hm⟩ hcut
  · intro hbad
    apply hA
    refine ⟨hbad,?_⟩
    intro he
    obtain ⟨a,ha⟩ := hFne
    exact hcut (mem_iUnion.2 ⟨a,mem_iUnion.2 ⟨ha,Or.inl he⟩⟩)

theorem unramified_switch_separating_gap {d p : ℕ} (hd : 2≤d)
    {c₀ : ℂ} (hc₀ : c₀∈multibrotSet d) (E : ExteriorData d)
    (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {F : Set ℂ} (hF : F.Finite) (hTwo : ∃ a∈F,∃ b∈F,a≠b)
    (hRay : ∀ u∈F,PeriodicLanded E c₀ u) (hAllRays : ∀ u,PeriodicLanded E c₀ u→u∈F)
    {R r : ℝ} (hR : 0<R) (hr : 0<r)
    {Z : ℂ→ℂ} (hZ : ContinuousOn Z (ball c₀ R))
    (hPerZ : ∀ c∈ball c₀ R,ExactPeriodicPoint d c (Z c) p)
    {P : ℂ→ℂ} (hP0 : P 0=c₀) (hP : ContinuousOn P (ball (0:ℂ) r))
    (hPmap : MapsTo P (ball (0:ℂ) r) (ball c₀ R))
    (hPne : ∀ s∈ball (0:ℂ) r,s≠0→P s≠c₀)
    {v w : ℂ} (hv : ‖v‖=1) (hw : ‖w‖=1)
    (hRep : ∀ t∈Ioo (0:ℝ) r,HasAttractingCycle d (P (t•v)) ∧
      1<‖cycleMultiplier d (P (t•v)) (Z (P (t•v))) p‖)
    (hAttr : ∀ t∈Ioo (0:ℝ) r,‖cycleMultiplier d (P (t•w)) (Z (P (t•w))) p‖<1) :
    ∃ A B : ℝ,A<B ∧ B<A+1 ∧ stripExp (0,A)∈F ∧ stripExp (0,B)∈F ∧
      (∀ α∈Ioo A B,stripExp (0,α)∉F) ∧
      let G := actualClosedParameterRay E A c₀∪actualClosedParameterRay E B c₀
      let U := connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      (∀ t∈Ioc (0:ℝ) (r/2),P (t•v)∈U) ∧
      (∀ t∈Ioc (0:ℝ) (r/2),P (t•w)∉U) := by
  let χ := fun x : ℂ × ℂ =>globalChi d hd x.1 x.2
  let φ := fun x : ℂ × ℂ =>globalPhi d hd x.1 x.2
  have C : GlobalChart d φ χ := globalChart d hd
  have hZP := hZ.comp hP hPmap
  obtain ⟨a,ha,b,hb,hab⟩ := hTwo
  have hFne : F.Nonempty := ⟨a,ha⟩
  have hLine := rayFan_line hd E hF hFne hRay
  let T := r/2
  have hT : 0<T := by dsimp [T]; positivity
  have hTr : T<r := by dsimp [T]; linarith
  have htB {a : ℂ} (ha : ‖a‖=1) {t : ℝ} (ht : t∈Ioo (0:ℝ) r) : t•a∈ball (0:ℂ) r := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg ht.1.le,ha,mul_one]
    exact ht.2
  have hTB := htB hv ⟨hT,hTr⟩
  have hTp := hPerZ _ (hPmap hTB)
  obtain ⟨u,hu,⟨m,hm,hper⟩,hland⟩ := repelling_periodic_ray_accessible hd hTp.1 C
    (attracting_mem_multibrotSet hd (hRep T ⟨hT,hTr⟩).1) hTp.periodic.2
    (hRep T ⟨hT,hTr⟩).2
  have hPtm : PeriodicPointOfPeriod d (P (T•v)) (Z (P (T•v))) m := by
    obtain ⟨z,hz,_,hL⟩ := periodic_ray_lands hd C
      (attracting_mem_multibrotSet hd (hRep T ⟨hT,hTr⟩).1) hu hm hper
    exact ⟨hm,(tendsto_nhds_unique hL hland) ▸ hz⟩
  have hdiv : p∣m := by
    rw [← hTp.2]
    exact (show IsPeriodicPt (criticalIter d (P (T•v))) m (Z (P (T•v))) from hPtm.2).minimalPeriod_dvd
  obtain ⟨k,hk⟩ := hdiv
  have hFix (c : ℂ) (hc : c∈ball c₀ R) : orbitPoint d c (Z c) m=Z c := by
    rw [hk]
    exact (show IsPeriodicPt (criticalIter d c) p (Z c) from (hPerZ _ hc).periodic.2).mul_const k
  obtain ⟨Y,hY,hYpoint⟩ := exists_continuous_periodic_landing_all_parameters hd C hu hm hper
  let A := Ioc (0:ℝ) T
  let : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioc
  have hA {t : ℝ} (ht : t∈A) : t∈Ioo (0:ℝ) r := ⟨ht.1,ht.2.trans_lt hTr⟩
  have hAmap : MapsTo (fun t : ℝ=>t•v) A (ball (0:ℂ) r) := fun t ht=>htB hv (hA ht)
  have hRA : Continuous (fun t : A=>P ((t:ℝ)•v)) :=
    continuousOn_iff_continuous_domRestrict.1 (hP.comp (continuous_id.smul continuous_const).continuousOn hAmap)
  have hZA : Continuous (fun t : A=>Z (P ((t:ℝ)•v))) :=
    continuousOn_iff_continuous_domRestrict.1 (hZP.comp (continuous_id.smul continuous_const).continuousOn hAmap)
  let PA : A→LandingDomain d φ u m := fun t=>⟨P ((t:ℝ)•v),
    mem_landingDomain_of_attracting hd (hRep _ (hA t.2)).1 φ u m⟩
  have hPA : Continuous PA := hRA.subtype_mk _
  let aT : A := ⟨T,hT,le_rfl⟩
  have hYT : Z (P (T•v))=Y (PA aT) := by
    have hRst : Tendsto (actualPeriodicRay d χ (P (T•v)) u m) (𝓝[>] 0) (𝓝 (Z (P (T•v)))) := by
      apply hland.congr'
      exact Eventually.of_forall fun t=>by rw [actualPeriodicRay,dite_eq_left (attracting_mem_multibrotSet hd (hRep T ⟨hT,hTr⟩).1)]
    exact tendsto_nhds_unique hRst (hYpoint (PA aT)).2.2
  have hTrackA : ∀ t : A,Z (P ((t:ℝ)•v))=Y (PA t) :=
    branch_agreement_of_preconnected hRA hZA (hY.comp hPA)
      (fun t=>hFix _ (hPmap (hAmap t.2))) (fun t=>(hYpoint (PA t)).1.2)
      (fun t h=>((PA t).2.2 ⟨_,(hYpoint (PA t)).1,h⟩)) aT hYT
  have hRepOff (t : ℝ) (ht : t∈A) : P (t•v)∉rayFan E c₀ F := by
    intro he
    have hM := attracting_mem_multibrotSet hd (hRep t (hA ht)).1
    have hc : P (t•v)=c₀ := by
      have hh : P (t•v)∈multibrotSet d∩rayFan E c₀ F := ⟨hM,he⟩
      rw [hLine.2] at hh; exact hh
    exact hPne _ (htB hv (hA ht)) (smul_ne_zero ht.1.ne' (by intro he; rw [he,norm_zero] at hv; norm_num at hv)) hc
  have hAttrOff (t : ℝ) (ht : t∈A) : P (t•w)∉rayFan E c₀ F := by
    intro he
    let cp := P (t•w)
    have hPp := hPerZ _ (hPmap (htB hw (hA ht)))
    have hM := attracting_mem_multibrotSet hd ⟨p,Z cp,hPp.periodic,hAttr t (hA ht)⟩
    have hc : cp=c₀ := by
      have hh : cp∈multibrotSet d∩rayFan E c₀ F := ⟨hM,he⟩
      rw [hLine.2] at hh; exact hh
    exact hPne _ (htB hw (hA ht)) (smul_ne_zero ht.1.ne' (by intro he; rw [he,norm_zero] at hw; norm_num at hw)) hc
  let B₀ := connectedComponentIn (rayFan E c₀ F)ᶜ (P (T•v))
  have hRepB (t : ℝ) (ht : t∈A) : P (t•v)∈B₀ := by
    have hC : IsPreconnected ((fun t : A=>P ((t:ℝ)•v)) '' univ) :=
      isPreconnected_univ.image _ hRA.continuousOn
    have hSub : (fun t : A=>P ((t:ℝ)•v)) '' univ ⊆ (rayFan E c₀ F)ᶜ := by
      rintro z ⟨s,_,rfl⟩; exact hRepOff _ s.2
    exact hC.subset_connectedComponentIn (show P (T•v)∈(fun t : A=>P ((t:ℝ)•v)) '' univ from ⟨aT,mem_univ _,rfl⟩)
      hSub ⟨⟨t,ht⟩,mem_univ _,rfl⟩
  obtain ⟨α,β,hαβ,hβ1,hαF,hβF,hNo,hB₀⟩ :=
    finite_ray_fan_component_sector hd E hF ⟨a,ha,b,hb,hab⟩ hRay (hRepOff T aT.2)
  let G := actualClosedParameterRay E α c₀∪actualClosedParameterRay E β c₀
  let V := connectedComponentIn Gᶜ (parameterStrip E (1,(α+β)/2))
  have hVeq : B₀=V := hB₀
  refine ⟨α,β,hαβ,hβ1,hαF,hβF,hNo,?_,?_⟩
  · intro t ht
    change P (t•v)∈V
    rw [← hVeq]; exact hRepB t ht
  intro t₀ ht₀ ht₀V
  change P (t₀•w)∈V at ht₀V
  have hAttrV (t : ℝ) (ht : t∈A) : P (t•w)∈V := by
    have hMap : MapsTo (fun t : ℝ=>t•w) A (ball (0:ℂ) r) := fun t ht=>htB hw (hA ht)
    have hC : Continuous (fun t : A=>P ((t:ℝ)•w)) := continuousOn_iff_continuous_domRestrict.1
      (hP.comp (continuous_id.smul continuous_const).continuousOn hMap)
    have hPr : IsPreconnected ((fun t : A=>P ((t:ℝ)•w)) '' univ) :=
      isPreconnected_univ.image _ hC.continuousOn
    have hSub : (fun t : A=>P ((t:ℝ)•w)) '' univ⊆(rayFan E c₀ F)ᶜ := by
      rintro z ⟨s,_,rfl⟩; exact hAttrOff _ s.2
    have h := hPr.subset_connectedComponentIn (show P (t₀•w)∈(fun t : A=>P ((t:ℝ)•w)) '' univ from ⟨⟨t₀,ht₀⟩,mem_univ _,rfl⟩) hSub
    rw [← hVeq] at ht₀V
    have he := connectedComponentIn_eq ht₀V
    have hh := h ⟨⟨t,ht⟩,mem_univ _,rfl⟩
    rw [← he] at hh
    rw [← hVeq]
    exact hh
  have hNear := eventually_landingDomain_outside_fan hd E hE hc₀ hu hm hper hAllRays hFne
  have hApproach := actual_sector_isPreconnectedApproachAt hd E hαβ hβ1
    (parameterStrip_lands hd E (hRay _ hαF).2.2) (parameterStrip_lands hd E (hRay _ hβF).2.2)
  have hNbh : ball c₀ R ∩ {c | c∉rayFan E c₀ F → c∈LandingDomain d φ u m}∈𝓝 c₀ :=
    inter_mem (ball_mem_nhds _ hR) hNear
  obtain ⟨O,hO,hSub,hConn⟩ := (isPreconnectedApproachAt_def.mp hApproach) _ hNbh
  let U := V∩O
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.1 hConn
  have hUsub : U⊆ball c₀ R := fun c hc=>(hSub hc.2).1
  have hUfan (c : U) : (c:ℂ)∉rayFan E c₀ F := connectedComponentIn_subset _ _ (hVeq.symm ▸ c.2.1)
  let PU : U→LandingDomain d φ u m := fun c=>⟨c,(hSub c.2.2).2 (hUfan c)⟩
  have hPU : Continuous PU := continuous_subtype_val.subtype_mk _
  have hZU : Continuous (fun c : U=>Z c) := continuousOn_iff_continuous_domRestrict.1 (hZ.mono hUsub)
  have hPnear : Tendsto P (𝓝 (0:ℂ)) (𝓝 c₀) := by
    rw [← hP0]; exact (hP.continuousAt (ball_mem_nhds _ hr)).tendsto
  have hvNear : Tendsto (fun t : ℝ=>P (t•v)) (𝓝[>] 0) (𝓝 c₀) := by
    have h : Tendsto (fun t : ℝ=>t•v) (𝓝[>] 0) (𝓝 (0:ℂ)) := by
      have hh : Continuous (fun t : ℝ=>t•v) := continuous_id.smul continuous_const
      simpa only [zero_smul] using (hh.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact hPnear.comp h
  have hwNear : Tendsto (fun t : ℝ=>P (t•w)) (𝓝[>] 0) (𝓝 c₀) := by
    have h : Tendsto (fun t : ℝ=>t•w) (𝓝[>] 0) (𝓝 (0:ℂ)) := by
      have hh : Continuous (fun t : ℝ=>t•w) := continuous_id.smul continuous_const
      simpa only [zero_smul] using (hh.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact hPnear.comp h
  have hRange : ∀ᶠ t : ℝ in 𝓝[>] 0,t∈Ioo (0:ℝ) T := by
    have hL : ∀ᶠ t : ℝ in 𝓝 0,t<T := Iio_mem_nhds hT
    filter_upwards [self_mem_nhdsWithin,hL.filter_mono nhdsWithin_le_nhds] with t ht ht'
    exact ⟨ht,ht'⟩
  obtain ⟨t,ht,hvO,hwO⟩ := (hRange.and ((hvNear.eventually hO).and (hwNear.eventually hO))).exists
  have htA : t∈A := ⟨ht.1,ht.2.le⟩
  have htR : t∈Ioo (0:ℝ) r := ⟨ht.1,ht.2.trans hTr⟩
  have hSv : P (t•v)∈V := hVeq ▸ hRepB t htA
  have hSw : P (t•w)∈V := hAttrV t htA
  let b : U := ⟨P (t•v),hSv,hvO⟩
  have hb : Z (b:ℂ)=Y (PU b) := hTrackA ⟨t,htA⟩
  have hTrackU : ∀ c : U,Z c=Y (PU c) :=
    branch_agreement_of_preconnected continuous_subtype_val hZU (hY.comp hPU)
      (fun c=>hFix _ (hUsub c.2)) (fun c=>(hYpoint (PU c)).1.2)
      (fun c he=>(PU c).2.2 ⟨_,(hYpoint (PU c)).1,he⟩) b hb
  let z : U := ⟨P (t•w),hSw,hwO⟩
  have hRep' := (hYpoint (PU z)).2.1
  have he : Z (z:ℂ)=Y (PU z) := hTrackU z
  rw [← he] at hRep'
  change 1<‖cycleMultiplier d (P (t•w)) (Z (P (t•w))) m‖ at hRep'
  rw [hk,cycleMultiplier_multiple (hPerZ _ (hPmap (htB hw htR))).periodic,norm_pow] at hRep'
  exact (not_lt_of_ge (pow_le_one₀ (norm_nonneg _) (hAttr t htR).le)) hRep'

end GeneralMultibrot.UnramifiedFanSeparation

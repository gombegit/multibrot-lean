/- Unramified actual periodic-point switch forces at least two periodic
parameter rays, not merely one. This is a slit-neighborhood monodromy
argument without local connectivity of the parameter set. -/
module
public import GeneralMultibrot.SingleRayApproach
public import GeneralMultibrot.PeriodicParameterConverse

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
open GeneralMultibrot.SingleRayApproach

namespace GeneralMultibrot.UnramifiedRaySwitch
set_option maxHeartbeats 1000000

def PeriodicLanded {d : ℕ} (E : ExteriorData d) (c : ℂ) (u : ℂ) : Prop :=
  ‖u‖=1 ∧ (∃ m : ℕ,0<m ∧ u^(d^m)=u) ∧ Tendsto (rayPt E u) (𝓝[>] 0) (𝓝 c)

/-- If a is the only periodic ray landing at c₀, every actual
periodic landing domain contains a full small slit neighborhood
outside that single closed ray. -/
theorem eventually_landingDomain_of_unique_ray {d : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {c₀ a u : ℂ} (hc₀ : c₀∈multibrotSet d) (hu : ‖u‖=1)
    {m : ℕ} (hm : 0<m) (hper : u^(d^m)=u)
    (hUnique : ∀ v,PeriodicLanded E c₀ v→v=a) :
    ∀ᶠ c in 𝓝 c₀,c∉closedRay E a c₀→
      c∈LandingDomain d (fun p=>globalPhi d hd p.1 p.2) u m := by
  have hPhase (i : Fin m) : ∀ᶠ c in 𝓝 c₀,
      c∉closedRay E a c₀→c∉phaseParameters d
        (fun p=>globalPhi d hd p.1 p.2) (u^(d^i.val)) := by
    have hui : ‖u^(d^i.val)‖=1 := by rw [norm_pow,hu,one_pow]
    have hpi : (u^(d^i.val))^(d^m)=u^(d^i.val) := by
      rw [← pow_mul,mul_comm,pow_mul,hper]
    obtain ⟨c,hc,_,hland⟩ := actual_periodic_parameter_ray_lands hd E hE hui hm hpi
    by_cases he : c=c₀
    · have ha : u^(d^i.val)=a := hUnique _ ⟨hui,⟨m,hm,hpi⟩,he ▸ hland⟩
      refine Eventually.of_forall fun w hw hp=>hw (Or.inr ?_)
      rw [← ha,← phaseParameters_eq_ray hd E hE hui]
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
  have hAll : ∀ᶠ c in 𝓝 c₀,∀ i : Fin m,c∉closedRay E a c₀→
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
    exact hcut (Or.inl he)

/-- Actual unramified algebraic branch switches cannot take place
across one slit. Two distinct periodic parameter rays must land.
The actual repelling/attracting directions lie inside M_d. -/
theorem two_periodic_parameter_rays_of_unramified_switch {d p : ℕ} (hd : 2≤d)
    {c₀ : ℂ} (hc₀ : c₀∈multibrotSet d) (E : ExteriorData d)
    (hE : ∀ c,E.chart c=parameterPhi d hd c)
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
    ∃ a b : ℂ,a≠b ∧ PeriodicLanded E c₀ a ∧ PeriodicLanded E c₀ b := by
  let χ := fun x : ℂ × ℂ =>globalChi d hd x.1 x.2
  let φ := fun x : ℂ × ℂ =>globalPhi d hd x.1 x.2
  have C : GlobalChart d φ χ := globalChart d hd
  have hZP := hZ.comp hP hPmap
  obtain ⟨a,ha⟩ := periodic_parameter_ray_of_branch_switch hd hc₀ E hE hr hP0 hP hZP hPne
    (fun s hs=>hPerZ _ (hPmap hs)) hv hw hRep hAttr
  have haL : PeriodicLanded E c₀ a := ha
  by_contra hNo
  have hUnique (x : ℂ) (hx : PeriodicLanded E c₀ x) : x=a := by
    by_contra hne
    exact hNo ⟨x,a,hne,hx,haL⟩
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
  have hNear := eventually_landingDomain_of_unique_ray hd E hE hc₀ hu hm hper hUnique
  let S := (closedRay E a c₀)ᶜ
  have hApproach := single_parameter_ray_approach hd E ha.1 ha.2.2
  have hNbh : ball c₀ R ∩ {c | c∉closedRay E a c₀ → c∈LandingDomain d φ u m}∈𝓝 c₀ :=
    inter_mem (ball_mem_nhds _ hR) hNear
  obtain ⟨O,hO,hSub,hConn⟩ := (isPreconnectedApproachAt_def.mp hApproach) _ hNbh
  let U := S∩O
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.1 hConn
  have hUsub : U⊆ball c₀ R := fun c hc=>(hSub hc.2).1
  let PU : U→LandingDomain d φ u m := fun c=>⟨c,(hSub c.2.2).2 c.2.1⟩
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
  have hSv : P (t•v)∈S := by
    intro hcut
    have hM := attracting_mem_multibrotSet hd (hRep t htR).1
    have he : P (t•v)∈({c₀}:Set ℂ) := by
      rw [← closedRay_inter_multibrot hd E ha.1 ha.2.2]
      exact ⟨hM,hcut⟩
    exact hPne _ (htB hv htR) (smul_ne_zero ht.1.ne' (by intro h; rw [h,norm_zero] at hv; norm_num at hv)) he
  have hSw : P (t•w)∈S := by
    intro hcut
    let cp := P (t•w)
    have hPp := hPerZ _ (hPmap (htB hw htR))
    have hM := attracting_mem_multibrotSet hd ⟨p,Z cp,hPp.periodic,hAttr t htR⟩
    have he : cp∈({c₀}:Set ℂ) := by
      rw [← closedRay_inter_multibrot hd E ha.1 ha.2.2]
      exact ⟨hM,hcut⟩
    exact hPne _ (htB hw htR) (smul_ne_zero ht.1.ne' (by intro h; rw [h,norm_zero] at hw; norm_num at hw)) he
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

end GeneralMultibrot.UnramifiedRaySwitch

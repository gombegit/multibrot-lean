/-
Actual parabolic parameter-ray existence from the repelling/attracting
branch switch, not from an assumed global parameter portrait census.
-/
module
public import GeneralMultibrot.PeriodicLandingMonodromy
public import GeneralMultibrot.ActualSatelliteExistence

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.PeriodicLandingMonodromy GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.RepellingAccessibility GeneralMultibrot.RationalRayLanding

namespace GeneralMultibrot.PeriodicParameterConverse
set_option maxHeartbeats 1000000

theorem mem_landingDomain_of_attracting {d : ℕ} (hd : 2≤d) {c : ℂ}
    (ha : HasAttractingCycle d c) (φ : ℂ × ℂ→ℂ) (u : ℂ) (m : ℕ) :
    c∈LandingDomain d φ u m := by
  refine ⟨?_,?_⟩
  · intro i hi
    exact hi.1 (attracting_mem_multibrotSet hd ha)
  · rintro ⟨z,hz,hμ⟩
    exact attracting_excludes_neutral hd ha ⟨m,z,hz,by rw [hμ,norm_one]⟩

/-- One branch of actual exact-period points that changes from repelling
to attracting inside a local complex parameter graph forces a periodic
parameter ray to land at the central parameter. -/
theorem periodic_parameter_ray_of_branch_switch {d p : ℕ} (hd : 2≤d)
    {c₀ : ℂ} (hc₀ : c₀∈multibrotSet d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {P Z : ℂ→ℂ} {r : ℝ} (hr : 0<r)
    (hP0 : P 0=c₀) (hP : ContinuousOn P (ball 0 r)) (hZ : ContinuousOn Z (ball 0 r))
    (hPne : ∀ s∈ball (0:ℂ) r,s≠0→P s≠c₀)
    (hPeriod : ∀ s∈ball (0:ℂ) r,ExactPeriodicPoint d (P s) (Z s) p)
    {v w : ℂ} (hv : ‖v‖=1) (hw : ‖w‖=1)
    (hRep : ∀ t∈Ioo (0:ℝ) r,HasAttractingCycle d (P (t•v)) ∧
      1<‖cycleMultiplier d (P (t•v)) (Z (t•v)) p‖)
    (hAttr : ∀ t∈Ioo (0:ℝ) r,‖cycleMultiplier d (P (t•w)) (Z (t•w)) p‖<1) :
    ∃ a : ℂ,‖a‖=1 ∧ (∃ m : ℕ,0<m ∧ a^(d^m)=a) ∧
      Tendsto (ParameterRaysCore.rayPt E a) (𝓝[>] 0) (𝓝 c₀) := by
  let χ := fun x : ℂ × ℂ=>globalChi d hd x.1 x.2
  let φ := fun x : ℂ × ℂ=>globalPhi d hd x.1 x.2
  have C : GlobalChart d φ χ := globalChart d hd
  let T := r/2
  have hT : 0<T := by dsimp [T];positivity
  have hTr : T<r := by dsimp [T];linarith
  have htB {a : ℂ} (ha : ‖a‖=1) {t : ℝ} (ht : t∈Ioo (0:ℝ) r) : t•a∈ball (0:ℂ) r := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg ht.1.le,ha,mul_one]
    exact ht.2
  have hTB := htB hv ⟨hT,hTr⟩
  have hTp := hPeriod _ hTB
  obtain ⟨u,hu,⟨m,hm,hper⟩,hland⟩ := repelling_periodic_ray_accessible hd hTp.1 C
    (attracting_mem_multibrotSet hd (hRep T ⟨hT,hTr⟩).1) hTp.periodic.2
    (hRep T ⟨hT,hTr⟩).2
  have hPtm : PeriodicPointOfPeriod d (P (T•v)) (Z (T•v)) m := by
    obtain ⟨l,hl,_,hL⟩ := periodic_ray_lands hd C
      (attracting_mem_multibrotSet hd (hRep T ⟨hT,hTr⟩).1) hu hm hper
    have he := tendsto_nhds_unique hL hland
    exact ⟨hm,he ▸ hl⟩
  have hdiv : p∣m := by
    rw [← hTp.2]
    exact (show IsPeriodicPt (criticalIter d (P (T•v))) m (Z (T•v)) from hPtm.2).minimalPeriod_dvd
  obtain ⟨k,hk⟩ := hdiv
  have hFix (s : ℂ) (hs : s∈ball (0:ℂ) r) : orbitPoint d (P s) (Z s) m=Z s := by
    rw [hk]
    exact (show IsPeriodicPt (criticalIter d (P s)) p (Z s) from (hPeriod s hs).periodic.2).mul_const k
  obtain ⟨Y,hY,hYpoint⟩ := exists_continuous_periodic_landing_all_parameters hd C hu hm hper
  let A := Ioc (0:ℝ) T
  let : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioc
  have hA {t : ℝ} (ht : t∈A) : t∈Ioo (0:ℝ) r := ⟨ht.1,ht.2.trans_lt hTr⟩
  have hAmap : MapsTo (fun t : ℝ=>t•v) A (ball (0:ℂ) r) := fun t ht=>htB hv (hA ht)
  have hRA : Continuous (fun t : A=>P ((t:ℝ)•v)) := by
    have h := hP.comp (continuous_id.smul continuous_const).continuousOn hAmap
    exact continuousOn_iff_continuous_domRestrict.1 h
  have hZA : Continuous (fun t : A=>Z ((t:ℝ)•v)) := by
    have h := hZ.comp (continuous_id.smul continuous_const).continuousOn hAmap
    exact continuousOn_iff_continuous_domRestrict.1 h
  let PA : A→LandingDomain d φ u m := fun t=>⟨P ((t:ℝ)•v),
    mem_landingDomain_of_attracting hd (hRep _ (hA t.2)).1 φ u m⟩
  have hPA : Continuous PA := hRA.subtype_mk _
  let aT : A := ⟨T,hT,le_rfl⟩
  have hYT : Z (T•v)=Y (PA aT) := by
    have hR : Tendsto (actualPeriodicRay d χ (P (T•v)) u m) (𝓝[>] 0) (𝓝 (Z (T•v))) := by
      apply hland.congr'
      exact Eventually.of_forall fun t=>by rw [actualPeriodicRay,dite_eq_left (attracting_mem_multibrotSet hd (hRep T ⟨hT,hTr⟩).1)]
    exact tendsto_nhds_unique hR (hYpoint (PA aT)).2.2
  have hTrackA : ∀ t : A,Z ((t:ℝ)•v)=Y (PA t) :=
    branch_agreement_of_preconnected hRA hZA (hY.comp hPA)
      (fun t=>hFix _ (hAmap t.2)) (fun t=>(hYpoint (PA t)).1.2)
      (fun t h=>((PA t).2.2 ⟨_,(hYpoint (PA t)).1,h⟩)) aT hYT
  by_contra hNo
  have hNo' : ¬∃ i : ℕ,Tendsto (ParameterRaysCore.rayPt E (u^(d^i))) (𝓝[>] 0) (𝓝 c₀) := by
    rintro ⟨i,hi⟩
    have he : (u^(d^i))^(d^m)=u^(d^i) := by rw [← pow_mul,mul_comm,pow_mul,hper]
    apply hNo
    exact ⟨u^(d^i),by rw [norm_pow,hu,one_pow],⟨m,hm,he⟩,hi⟩
  have hDomain := eventually_landingDomain_of_no_ray hd E hE hc₀ hu hm hper hNo'
  have hNear : ∀ᶠ s : ℂ in 𝓝 0,(s≠0→P s∈LandingDomain d φ u m) := by
    have hPnear : Tendsto P (𝓝 0) (𝓝 c₀) := by
      rw [← hP0]
      exact (hP.continuousAt (ball_mem_nhds _ hr)).tendsto
    have hDomNear := eventually_nhdsWithin_iff.1 hDomain
    have hBall : ∀ᶠ s : ℂ in 𝓝 0,s∈ball (0:ℂ) r := ball_mem_nhds _ hr
    filter_upwards [hPnear.eventually hDomNear,hBall] with s hs hsb hne
    exact hs (hPne s hsb hne)
  obtain ⟨δ,hδ,hδall⟩ := Metric.eventually_nhds_iff_ball.1 hNear
  let ρ := min δ T
  have hρ : 0<ρ := lt_min hδ hT
  have hρr : ρ<r := (min_le_right _ _).trans_lt hTr
  let U := ball (0:ℂ) ρ \ {(0:ℂ)}
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_punctured_ball _ hρ)
  have hUsub : U⊆ball (0:ℂ) r := fun s hs=>(ball_subset_ball hρr.le) hs.1
  let PU : U→LandingDomain d φ u m := fun s=>⟨P s,hδall s
    ((ball_subset_ball (min_le_left _ _)) s.2.1) s.2.2⟩
  have hPU₀ : Continuous (fun s : U=>P s) := continuousOn_iff_continuous_domRestrict.1 (hP.mono hUsub)
  have hPU : Continuous PU := hPU₀.subtype_mk _
  have hZU : Continuous (fun s : U=>Z s) := continuousOn_iff_continuous_domRestrict.1 (hZ.mono hUsub)
  let t := ρ/2
  have ht : 0<t := by dsimp [t];positivity
  have htρ : t<ρ := by dsimp [t];linarith
  have htA : t∈A := ⟨ht,htρ.le.trans (min_le_right _ _)⟩
  have htR : t∈Ioo (0:ℝ) r := ⟨ht,htρ.trans hρr⟩
  have htU (a : ℂ) (ha : ‖a‖=1) : t•a∈U := by
    refine ⟨?_,?_⟩
    · rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg ht.le,ha,mul_one];exact htρ
    · exact smul_ne_zero ht.ne' (by intro h;rw [h,norm_zero] at ha;norm_num at ha)
  let b : U := ⟨t•v,htU v hv⟩
  have hb : Z (b:ℂ)=Y (PU b) := hTrackA ⟨t,htA⟩
  have hTrackU : ∀ s : U,Z s=Y (PU s) :=
    branch_agreement_of_preconnected hPU₀ hZU (hY.comp hPU)
      (fun s=>hFix _ (hUsub s.2)) (fun s=>(hYpoint (PU s)).1.2)
      (fun s h=>(PU s).2.2 ⟨_,(hYpoint (PU s)).1,h⟩) b hb
  let a : U := ⟨t•w,htU w hw⟩
  have hAtt := hAttr t htR
  have hRep' := (hYpoint (PU a)).2.1
  have he := hTrackU a
  change Z (t•w)=Y (PU a) at he
  rw [← he] at hRep'
  change 1<‖cycleMultiplier d (P (t•w)) (Z (t•w)) m‖ at hRep'
  rw [hk,cycleMultiplier_multiple (hPeriod _ (htB hw htR)).periodic,norm_pow] at hRep'
  exact (not_lt_of_ge (pow_le_one₀ (norm_nonneg _) hAtt.le)) hRep'

end GeneralMultibrot.PeriodicParameterConverse

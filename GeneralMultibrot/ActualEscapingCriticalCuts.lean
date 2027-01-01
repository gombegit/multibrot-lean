/-
Actual critical rays of an escaping unicritical polynomial: every
d-th inverse phase of the true parameter angle lands at 0 at height G(0).
Their completed curves are simple physical arcs.
-/
module
public import GeneralMultibrot.ActualEscapingShiftedRayModel
public import GeneralMultibrot.ActualEscapingRayStep
public import GeneralMultibrot.ActualOrbitPortraitUnlink
public import GeneralMultibrot.ActualDynamicalSectorSeparation

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualEscapingShiftedRayModel
open GeneralMultibrot.ActualShiftedRayModel GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.ActualEscapingRayStep
open GeneralMultibrot.PeriodicParameterExclusion GeneralMultibrot.RayPullbackLanding
open GeneralMultibrot.PrimitiveExteriorSeparation GeneralMultibrot.PlanarTopologyFacts

namespace GeneralMultibrot.ActualEscapingCriticalCuts
set_option maxHeartbeats 1500000

noncomputable def completedCriticalRay {d : ℕ} (hd : 2≤d) (c : ℂ) (a : ℝ) (t : ℝ) : ℂ :=
  extendLanding (fun t=>shiftedRay hd c (greenPotential d c 0) a t) 0 t

noncomputable def criticalCutRay {d : ℕ} (hd : 2≤d) (c : ℂ) (a : ℝ) : Set ℂ :=
  completedCriticalRay hd c a '' Ici 0

theorem critical_ray_lands_zero {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∉multibrotSet d) {a : ℝ}
    (hPhase : c∈phaseParameters d (fun p=>globalPhi d hd p.1 p.2) ((phaseAngle a)^d)) :
    Tendsto (fun t=>shiftedRay hd c (greenPotential d c 0) a t) (𝓝[>] 0) (𝓝 0) := by
  let C := globalChart d hd
  let u := phaseAngle a
  let H := greenPotential d c 0
  let r := fun t=>shiftedRay hd c H a t
  have hH : 0<H := greenPotential_pos_of_not_mem hd hc
  have hdR : 1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
  have hdH : H<(d:ℝ)*H := lt_mul_of_one_lt_left hH hdR
  have hu : ‖u‖=1 := norm_phaseAngle a
  have hu' : ‖u^d‖=1 := by rw [norm_pow,hu,one_pow]
  have hr (t : ℝ) (ht : 0<t) :
      r t=rayPt (fun p=>globalChi d hd p.1 p.2) c u (H+t) := physicalStrip_eq_angle_ray hd c a (H+t)
  have hrC : ContinuousOn r (Ioi 0) :=
    (continuousOn_physicalStrip_any hd c).comp (by fun_prop : Continuous (fun t : ℝ=>(H+t,a))).continuousOn
      (by intro t ht;change 0<t at ht;change H<H+t;linarith)
  have hEq : c=rayPt (fun p=>globalChi d hd p.1 p.2) c (u^d) ((d:ℝ)*H) :=
    phase_parameter_on_ray hd C hu' hPhase
  have hmap (t : ℝ) (ht : 0<t) :
      (r t)^d+c=rayPt (fun p=>globalChi d hd p.1 p.2) c (u^d) ((d:ℝ)*(H+t)) := by
    rw [← show criticalIter d c (r t)=(r t)^d+c from rfl,hr t ht]
    exact map_ray_any hd C hu (show H<H+t by linarith)
  have hScale : Tendsto (fun t : ℝ=>(d:ℝ)*(H+t)) (𝓝[>] 0) (𝓝 ((d:ℝ)*H)) := by
    have hCont : Continuous (fun t : ℝ=>(d:ℝ)*(H+t)) := by fun_prop
    simpa using hCont.continuousAt.tendsto.mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  have hTarget : Tendsto (fun t=>rayPt (fun p=>globalChi d hd p.1 p.2) c (u^d) ((d:ℝ)*(H+t)))
      (𝓝[>] 0) (𝓝 c) := by
    have h := (continuousOn_ray_any C hu').continuousAt (Ioi_mem_nhds hdH)
    have hh := h.tendsto.comp hScale
    rw [← hEq] at hh
    exact hh
  have hPow : Tendsto (fun t=>r t^d) (𝓝[>] 0) (𝓝 0) := by
    have h := hTarget.sub_const c
    rw [sub_self] at h
    apply h.congr'
    filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0,0<t from self_mem_nhdsWithin] with t ht
    rw [← hmap t ht,add_sub_cancel_right]
  obtain ⟨b,hb,hlim⟩ := exists_landing_of_power_landing (by omega : 0<d) hrC hPow
  have hb0 : b=0 := by_contra (fun h=>pow_ne_zero _ h hb)
  simpa [hb0] using hlim

theorem completedCriticalRay_continuous {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∉multibrotSet d) {a : ℝ}
    (hPhase : c∈phaseParameters d (fun p=>globalPhi d hd p.1 p.2) ((phaseAngle a)^d)) :
    Continuous (completedCriticalRay hd c a) := by
  apply continuous_extendLanding _ (critical_ray_lands_zero hd hc hPhase)
  exact (continuousOn_physicalStrip_any hd c).comp
    (by fun_prop : Continuous (fun t : ℝ=>(greenPotential d c 0+t,a))).continuousOn
    (by intro t ht;change 0<t at ht;change greenPotential d c 0<greenPotential d c 0+t;linarith)

theorem completedCriticalRay_green {d : ℕ} (hd : 2≤d) (c : ℂ) (a t : ℝ)
    (ht : 0≤t) :
    greenPotential d c (completedCriticalRay hd c a t)=greenPotential d c 0+t := by
  rcases ht.eq_or_lt with h|h
  · subst t;simp [completedCriticalRay,extendLanding]
  · rw [completedCriticalRay,extendLanding,ite_eq_left h,shiftedRay,
      physicalStrip_green_any hd c (show greenPotential d c 0<greenPotential d c 0+t by linarith)]

/-- Two true critical phase rays cut the actual plane: no preconnected
set avoiding their full completed curves can connect opposite angular
side samples at heights above the critical potential. -/
theorem critical_pair_separates_angular_sides {d : ℕ} (hd : 2≤d)
    {c : ℂ} (hc : c∉multibrotSet d) {A B α β s t : ℝ}
    (hA : c∈phaseParameters d (fun p=>globalPhi d hd p.1 p.2) ((phaseAngle A)^d))
    (hB : c∈phaseParameters d (fun p=>globalPhi d hd p.1 p.2) ((phaseAngle B)^d))
    (hAB : A<B) (hB1 : B<A+1)
    (hα : α∈Ioo A B) (hβ : β∈Ioo B (A+1)) (hs : 0<s) (ht : 0<t)
    {S : Set ℂ} (hSp : IsPreconnected S)
    (hSα : shiftedRay hd c (greenPotential d c 0) α s∈S)
    (hSβ : shiftedRay hd c (greenPotential d c 0) β t∈S)
    (hOff : S⊆(criticalCutRay hd c A∪criticalCutRay hd c B)ᶜ) : False := by
  let δ := min s t/2
  have hδ : 0<δ := half_pos (lt_min hs ht)
  have hδs : δ<s := (half_lt_self (lt_min hs ht)).trans_le (min_le_left _ _)
  have hδt : δ<t := (half_lt_self (lt_min hs ht)).trans_le (min_le_right _ _)
  let H := greenPotential d c 0
  let r := shiftedRay hd c (H+δ)
  let TA := completedCriticalRay hd c A '' Icc 0 δ
  let TB := completedCriticalRay hd c B '' Icc 0 δ
  let C := TA∪TB
  have hAc := completedCriticalRay_continuous hd hc hA
  have hBc := completedCriticalRay_continuous hd hc hB
  have hAg := completedCriticalRay_green hd c A
  have hBg := completedCriticalRay_green hd c B
  have hAcpt : IsCompact TA := isCompact_Icc.image hAc
  have hBcpt : IsCompact TB := isCompact_Icc.image hBc
  have hAcon : IsPreconnected TA := isPreconnected_Icc.image _ hAc.continuousOn
  have hBcon : IsPreconnected TB := isPreconnected_Icc.image _ hBc.continuousOn
  have hAinj : InjOn (completedCriticalRay hd c A) (Icc 0 δ) := by
    intro x hx y hy he
    have he' := congrArg (greenPotential d c) he
    rw [hAg x hx.1,hAg y hy.1] at he'
    linarith
  have hBinj : InjOn (completedCriticalRay hd c B) (Icc 0 δ) := by
    intro x hx y hy he
    have he' := congrArg (greenPotential d c) he
    rw [hBg x hx.1,hBg y hy.1] at he'
    linarith
  have hAf : IsPreconnected TAᶜ := simple_arc_full _ _ _ hδ.le hAc.continuousOn hAinj
  have hBf : IsPreconnected TBᶜ := simple_arc_full _ _ _ hδ.le hBc.continuousOn hBinj
  have hqA : 0∈TA := ⟨0,⟨le_rfl,hδ.le⟩,by simp [completedCriticalRay,extendLanding]⟩
  have hqB : 0∈TB := ⟨0,⟨le_rfl,hδ.le⟩,by simp [completedCriticalRay,extendLanding]⟩
  have hTouch : TA∩TB⊆{(0:ℂ)} := by
    rintro z ⟨⟨u,hu,rfl⟩,⟨v,hv,he⟩⟩
    have heG := congrArg (greenPotential d c) he
    rw [hAg u hu.1,hBg v hv.1] at heG
    have hvu : v=u := by linarith
    subst v
    rcases hu.1.eq_or_lt with h|h
    · subst u;simp [completedCriticalRay,extendLanding]
    · rw [completedCriticalRay,extendLanding,ite_eq_left h,completedCriticalRay,extendLanding,
        ite_eq_left h,shiftedRay,shiftedRay] at he
      obtain ⟨_,j,hj⟩ := (physicalStrip_fibers_any hd c
        (q:=(H+u,B)) (q':=(H+u,A)) (by dsimp [H];linarith) (by dsimp [H];linarith)).1 he
      exact (no_integer_turn hAB hB1 (-j) (by push_cast;linarith)).elim
  have hCcpt : IsCompact C := hAcpt.union hBcpt
  have hCcon : IsPreconnected C := hAcon.union 0 hqA hqB hBcon
  have hCf : IsPreconnected Cᶜ := full_union_single_point janiszewski_first hAcpt hBcpt hAf hBf hTouch
  have hCT : C⊆greenSublevel d c (H+δ) := by
    rintro _ (⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)
    · change greenPotential d c (completedCriticalRay hd c A u)≤H+δ
      rw [hAg u hu.1];dsimp [H];linarith [hu.2]
    · change greenPotential d c (completedCriticalRay hd c B u)≤H+δ
      rw [hBg u hu.1];dsimp [H];linarith [hu.2]
  have hrA : r A 0∈C := Or.inl ⟨δ,⟨hδ.le,le_rfl⟩,by simp [r,shiftedRay,completedCriticalRay,extendLanding,hδ,H]⟩
  have hrB : r B 0∈C := Or.inr ⟨δ,⟨hδ.le,le_rfl⟩,by simp [r,shiftedRay,completedCriticalRay,extendLanding,hδ,H]⟩
  have hCsub : C⊆criticalCutRay hd c A∪criticalCutRay hd c B := by
    rintro _ (⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)
    · exact Or.inl ⟨u,hu.1,rfl⟩
    · exact Or.inr ⟨u,hu.1,rfl⟩
  have hRsub (a : ℝ) : fullRay r a⊆criticalCutRay hd c a := by
    rintro _ ⟨u,hu,rfl⟩
    change 0≤u at hu
    have hpos : 0<δ+u := by linarith
    refine ⟨δ+u,hpos.le,?_⟩
    simp only [r,shiftedRay,completedCriticalRay,extendLanding,ite_eq_left hpos,H]
    rw [add_assoc]
  have hOff' : S⊆(C∪(fullRay r A∪fullRay r B))ᶜ := by
    intro z hz hz'
    apply hOff hz
    rcases hz' with h|h|h
    · exact hCsub h
    · exact Or.inl (hRsub A h)
    · exact Or.inr (hRsub B h)
  have hAS : r α (s-δ)∈S := by
    change physicalStrip hd c (H+δ+(s-δ),α)∈S
    rw [show H+δ+(s-δ)=H+s from by ring]
    exact hSα
  have hBS : r β (t-δ)∈S := by
    change physicalStrip hd c (H+δ+(t-δ),β)∈S
    rw [show H+δ+(t-δ)=H+t from by ring]
    exact hSβ
  exact (actual_shifted_rayModel_any hd c (show greenPotential d c 0<H+δ by dsimp [H];linarith)).separate_angular_sides
    janiszewski_second janiszewski_first simple_arc_full hCcpt hCcon hCf hCT hrA hrB hAB hB1 hα hβ
    (sub_pos.mpr hδs) (sub_pos.mpr hδt) hSp hAS hBS hOff'

end GeneralMultibrot.ActualEscapingCriticalCuts

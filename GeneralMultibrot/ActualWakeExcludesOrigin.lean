/-
True origin parameter has pure power dynamics with normalized identity
Böttcher chart. Distinct actual rays never co-land there, and no positive
return has multiplier 1. Consequently the actual characteristic wake
found above is the component not containing the origin.
-/
module
public import GeneralMultibrot.ActualCharacteristicParameterWakeGeneral
public import GeneralMultibrot.ActualParameterBoettcher

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.BoettcherNearInfinity GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRepellingColandingLocus GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualCharacteristicParameterWakeGeneral
open GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualParameterSectorSeparation

namespace GeneralMultibrot.ActualWakeExcludesOrigin
set_option maxHeartbeats 1500000

theorem greenPotential_zero_parameter {d : ℕ} (hd : 2≤d) (z : ℂ) :
    greenPotential d 0 z=logPlus z := by
  have h := greenPotential_error d hd 0 z
  rw [norm_zero,add_zero,Real.log_one] at h
  exact (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h (abs_nonneg _)))).symm

theorem boettcherPhi_zero_parameter (d : ℕ) (z : ℂ) : boettcherPhi d 0 z=z := by
  simp [boettcherPhi,boettcherLog,boettcherTerm,correction]

theorem zero_parameter_domain {d : ℕ} (hd : 2≤d) :
    {z : ℂ | greenPotential d 0 0<greenPotential d 0 z} = roundExterior := by
  ext z
  change greenPotential d 0 0<greenPotential d 0 z ↔ 1<‖z‖
  rw [greenPotential_zero_of_mem hd (zero_mem_multibrotSet d),greenPotential_zero_parameter hd,logPlus]
  have hp : 0<max 1 ‖z‖ := zero_lt_one.trans_le (le_max_left _ _)
  rw [Real.log_pos_iff hp.le]
  simp

theorem roundExterior_preconnected : IsPreconnected roundExterior := by
  have he : roundExterior=stripExp '' (Ioi (0:ℝ) ×ˢ (univ:Set ℝ)) := by
    ext w
    constructor
    · intro hw
      have hwn : 0<‖w‖ := zero_lt_one.trans hw
      obtain ⟨v,hv,he⟩ := stripExp_onto (norm_pos_iff.1 hwn)
      refine ⟨v,⟨?_,mem_univ _⟩,he⟩
      rw [hv]
      exact Real.log_pos hw
    · rintro ⟨v,hv,rfl⟩
      change 1<‖stripExp v‖
      rw [stripExp_norm]
      exact Real.one_lt_exp_iff.2 hv.1
  rw [he]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image _ continuous_stripExp.continuousOn

theorem zero_parameter_iterate {d : ℕ} (z : ℂ) (n : ℕ) :
    orbitPoint d 0 z n=z^(d^n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [orbitPoint_succ,ih,add_zero,pow_succ,pow_mul]

theorem globalPhi_zero_parameter {d : ℕ} (hd : 2≤d) {z : ℂ} (hz : 1<‖z‖) :
    globalPhi d hd 0 z=z := by
  obtain ⟨S,hS,hHigh⟩ := exists_high_agreement d hd 0
  let A := Ici (1:ℝ)
  let w : ℝ→ℂ := fun t=>(t:ℂ)*z
  have hz0 : 0<‖z‖ := zero_lt_one.trans hz
  have hwNorm (t : ℝ) (ht : t∈A) : ‖w t‖=t*‖z‖ := by
    dsimp [w];rw [norm_mul,norm_real,Real.norm_of_nonneg (zero_le_one.trans ht)]
  have hwR (t : ℝ) (ht : t∈A) : 1<‖w t‖ := by
    rw [hwNorm t ht]
    exact hz.trans_le (le_mul_of_one_le_left hz0.le ht)
  have hDom (t : ℝ) (ht : t∈A) : (0,w t)∈dynamicalDomain d := by
    change greenPotential d 0 0<greenPotential d 0 (w t)
    rw [greenPotential_zero_of_mem hd (zero_mem_multibrotSet d),greenPotential_zero_parameter hd,logPlus,
      max_eq_right (hwR t ht).le]
    exact Real.log_pos (hwR t ht)
  have hzG : 0<greenPotential d 0 z := by
    rw [greenPotential_zero_parameter hd,logPlus,max_eq_right hz.le]
    exact Real.log_pos hz
  have hwG (t : ℝ) (ht : t∈A) : greenPotential d 0 z≤greenPotential d 0 (w t) := by
    rw [greenPotential_zero_parameter hd,greenPotential_zero_parameter hd,logPlus,logPlus,
      max_eq_right hz.le,max_eq_right (hwR t ht).le,hwNorm t ht]
    exact Real.log_le_log hz0 (le_mul_of_one_le_left hz0.le ht)
  have hd1 : 1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hd1).eventually_gt_atTop
    (S/greenPotential d 0 z)).exists
  have hn' := (div_lt_iff₀ hzG).1 hn
  have hHighIter (t : ℝ) (ht : t∈A) :
      S<greenPotential d 0 ((criticalIter d 0)^[n] (w t)) := by
    rw [greenPotential_iterate d hd]
    exact hn'.trans_le (mul_le_mul_of_nonneg_left (hwG t ht) (by positivity))
  have hpow (t : ℝ) (ht : t∈A) : globalPhi d hd 0 (w t)^(d^n)=(w t)^(d^n) := by
    rw [← globalPhi_iterate d hd (hDom t ht) n,hHigh _ (hHighIter t ht),boettcherPhi_zero_parameter]
    exact zero_parameter_iterate (w t) n
  let T := Real.exp (S+1)
  have hT : T∈A := Real.one_le_exp_iff.2 (by linarith)
  have hTgreen : S<greenPotential d 0 (w T) := by
    rw [greenPotential_zero_parameter hd,logPlus,max_eq_right (hwR T hT).le,hwNorm T hT]
    change S<Real.log (Real.exp (S+1)*‖z‖)
    rw [Real.log_mul (Real.exp_pos _).ne' hz0.ne',Real.log_exp]
    linarith [Real.log_pos hz]
  have hF : ContinuousOn (fun t=>globalPhi d hd 0 (w t)) A := by
    have hp : Continuous (fun t : ℝ=>((0:ℂ),w t)) := continuous_const.prodMk (Complex.continuous_ofReal.mul continuous_const)
    exact (globalChart d hd).phi_cont.comp hp.continuousOn hDom
  have hW : ContinuousOn w A := (Complex.continuous_ofReal.mul continuous_const).continuousOn
  have hW0 (t : ℝ) (ht : t∈A) : w t≠0 := norm_pos_iff.1 (zero_lt_one.trans (hwR t ht))
  have hEqT : globalPhi d hd 0 (w T)=w T := (hHigh _ hTgreen).trans (boettcherPhi_zero_parameter d _)
  have he := PowerCovering.eq_of_npow_eq (pow_pos (by omega : 0<d) n) isPreconnected_Ici
    hF hW hpow hW0 hT hEqT (show (1:ℝ)∈A from le_rfl)
  simpa [w] using he

theorem globalChi_zero_parameter {d : ℕ} (hd : 2≤d) {w : ℂ} (hw : 1<‖w‖) :
    globalChi d hd 0 w=w := by
  have hDom : (0,w)∈dynamicalDomain d := by
    change w∈{z : ℂ | greenPotential d 0 0<greenPotential d 0 z}
    rw [zero_parameter_domain hd];exact hw
  have he := (globalChart d hd).chi_phi (0,w) hDom
  change globalChi d hd 0 (globalPhi d hd 0 w)=w at he
  rwa [globalPhi_zero_parameter hd hw] at he

theorem zero_parameter_ray_lands_phase {d : ℕ} (hd : 2≤d) {u : ℂ} (hu : ‖u‖=1) :
    Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) 0 u 1) (𝓝[>] 0) (𝓝 u) := by
  have h : Tendsto (fun t : ℝ=>(Real.exp t:ℂ)*u) (𝓝[>] 0) (𝓝 u) := by
    have hc : Continuous (fun t : ℝ=>(Real.exp t:ℂ)*u) := by fun_prop
    simpa using hc.continuousAt.tendsto.mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  apply h.congr'
  filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0,0<t from self_mem_nhdsWithin] with t ht
  rw [actualPeriodicRay,dite_eq_left (zero_mem_multibrotSet d),DynamicalRays.rayPt,globalChi_zero_parameter]
  rw [norm_mul,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,hu,mul_one]
  exact Real.one_lt_exp_iff.2 ht

theorem zero_parameter_return_multiplier_ne_one {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {z : ℂ} (hz : PeriodicPointOfPeriod d 0 z n) :
    cycleMultiplier d 0 z n≠1 := by
  by_cases h0 : z=0
  · subst z
    rw [(cycleMultiplier_eq_zero_iff hd 0 0 n).2 ⟨0,hn,by simp⟩]
    norm_num
  have hPow := hz.2
  rw [zero_parameter_iterate] at hPow
  have hN : 0<d^n := pow_pos (by omega) _
  have hzn : z^(d^n-1)=1 := by
    apply mul_right_cancel₀ h0
    rw [← pow_succ,Nat.sub_add_cancel hN,one_mul,hPow]
  have hder : cycleMultiplier d 0 z n=(d^n:ℕ) := by
    have h1 := hasDerivAt_orbitPoint d 0 z n
    have h2 := hasDerivAt_pow (d^n) z
    rw [show (fun z : ℂ=>orbitPoint d 0 z n)=(fun z=>z^(d^n)) from funext (fun z=>zero_parameter_iterate z n)] at h1
    rw [h1.unique h2,hzn,mul_one]
  rw [hder]
  have hN' : 1<d^n := one_lt_pow₀ (by omega : 1<d) hn.ne'
  exact_mod_cast hN'.ne'

theorem zero_not_repellingColanding_or_parabolic {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1) (hne : u≠v) :
    (0:ℂ)∉repellingColandingLocus d hd n u v∪parabolicReturnParameters d n := by
  rintro (h|h)
  · obtain ⟨_,_,z,_,_,h1,h2⟩ := h
    have huL := zero_parameter_ray_lands_phase hd hu
    have hvL := zero_parameter_ray_lands_phase hd hv
    have h1' : Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) 0 u 1)
      (𝓝[>] 0) (𝓝 z) := by
      apply h1.congr'
      exact Eventually.of_forall (fun t=>by simp only [actualPeriodicRay,dite_eq_left (zero_mem_multibrotSet d)])
    have h2' : Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) 0 v 1)
      (𝓝[>] 0) (𝓝 z) := by
      apply h2.congr'
      exact Eventually.of_forall (fun t=>by simp only [actualPeriodicRay,dite_eq_left (zero_mem_multibrotSet d)])
    exact hne ((tendsto_nhds_unique huL h1').trans (tendsto_nhds_unique hvL h2').symm)
  · obtain ⟨z,hz,hμ⟩ := h
    exact zero_parameter_return_multiplier_ne_one hd hn hz hμ

/-- The actual parameter wake given by the shortest pair cannot contain
the center 0 of the main degree-d component. -/
theorem actual_shortest_portrait_parameter_wake_excludes_zero {d n : ℕ}
    (hd : 2≤d) (E : ExteriorData d) {A B : ℝ} (hAB : A<B) (hB1 : B<A+1)
    (hn : 0<n) {r : ℂ}
    (hU : let G := actualClosedParameterRay E A r∪actualClosedParameterRay E B r
      let U := connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      U\parabolicReturnParameters d n⊆
        repellingColandingLocus d hd n (phaseAngle A) (phaseAngle B)) :
    (0:ℂ)∉connectedComponentIn
      (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ
      (parameterStrip E (1,(A+B)/2)) := by
  have hne : phaseAngle A≠phaseAngle B := by
    intro he
    obtain ⟨j,hj⟩ := phaseAngle_eq_iff.1 he
    have hJ0 : (-1:ℝ)<j := by linarith
    have hJ1 : (j:ℝ)<0 := by linarith
    have h0 : -1<j := by exact_mod_cast hJ0
    have h1 : j<0 := by exact_mod_cast hJ1
    omega
  intro hc
  have hOut := zero_not_repellingColanding_or_parabolic hd hn (norm_phaseAngle A) (norm_phaseAngle B) hne
  by_cases hS : (0:ℂ)∈parabolicReturnParameters d n
  · exact hOut (Or.inr hS)
  · exact hOut (Or.inl (hU ⟨hc,hS⟩))

end GeneralMultibrot.ActualWakeExcludesOrigin

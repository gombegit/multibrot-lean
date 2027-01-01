/-
Actual parameter wake of a shortest repelling dynamical orbit portrait.
The two physical parameter rays land together and the given parameter
belongs to their exact short-angle side. No global MLC is assumed.
The finite multiplier-one fiber is explicitly excluded at the initial
parameter (in particular applicable at attracting hyperbolic centers).
-/
module
public import GeneralMultibrot.ActualCharacteristicParameterWake
public import GeneralMultibrot.ActualRepellingPairPersistence

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.PeriodicLandingMonodromy
open GeneralMultibrot.PeriodicParameterLanding GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ActualPeriodicParameterLanding
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualRepellingColandingLocus GeneralMultibrot.ActualEscapingCharacteristicAngle
open GeneralMultibrot.ActualParameterDistinctRayCrossing
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.ActualDynamicalSectorSeparation (extendLanding)

namespace GeneralMultibrot.ActualCharacteristicParameterWakeGeneral
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ActualRepellingPairPersistence
set_option maxHeartbeats 1500000

theorem actual_shortest_portrait_parameter_wake_from_point {d n : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {c₀ y₀ : ℂ} (hc₀ : c₀∈multibrotSet d) {A B : ℝ}
    (hAB : A<B) (hB1 : B<A+1) (hn : 0<n)
    (hA : A∈landingAngles d hd c₀ y₀) (hB : B∈landingAngles d hd c₀ y₀)
    (hAP : (phaseAngle A)^(d^n)=phaseAngle A) (hBP : (phaseAngle B)^(d^n)=phaseAngle B)
    (hMin : ∀ j : ℕ,∀ α β,α∈landingAngles d hd c₀ (orbitPoint d c₀ y₀ j)→
      β∈landingAngles d hd c₀ (orbitPoint d c₀ y₀ j)→α<β→β<α+1→B-A≤β-α)
    (hEx : ∀ j : ℕ,∀ α∈landingAngles d hd c₀ (orbitPoint d c₀ y₀ j),α∉Ioo A B)
    {c₁ : ℂ} (hc₁T : c₁∈repellingColandingLocus d hd n (phaseAngle A) (phaseAngle B)) :
    ∃ r∈multibrotSet d,r∈parabolicReturnParameters d n ∧
      Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>] 0) (𝓝 r) ∧
      Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>] 0) (𝓝 r) ∧
      let G := actualClosedParameterRay E A r∪actualClosedParameterRay E B r
      let U := connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      c₁∈U ∧ U\parabolicReturnParameters d n⊆
        repellingColandingLocus d hd n (phaseAngle A) (phaseAngle B) := by
  let S := parabolicReturnParameters d n
  let T := repellingColandingLocus d hd n (phaseAngle A) (phaseAngle B)
  have hSFin : S.Finite := parabolicReturnParameters_finite hd hn
  have hNoPar : c₁∉S := hc₁T.1.2
  obtain ⟨hTo,hTclosed⟩ := actual_repellingColanding_open_relative_closed hd E hE
    (norm_phaseAngle A) (norm_phaseAngle B) hn hAP hBP
  have hAngle (a t : ℝ) (ht : 0<t) (hT : parameterStrip E (t,a)∈T) :
      ∃ j : ℤ,a+j∈Ioo A B := by
    obtain ⟨hU,hV,y,hy,hrep,hL,hL'⟩ := hT
    have ha := parameterStrip_in_phase hd E hE (a:=a) ht
    exact escaping_shortest_colanding_parameter_angle hd hc₀ hAB hB1 hn hA hB hAP hBP
      hMin ha.1 ha hU.1 hV.1 hL hL' hy
  have hOther (a t : ℝ) (ha : a∈Ioo B (A+1)) (ht : 0<t) :
      parameterStrip E (t,a)∉closure T := by
    intro hC
    let V := parameterExteriorSector E B (A+1)
    have hVo : IsOpen V := parameterStrip_open_image hd E (isOpen_Ioi.prod isOpen_Ioo)
      (fun _ h=>h.1)
    have hV : parameterStrip E (t,a)∈V := ⟨(t,a),⟨ht,ha⟩,rfl⟩
    obtain ⟨z,⟨⟨s,b⟩,⟨hs,hb⟩,rfl⟩,hz⟩ := mem_closure_iff_nhds.1 hC _ (hVo.mem_nhds hV)
    obtain ⟨j,hj⟩ := hAngle b s hs hz
    have h0 : (-1:ℝ)<j := by linarith [hb.2,hj.1]
    have h1 : (j:ℝ)<0 := by linarith [hb.1,hj.2]
    have hj0 : -1<j := by exact_mod_cast h0
    have hj1 : j<0 := by exact_mod_cast h1
    omega
  obtain ⟨r,hr,hrS,hrL⟩ := actual_periodic_parameter_ray_lands hd E hE (norm_phaseAngle A) hn hAP
  obtain ⟨r',hr',hr'S,hr'L⟩ := actual_periodic_parameter_ray_lands hd E hE (norm_phaseAngle B) hn hBP
  have hrStrip := parameterStrip_lands_phase hd E hrL
  have hr'Strip := parameterStrip_lands_phase hd E hr'L
  let G := actualClosedParameterRay E A r∪actualClosedParameterRay E B r'
  have hGClosed : IsClosed G := by
    unfold G
    rw [closedParameterRay_eq_phase hd E,closedParameterRay_eq_phase hd E]
    exact (isClosed_closedRay hd E (norm_phaseAngle A) hrL).union
      (isClosed_closedRay hd E (norm_phaseAngle B) hr'L)
  have hOff (c : ℂ) (hc : c∈T) : c∉G ∧ c∉S := by
    have hS : c∉S := hc.1.2
    refine ⟨?_,hS⟩
    change c∉actualClosedParameterRay E A r∪actualClosedParameterRay E B r'
    rw [closedParameterRay_eq_phase hd E,closedParameterRay_eq_phase hd E]
    intro hG
    rcases hG with (h|h)|(h|h)
    · exact hS ((mem_singleton_iff.1 h).symm ▸ hrS)
    · exact hc.1.1 0 (by rw [pow_zero,pow_one,phaseParameters_eq_ray hd E hE (norm_phaseAngle A)];exact h)
    · exact hS ((mem_singleton_iff.1 h).symm ▸ hr'S)
    · exact hc.2.1.1 0 (by rw [pow_zero,pow_one,phaseParameters_eq_ray hd E hE (norm_phaseAngle B)];exact h)
  have hAvoidAll (c : ℂ) (hC : c∈closure T) (hOff : c∉G)
      {a : ℝ} (ha : a∈landingAngles d hd c₀ y₀) :
      PhaseAllowed d (fun p=>globalPhi d hd p.1 p.2) c (phaseAngle a) := by
    intro i hc
    let b := (d:ℝ)^i*a
    have hb : phaseAngle b=(phaseAngle a)^(d^i) := by
      rw [show b=((d^i:ℕ):ℝ)*a by dsimp [b];push_cast;rfl,phaseAngle_pow]
    rw [← hb,phaseParameters_eq_ray hd E hE (norm_phaseAngle b)] at hc
    obtain ⟨t,ht,he⟩ := hc
    let s := (d:ℝ)*t
    have hdR : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
    have hs : 0<s := mul_pos hdR ht
    have he' : parameterStrip E (s,b)=c := by
      rw [parameterStrip_as_ray hd E,strip_zero_phaseAngle,show s/(d:ℝ)=t from by dsimp [s];field_simp]
      exact he
    obtain ⟨j,hj0,hj1⟩ := normalize_angle_interval A b
    let b' := b+(j:ℝ)
    have hbOrig : b'∈landingAngles d hd c₀ (orbitPoint d c₀ y₀ i) :=
      landingAngles_add_int (phase_lands_iterate hd hc₀ ha i) j
    have he'' : parameterStrip E (s,b')=c := by
      rw [parameterStrip_turn E];exact he'
    have hneA : b'≠A := by
      intro h
      apply hOff
      exact Or.inl ⟨s,hs.le,by rw [completedParameterRay,extendLanding,ite_eq_left hs,← h,he'']⟩
    have hneB : b'≠B := by
      intro h
      apply hOff
      exact Or.inr ⟨s,hs.le,by rw [completedParameterRay,extendLanding,ite_eq_left hs,← h,he'']⟩
    have hA' : A<b' := lt_of_le_of_ne hj0 hneA.symm
    have hB' : B≤b' := le_of_not_gt (fun h=>hEx i b' hbOrig ⟨hA',h⟩)
    have hbOut : b'∈Ioo B (A+1) := ⟨lt_of_le_of_ne hB' hneB.symm,hj1⟩
    exact hOther b' s hbOut hs (he''.symm ▸ hC)
  have hRelClosed (c : ℂ) (hC : c∈closure T) (hG : c∉G) (hS : c∉S) : c∈T :=
    hTclosed ⟨hC,⟨⟨hAvoidAll c hC hG hA,hS⟩,⟨hAvoidAll c hC hG hB,hS⟩⟩⟩
  let W := connectedComponentIn Gᶜ c₁
  have hWo : IsOpen W := hGClosed.isOpen_compl.connectedComponentIn
  have hWoff : W⊆Gᶜ := connectedComponentIn_subset _ _
  have hc₁W : c₁∈W := mem_connectedComponentIn (hOff c₁ hc₁T).1
  have hWdis : IsPreconnected (W\S) :=
    TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank
      (E:=ℂ) (by simp [Complex.rank_real_complex]) hWo isPreconnected_connectedComponentIn
      hSFin.isClosed hSFin.isDiscrete
  have hWT : W\S⊆T := by
    apply hWdis.subset_of_closure_inter_subset hTo ⟨c₁,⟨hc₁W,hNoPar⟩,hc₁T⟩
    rintro c ⟨hc,hcW,hcS⟩
    exact hRelClosed c hc (hWoff hcW) hcS
  have hOutsideNotW (a t : ℝ) (ha : a∈Ioo B (A+1)) (ht : 0<t) :
      parameterStrip E (t,a)∉W := by
    intro hW
    have haPhase := parameterStrip_in_phase hd E hE (a:=a) ht
    have hS : parameterStrip E (t,a)∉S := by
      rintro ⟨z,hz,hμ⟩
      have hRep := exterior_allFiniteCyclesRepelling hd haPhase.1 n z hz
      rw [hμ,norm_one] at hRep
      exact (lt_irrefl _) hRep
    exact hOther a t ha ht (subset_closure (hWT ⟨hW,hS⟩))
  have hrEq : r=r' := by
    by_contra hne
    obtain ⟨a,ha,t,ht,hW⟩ := actual_distinct_parameter_rays_across hd E hAB hB1
      hne hrStrip hr'Strip (hOff c₁ hc₁T).1
    exact hOutsideNotW a t ha ht hW
  subst r'
  let U := connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
  let V := connectedComponentIn Gᶜ (parameterStrip E (1,(B+A+1)/2))
  obtain ⟨hUo,hVo,hUV,hUnion,hEU,hEV⟩ :=
    parameter_ray_pair_two_components hd E hAB hB1 hrStrip hr'Strip
  have hc₁U : c₁∈U := by
    have hc := (hOff c₁ hc₁T).1
    change c₁∈Gᶜ at hc
    rw [← hUnion] at hc
    rcases hc with hc|hc
    · exact hc
    · have hEq : W=V := (connectedComponentIn_eq hc).symm
      have hb : (B+A+1)/2∈Ioo B (A+1) := ⟨by linarith,by linarith⟩
      have hV := hEV ⟨(1,(B+A+1)/2),⟨one_pos,hb⟩,rfl⟩
      exact (hOutsideNotW _ _ hb one_pos (hEq.symm ▸ hV)).elim
  have hUW : W=U := (connectedComponentIn_eq hc₁U).symm
  refine ⟨r,hr,hrS,hrL,hr'L,hc₁U,?_⟩
  change U\S⊆T
  rw [← hUW]
  exact hWT


/-- Every actual shortest repelling orbit portrait gives its common
parameter-ray root and physical short-side wake, with no restriction
on other (possibly parabolic) periodic orbits at the initial parameter. -/
theorem actual_shortest_portrait_parameter_wake_general {d n : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {c₀ y₀ : ℂ} (hc₀ : c₀∈multibrotSet d) {A B : ℝ}
    (hAB : A<B) (hB1 : B<A+1) (hn : 0<n)
    (hA : A∈landingAngles d hd c₀ y₀) (hB : B∈landingAngles d hd c₀ y₀)
    (hAP : (phaseAngle A)^(d^n)=phaseAngle A) (hBP : (phaseAngle B)^(d^n)=phaseAngle B)
    (hfix : orbitPoint d c₀ y₀ n=y₀)
    (hRep : 1<‖cycleMultiplier d c₀ y₀ n‖)
    (hMin : ∀ j : ℕ,∀ α β,α∈landingAngles d hd c₀ (orbitPoint d c₀ y₀ j)→
      β∈landingAngles d hd c₀ (orbitPoint d c₀ y₀ j)→α<β→β<α+1→B-A≤β-α)
    (hEx : ∀ j : ℕ,∀ α∈landingAngles d hd c₀ (orbitPoint d c₀ y₀ j),α∉Ioo A B) :
    ∃ r∈multibrotSet d,r∈parabolicReturnParameters d n ∧
      Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>] 0) (𝓝 r) ∧
      Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>] 0) (𝓝 r) ∧
      let G := actualClosedParameterRay E A r∪actualClosedParameterRay E B r
      let U := connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      c₀∈U ∧ U\parabolicReturnParameters d n⊆
        repellingColandingLocus d hd n (phaseAngle A) (phaseAngle B) := by
  let C := globalChart d hd
  let S := parabolicReturnParameters d n
  let T := repellingColandingLocus d hd n (phaseAngle A) (phaseAngle B)
  have hSFin : S.Finite := parabolicReturnParameters_finite hd hn
  have hEv := eventually_repelling_pair_colands_off_parabolic hd hc₀
    (norm_phaseAngle A) (norm_phaseAngle B) hn hAP hBP hfix hRep hA hB
  have hSnear : ∀ᶠ c in 𝓝 c₀,c∉S\{c₀} :=
    (hSFin.sdiff (t:={c₀})).isClosed.isOpen_compl.mem_nhds (by simp)
  have hTnear : ∀ᶠ c in 𝓝[≠] c₀,c∈T := by
    filter_upwards [hEv.filter_mono nhdsWithin_le_nhds,hSnear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with c hc hs hcne
    exact hc (fun h=>hs ⟨h,hcne⟩)
  have hTcl : c₀∈closure T := mem_closure_of_tendsto (show Tendsto (id:ℂ→ℂ) (𝓝[≠] c₀) (𝓝 c₀) from nhdsWithin_le_nhds) hTnear
  obtain ⟨c₁,hc₁⟩ := hTnear.exists
  obtain ⟨r,hr,hrS,hrL,hrL',hc₁U,hU⟩ :=
    actual_shortest_portrait_parameter_wake_from_point hd E hE hc₀ hAB hB1 hn hA hB hAP hBP hMin hEx hc₁
  let G := actualClosedParameterRay E A r∪actualClosedParameterRay E B r
  let U := connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
  have hGClosed : IsClosed G := by
    dsimp [G]
    rw [closedParameterRay_eq_phase hd E,closedParameterRay_eq_phase hd E]
    exact (isClosed_closedRay hd E (norm_phaseAngle A) hrL).union
      (isClosed_closedRay hd E (norm_phaseAngle B) hrL')
  have h₁ := periodic_phase_cannot_accumulate_at_repelling_landing hd C hc₀
    (norm_phaseAngle A) hn hAP hfix hRep hA
  have h₂ := periodic_phase_cannot_accumulate_at_repelling_landing hd C hc₀
    (norm_phaseAngle B) hn hBP hfix hRep hB
  have hc₀off : c₀∉G := by
    dsimp [G]
    rw [closedParameterRay_eq_phase hd E,closedParameterRay_eq_phase hd E,
      closedRay_eq_closure hd E (norm_phaseAngle A) hrL,
      closedRay_eq_closure hd E (norm_phaseAngle B) hrL',
      ← phaseParameters_eq_ray hd E hE (norm_phaseAngle A),
      ← phaseParameters_eq_ray hd E hE (norm_phaseAngle B)]
    exact fun h=>h.elim h₁ h₂
  obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhds_iff.1 (hGClosed.isOpen_compl.mem_nhds hc₀off)
  obtain ⟨c₂,hc₂B,hc₂T⟩ := mem_closure_iff_nhds.1 hTcl _ (ball_mem_nhds _ hε)
  obtain ⟨r₂,hr₂,hr₂S,hr₂L,hr₂L',hc₂U,hU₂⟩ :=
    actual_shortest_portrait_parameter_wake_from_point hd E hE hc₀ hAB hB1 hn hA hB hAP hBP hMin hEx hc₂T
  have he : r₂=r := tendsto_nhds_unique hr₂L hrL
  subst r₂
  have hComp : ball c₀ ε⊆connectedComponentIn Gᶜ c₂ :=
    isPreconnected_ball.subset_connectedComponentIn hc₂B hεsub
  have hc₀U : c₀∈U := by
    have hEq : U=connectedComponentIn Gᶜ c₂ := connectedComponentIn_eq hc₂U
    rw [hEq]
    exact hComp (mem_ball_self hε)
  exact ⟨r,hr,hrS,hrL,hrL',hc₀U,hU⟩

end GeneralMultibrot.ActualCharacteristicParameterWakeGeneral

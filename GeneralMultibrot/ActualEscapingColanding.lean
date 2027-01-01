/-
Two genuine co-landing unbroken periodic rays of an escaping parameter
lie strictly between the same adjacent critical rays. The two closed
physical rays, joined at their actual landing, cannot cross a true
critical ray cut.
-/
module
public import GeneralMultibrot.ActualEscapingCriticalCuts
public import GeneralMultibrot.ActualCharacteristicWakeOrder

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualEscapingShiftedRayModel
open GeneralMultibrot.ActualShiftedRayModel GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.ActualEscapingRayStep
open GeneralMultibrot.PeriodicParameterExclusion GeneralMultibrot.RayPullbackLanding
open GeneralMultibrot.ActualEscapingCriticalCuts GeneralMultibrot.ActualCharacteristicWakeOrder
open GeneralMultibrot.ActualShortestPortraitSector

namespace GeneralMultibrot.ActualEscapingColanding
set_option maxHeartbeats 1500000

noncomputable def completedUnbrokenRay {d : ℕ} (hd : 2≤d) (c : ℂ) (a : ℝ)
    (n : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  extendLanding (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2)
    c (phaseAngle a) n) z t

noncomputable def closedUnbrokenRay {d : ℕ} (hd : 2≤d) (c : ℂ) (a : ℝ)
    (n : ℕ) (z : ℂ) : Set ℂ :=
  completedUnbrokenRay hd c a n z '' Ici 0

theorem allowed_phase_ne_critical_direction {d : ℕ} (hd : 2≤d) {c : ℂ} {τ a : ℝ}
    (hτ : c∈phaseParameters d (fun p=>globalPhi d hd p.1 p.2) (phaseAngle τ))
    (hAllowed : PhaseAllowed d (fun p=>globalPhi d hd p.1 p.2) c (phaseAngle a)) :
    phaseAngle ((d:ℝ)*a)≠phaseAngle τ := by
  intro he
  apply hAllowed 1
  rw [phaseAngle_pow] at he
  simpa only [pow_one,he] using hτ

theorem allowed_closed_ray_avoids_critical_cut {d : ℕ} (hd : 2≤d) {c z : ℂ}
    (hc : c∉multibrotSet d) {A α : ℝ} {n : ℕ} (hn : 0<n)
    (hA : c∈phaseParameters d (fun p=>globalPhi d hd p.1 p.2) ((phaseAngle A)^d))
    (hper : (phaseAngle α)^(d^n)=phaseAngle α)
    (hAllowed : PhaseAllowed d (fun p=>globalPhi d hd p.1 p.2) c (phaseAngle α))
    (hz : z∈filledJuliaSet d c) :
    Disjoint (closedUnbrokenRay hd c α n z) (criticalCutRay hd c A) := by
  let C := globalChart d hd
  let H := greenPotential d c 0
  have hH : 0<H := greenPotential_pos_of_not_mem hd hc
  refine Set.disjoint_left.2 ?_
  rintro w ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
  rcases hs.eq_or_lt with hs0|hs0
  · subst s
    have hg := congrArg (greenPotential d c) he
    rw [completedUnbrokenRay,extendLanding,ite_eq_right (lt_irrefl _),
      greenPotential_zero_of_mem_filled hd hz,completedCriticalRay_green hd c A t ht] at hg
    dsimp [H] at hH
    change 0≤t at ht
    linarith
  · rw [completedUnbrokenRay,extendLanding,ite_eq_left hs0] at he
    have hg := congrArg (greenPotential d c) he
    rw [actualPeriodicRay_green hd C (norm_phaseAngle α) hn hper hAllowed hs0,
      completedCriticalRay_green hd c A t ht] at hg
    rcases ht.eq_or_lt with ht0|ht0
    · subst t
      rw [completedCriticalRay,extendLanding,ite_eq_right (lt_irrefl _)] at he
      exact actualPeriodicRay_avoids_critical hd C hc (norm_phaseAngle α) hn hper hAllowed hs0 he.symm
    · have hsG : H<s := by dsimp [H];linarith
      rw [actualPeriodicRay_eq_high hd C (norm_phaseAngle α) hn hper hAllowed hsG,
        ← physicalStrip_eq_angle_ray,completedCriticalRay,extendLanding,ite_eq_left ht0,
        shiftedRay] at he
      have he' : phaseAngle α=phaseAngle A := by
        have h := (physicalStrip_fibers_any hd c (q:=(H+t,A)) (q':=(s,α))
          (by dsimp [H];linarith) hsG).1 he
        exact phaseAngle_eq_iff.2 h.2
      apply hAllowed 1
      simpa only [pow_one,he'] using hA

theorem completedUnbrokenRay_continuous {d : ℕ} (hd : 2≤d)
    {c z : ℂ} {α : ℝ} {n : ℕ} (hn : 0<n)
    (hper : (phaseAngle α)^(d^n)=phaseAngle α)
    (hAllowed : PhaseAllowed d (fun p=>globalPhi d hd p.1 p.2) c (phaseAngle α))
    (hland : Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2)
      c (phaseAngle α) n) (𝓝[>] 0) (𝓝 z)) :
    Continuous (completedUnbrokenRay hd c α n z) :=
  continuous_extendLanding
    (actualPeriodicRay_continuousOn hd (globalChart d hd) (norm_phaseAngle α) hn hper hAllowed)
    hland

/-- Both actual unbroken co-landing phases can be represented in the
same strict adjacent inverse-critical interval of angular width 1/d. -/
theorem escaping_colanding_same_critical_interval {d : ℕ} (hd : 2≤d)
    {c z : ℂ} (hc : c∉multibrotSet d) {τ α β : ℝ}
    (hτ : c∈phaseParameters d (fun p=>globalPhi d hd p.1 p.2) (phaseAngle τ))
    {n : ℕ} (hn : 0<n)
    (hαP : (phaseAngle α)^(d^n)=phaseAngle α)
    (hβP : (phaseAngle β)^(d^n)=phaseAngle β)
    (hαA : PhaseAllowed d (fun p=>globalPhi d hd p.1 p.2) c (phaseAngle α))
    (hβA : PhaseAllowed d (fun p=>globalPhi d hd p.1 p.2) c (phaseAngle β))
    (hαL : Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c (phaseAngle α) n)
      (𝓝[>] 0) (𝓝 z))
    (hβL : Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c (phaseAngle β) n)
      (𝓝[>] 0) (𝓝 z))
    (hz : z∈filledJuliaSet d c) :
    ∃ j k : ℤ, α∈Ioo ((τ+j)/d) ((τ+j+1)/d) ∧
      β+k∈Ioo ((τ+j)/d) ((τ+j+1)/d) := by
  let C := globalChart d hd
  have hαNe := allowed_phase_ne_critical_direction hd hτ hαA
  have hβNe := allowed_phase_ne_critical_direction hd hτ hβA
  obtain ⟨j,hα0,hα1⟩ := locate_inverse_critical_interval hd hαNe
  let A := (τ+j)/d
  let B := (τ+j+1)/d
  have hdR : 1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
  have hd0 : (0:ℝ)<d := zero_lt_one.trans hdR
  have hAB : A<B := by dsimp [A,B];exact div_lt_div_of_pos_right (by linarith) hd0
  have hB1 : B<A+1 := by
    have he : B-A=1/(d:ℝ) := by dsimp [A,B];ring
    have h := (div_lt_one hd0).2 hdR
    linarith
  have hA : c∈phaseParameters d (fun p=>globalPhi d hd p.1 p.2) ((phaseAngle A)^d) := by
    rw [← phaseAngle_pow,show (d:ℝ)*A=τ+j from by dsimp [A];field_simp,phaseAngle_add_int]
    exact hτ
  have hB : c∈phaseParameters d (fun p=>globalPhi d hd p.1 p.2) ((phaseAngle B)^d) := by
    rw [← phaseAngle_pow,show (d:ℝ)*B=τ+(j+1:ℤ) from by dsimp [B];push_cast;field_simp <;> ring,phaseAngle_add_int]
    exact hτ
  obtain ⟨k,hβ0,hβ1⟩ := normalize_angle_interval A β
  let b := β+(k:ℝ)
  have hbPhase : phaseAngle b=phaseAngle β := phaseAngle_add_int β k
  have hbP : (phaseAngle b)^(d^n)=phaseAngle b := by rwa [hbPhase]
  have hbA : PhaseAllowed d (fun p=>globalPhi d hd p.1 p.2) c (phaseAngle b) := by rwa [hbPhase]
  have hbL : Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c (phaseAngle b) n)
      (𝓝[>] 0) (𝓝 z) := by rwa [hbPhase]
  have hN (X : ℝ) (hX : c∈phaseParameters d (fun p=>globalPhi d hd p.1 p.2) ((phaseAngle X)^d)) :
      b≠X := by
    intro he
    apply hβA 1
    rw [he] at hbPhase
    simpa only [pow_one,← hbPhase] using hX
  have hb0 : A<b := lt_of_le_of_ne hβ0 (Ne.symm (hN A hA))
  have hbB : b≠B := hN B hB
  by_cases hbB' : b<B
  · exact ⟨j,k,⟨hα0,hα1⟩,⟨hb0,hbB'⟩⟩
  have hbOutside : b∈Ioo B (A+1) := ⟨lt_of_le_of_ne (le_of_not_gt hbB') hbB.symm,hβ1⟩
  let SA := closedUnbrokenRay hd c α n z
  let SB := closedUnbrokenRay hd c b n z
  let S := SA∪SB
  have hAc : IsPreconnected SA := isPreconnected_Ici.image _
    (completedUnbrokenRay_continuous hd hn hαP hαA hαL).continuousOn
  have hBc : IsPreconnected SB := isPreconnected_Ici.image _
    (completedUnbrokenRay_continuous hd hn hbP hbA hbL).continuousOn
  have hzA : z∈SA := ⟨0,le_rfl,by simp [completedUnbrokenRay,extendLanding]⟩
  have hzB : z∈SB := ⟨0,le_rfl,by simp [completedUnbrokenRay,extendLanding]⟩
  have hS : IsPreconnected S := hAc.union z hzA hzB hBc
  have hAA := allowed_closed_ray_avoids_critical_cut hd hc hn hA hαP hαA hz
  have hAB' := allowed_closed_ray_avoids_critical_cut hd hc hn hB hαP hαA hz
  have hBA := allowed_closed_ray_avoids_critical_cut hd hc hn hA hbP hbA hz
  have hBB := allowed_closed_ray_avoids_critical_cut hd hc hn hB hbP hbA hz
  have hOff : S⊆(criticalCutRay hd c A∪criticalCutRay hd c B)ᶜ := by
    rintro w (hA'|hB') (hC'|hD')
    · exact Set.disjoint_left.1 hAA hA' hC'
    · exact Set.disjoint_left.1 hAB' hA' hD'
    · exact Set.disjoint_left.1 hBA hB' hC'
    · exact Set.disjoint_left.1 hBB hB' hD'
  let H := greenPotential d c 0
  have hH0 : 0≤H := greenPotential_nonneg d hd c 0
  have hH1 : 0<H+1 := by linarith
  have hHigh : H<H+1 := by linarith
  have hsA : shiftedRay hd c H α 1∈S := by
    refine Or.inl ⟨H+1,hH1.le,?_⟩
    rw [completedUnbrokenRay,extendLanding,ite_eq_left hH1,
      actualPeriodicRay_eq_high hd C (norm_phaseAngle α) hn hαP hαA hHigh,
      shiftedRay,physicalStrip_eq_angle_ray]
  have hsB : shiftedRay hd c H b 1∈S := by
    refine Or.inr ⟨H+1,hH1.le,?_⟩
    rw [completedUnbrokenRay,extendLanding,ite_eq_left hH1,
      actualPeriodicRay_eq_high hd C (norm_phaseAngle b) hn hbP hbA hHigh,
      shiftedRay,physicalStrip_eq_angle_ray]
  exact (critical_pair_separates_angular_sides hd hc hA hB hAB hB1
    ⟨hα0,hα1⟩ hbOutside one_pos one_pos hS hsA hsB hOff).elim

end GeneralMultibrot.ActualEscapingColanding

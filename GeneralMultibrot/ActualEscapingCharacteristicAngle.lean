/-
True escaping-parameter angular restriction for an actual shortest
dynamical orbit portrait. This combines exact return transport, actual
critical-cut topology, and integer-angle minimality.
-/
module
public import GeneralMultibrot.ActualEscapingColanding

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.ActualEscapingRayStep
open GeneralMultibrot.PeriodicParameterExclusion GeneralMultibrot.ActualEscapingColanding
open GeneralMultibrot.ActualCharacteristicWakeOrder GeneralMultibrot.ActualShortestPortraitSector

namespace GeneralMultibrot.ActualEscapingCharacteristicAngle
set_option maxHeartbeats 1500000

theorem image_unbroken_ray_lands {d : ℕ} (hd : 2≤d)
    {c u z : ℂ} (hu : ‖u‖=1) {n : ℕ} (hn : 0<n)
    (hper : u^(d^n)=u)
    (hAllowed : PhaseAllowed d (fun p=>globalPhi d hd p.1 p.2) c u)
    (hland : Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u n)
      (𝓝[>] 0) (𝓝 z)) (i : ℕ) :
    Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c (u^(d^i)) n)
      (𝓝[>] 0) (𝓝 (orbitPoint d c z i)) := by
  let C := globalChart d hd
  let D := (d:ℝ)^i
  have hD : 0<D := pow_pos (by exact_mod_cast (show 0<d by omega)) _
  have hDiv : Tendsto (fun t : ℝ=>t/D) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · have h := (show Tendsto (id:ℝ→ℝ) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).div_const D
      simpa using h
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_pos ht hD
  have hcont : Continuous (fun z : ℂ=>orbitPoint d c z i) :=
    continuous_iff_continuousAt.2 (fun z=>(hasDerivAt_orbitPoint d c z i).continuousAt)
  have hlim := hcont.continuousAt.tendsto.comp (hland.comp hDiv)
  apply hlim.congr'
  filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0,0<t from self_mem_nhdsWithin] with t ht
  change orbitPoint d c (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u n (t/D)) i=
      actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c (u^(d^i)) n t
  rw [actualPeriodicRay_step_iterate hd C hu hn hper hAllowed (div_pos ht hD) i]
  change actualPeriodicRay d _ c (u^(d^i)) n (D*(t/D))=_
  rw [show D*(t/D)=t from by field_simp]

/-- For any escaping parameter on which the characteristic pair lands
together, its actual parameter phase lies in the strict characteristic
interval modulo one. The required minimality is measured at the original
actual connectedness parameter and all its orbit phases. -/
theorem escaping_shortest_colanding_parameter_angle {d n : ℕ} (hd : 2≤d)
    {c₀ y₀ : ℂ} (hc₀ : c₀∈multibrotSet d) {A B : ℝ}
    (hAB : A<B) (hB1 : B<A+1) (hn : 0<n)
    (hA : A∈landingAngles d hd c₀ y₀) (hB : B∈landingAngles d hd c₀ y₀)
    (hAP : (phaseAngle A)^(d^n)=phaseAngle A) (hBP : (phaseAngle B)^(d^n)=phaseAngle B)
    (hMin : ∀ j : ℕ,∀ α β,α∈landingAngles d hd c₀ (orbitPoint d c₀ y₀ j)→
      β∈landingAngles d hd c₀ (orbitPoint d c₀ y₀ j)→α<β→β<α+1→B-A≤β-α)
    {c y : ℂ} (hc : c∉multibrotSet d) {τ : ℝ}
    (hτ : c∈phaseParameters d (fun p=>globalPhi d hd p.1 p.2) (phaseAngle τ))
    (hAA : PhaseAllowed d (fun p=>globalPhi d hd p.1 p.2) c (phaseAngle A))
    (hBA : PhaseAllowed d (fun p=>globalPhi d hd p.1 p.2) c (phaseAngle B))
    (hAL : Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2)
      c (phaseAngle A) n) (𝓝[>] 0) (𝓝 y))
    (hBL : Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2)
      c (phaseAngle B) n) (𝓝[>] 0) (𝓝 y))
    (hy : PeriodicPointOfPeriod d c y n) :
    ∃ k : ℤ,τ+k∈Ioo A B := by
  let m := n-1
  let α := (d:ℝ)^m*A
  let β := (d:ℝ)^m*B
  let y' := orbitPoint d c y m
  have hαP : phaseAngle α=(phaseAngle A)^(d^m) := by
    rw [show α=((d^m:ℕ):ℝ)*A by dsimp [α];push_cast;rfl,phaseAngle_pow]
  have hβP : phaseAngle β=(phaseAngle B)^(d^m) := by
    rw [show β=((d^m:ℕ):ℝ)*B by dsimp [β];push_cast;rfl,phaseAngle_pow]
  have hαPer : (phaseAngle α)^(d^n)=phaseAngle α := by
    rw [hαP];exact phasePeriod_pow hAP m
  have hβPer : (phaseAngle β)^(d^n)=phaseAngle β := by
    rw [hβP];exact phasePeriod_pow hBP m
  have hαAllow : PhaseAllowed d (fun p=>globalPhi d hd p.1 p.2) c (phaseAngle α) := by
    rw [hαP];exact phaseAllowed_pow hAA m
  have hβAllow : PhaseAllowed d (fun p=>globalPhi d hd p.1 p.2) c (phaseAngle β) := by
    rw [hβP];exact phaseAllowed_pow hBA m
  have hαLand : Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2)
    c (phaseAngle α) n) (𝓝[>] 0) (𝓝 y') := by
    rw [hαP];exact image_unbroken_ray_lands hd (norm_phaseAngle A) hn hAP hAA hAL m
  have hβLand : Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2)
    c (phaseAngle β) n) (𝓝[>] 0) (𝓝 y') := by
    rw [hβP];exact image_unbroken_ray_lands hd (norm_phaseAngle B) hn hBP hBA hBL m
  have hy' : y'∈filledJuliaSet d c := by
    apply periodicPoint_bounded_orbit
    refine ⟨hn,?_⟩
    change orbitPoint d c (orbitPoint d c y m) n=orbitPoint d c y m
    rw [← orbitPoint_add,Nat.add_comm n m,orbitPoint_add,hy.2]
  obtain ⟨j,k,hαI,hβI⟩ := escaping_colanding_same_critical_interval hd hc hτ hn
    hαPer hβPer hαAllow hβAllow hαLand hβLand hy'
  let b := β+(k:ℝ)
  have hαA : phaseAngle ((d:ℝ)*α)=phaseAngle A := by
    rw [phaseAngle_pow,hαP,← pow_mul,← pow_succ,show m+1=n by dsimp [m];omega,hAP]
  have hbB : phaseAngle ((d:ℝ)*b)=phaseAngle B := by
    rw [phaseAngle_pow,show phaseAngle b=phaseAngle β from phaseAngle_add_int β k,
      hβP,← pow_mul,← pow_succ,show m+1=n by dsimp [m];omega,hBP]
  have hαorig : α∈landingAngles d hd c₀ (orbitPoint d c₀ y₀ m) := phase_lands_iterate hd hc₀ hA m
  have hβorig : β∈landingAngles d hd c₀ (orbitPoint d c₀ y₀ m) := phase_lands_iterate hd hc₀ hB m
  have hbOrig : b∈landingAngles d hd c₀ (orbitPoint d c₀ y₀ m) := landingAngles_add_int hβorig k
  apply shortest_gap_forces_parameter_angle hd hAB hB1 hαA hbB hαI hβI
  intro hlt
  apply hMin m α b hαorig hbOrig hlt
  have hdR : 1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
  have hd0 := zero_lt_one.trans hdR
  have h0 := (div_lt_iff₀ hd0).1 hαI.1
  have h1 := (lt_div_iff₀ hd0).1 hβI.2
  change b*d<τ+j+1 at h1
  have hh : (b-α)*d<1 := by linarith
  have hgg : b-α<(b-α)*d := lt_mul_of_one_lt_right (sub_pos.2 hlt) hdR
  linarith

end GeneralMultibrot.ActualEscapingCharacteristicAngle

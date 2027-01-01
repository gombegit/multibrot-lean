/-
Private GeneralMultibrot research development.
Actual all-phase transport of the directed parabolic return using
joint moving inverse and exact actual polynomial divided differences.
No uniformity in the fixed local parent period is falsely claimed.
-/
module
public import GeneralMultibrot.UnboundedLogSatelliteMarking
public import GeneralMultibrot.MovingOrbitInverse

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedAllPhaseDirectedLimit
open SatelliteMultiplicity
set_option maxHeartbeats 1500000

/-- Transport the normalized displacement limit from the first true
phase to any fixed iterate. The moving physical target is pulled back
by the jointly analytic actual orbit inverse, and exact divided
differences cancel the two phase scales. -/
theorem all_phase_directed_limit {ι : Type*} {l : Filter ι} {d n j : ℕ}
    {c₀ z₀ : ℂ} (hz : orbitPoint d c₀ z₀ n=z₀)
    (hmj : cycleMultiplier d c₀ z₀ j≠0)
    {C Z W M : ι→ℂ} (hC : Tendsto C l (𝓝 c₀)) (hZ : Tendsto Z l (𝓝 z₀))
    (hW : Tendsto W l (𝓝 z₀)) (hδ : ∀ᶠ s in l,W s-Z s≠0)
    (hm : ∀ᶠ s in l,M s≠0) {V : ℂ→ℂ}
    (hV : ∀ x : ℂ,Tendsto (fun v : ι × ℂ=>
      let δ := W v.1-Z v.1
      let y := Z v.1+δ*v.2
      (orbitPoint d (C v.1) y n-y)/(δ*M v.1))
      (l ×ˢ (𝓝 x)) (𝓝 (V x))) :
    ∀ x : ℂ,Tendsto (fun s : ι=>
      let z := orbitPoint d (C s) (Z s) j
      let δ := orbitPoint d (C s) (W s) j-z
      let y := z+δ*x
      (orbitPoint d (C s) y n-y)/(δ*M s))
      l (𝓝 (V x)) := by
  intro x
  let z := fun s=>orbitPoint d (C s) (Z s) j
  let w := fun s=>orbitPoint d (C s) (W s) j
  let δ := fun s=>W s-Z s
  let Δ := fun s=>w s-z s
  let A := fun s=>orbitInitialDifference d (C s) (W s) (Z s) j
  let a := cycleMultiplier d c₀ z₀ j
  let z1 := orbitPoint d c₀ z₀ j
  have hzto : Tendsto z l (𝓝 z1) := (continuous_orbitPoint_joint d j).continuousAt.tendsto.comp (hC.prodMk_nhds hZ)
  have hwto : Tendsto w l (𝓝 z1) := (continuous_orbitPoint_joint d j).continuousAt.tendsto.comp (hC.prodMk_nhds hW)
  have hΔ : Tendsto Δ l (𝓝 0) := by simpa [Δ] using hwto.sub hzto
  have hA : Tendsto A l (𝓝 a) := by
    have he := (continuous_orbitInitialDifference_joint d j).continuousAt.tendsto.comp
      (hC.prodMk_nhds (hW.prodMk_nhds hZ))
    rwa [orbitInitialDifference_diag] at he
  have hScale (s : ι) : Δ s=δ s*A s := orbitPoint_initial_difference d j (C s) (W s) (Z s)
  let y := fun s=>z s+Δ s*x
  have hY : Tendsto y l (𝓝 z1) := by
    simpa [y] using hzto.add (hΔ.mul (tendsto_const_nhds : Tendsto (fun _ : ι=>x) l (𝓝 x)))
  obtain ⟨I,hI0,hI,hIright⟩ := MovingOrbitInverse.exists_analytic_moving_inverse hmj
  let Y := fun s=>I (C s,y s)
  have hYto : Tendsto Y l (𝓝 z₀) := hI0 ▸ hI.continuousAt.tendsto.comp (hC.prodMk_nhds hY)
  have hYright : ∀ᶠ s in l,orbitPoint d (C s) (Y s) j=y s :=
    (hC.prodMk_nhds hY).eventually hIright
  let B := fun s=>orbitInitialDifference d (C s) (Y s) (Z s) j
  have hB : Tendsto B l (𝓝 a) := by
    have he := (continuous_orbitInitialDifference_joint d j).continuousAt.tendsto.comp
      (hC.prodMk_nhds (hYto.prodMk_nhds hZ))
    rwa [orbitInitialDifference_diag] at he
  let X := fun s=>(Y s-Z s)/δ s
  have hX : Tendsto X l (𝓝 x) := by
    have hh := ((tendsto_const_nhds : Tendsto (fun _ : ι=>x) l (𝓝 x)).mul hA).div hB hmj
    have hlim : Tendsto (fun s=>x*A s/B s) l (𝓝 x) := by
      convert hh using 1
      apply congrArg nhds
      exact (mul_div_cancel_right₀ _ hmj).symm
    apply hlim.congr'
    filter_upwards [hYright,hδ,hB.eventually_ne hmj] with s hs hδs hBs
    have hsec := orbitPoint_initial_difference d j (C s) (Y s) (Z s)
    change orbitPoint d (C s) (Y s) j-z s=(Y s-Z s)*B s at hsec
    rw [hs,show y s-z s=Δ s*x by unfold y;ring,hScale] at hsec
    change δ s*A s*x=(Y s-Z s)*B s at hsec
    change δ s≠0 at hδs
    unfold X
    field_simp [hδs,hBs]
    linear_combination hsec
  have hVx := (hV x).comp (tendsto_id.prodMk hX)
  let V₀ := fun s=>(orbitPoint d (C s) (Y s) n-Y s)/(δ s*M s)
  have hV₀ : Tendsto V₀ l (𝓝 (V x)) := by
    apply hVx.congr'
    filter_upwards [hδ] with s hs
    change δ s≠0 at hs
    have he : Z s+δ s*X s=Y s := by unfold X;rw [mul_comm (δ s),div_mul_cancel₀ _ hs];ring
    change (orbitPoint d (C s) (Z s+δ s*X s) n-(Z s+δ s*X s))/(δ s*M s)=_
    rw [he]
  let F := fun s=>orbitPoint d (C s) (Y s) n
  have hF : Tendsto F l (𝓝 z₀) := hz ▸ (continuous_orbitPoint_joint d n).continuousAt.tendsto.comp (hC.prodMk_nhds hYto)
  let E := fun s=>orbitInitialDifference d (C s) (F s) (Y s) j
  have hE : Tendsto E l (𝓝 a) := by
    have he := (continuous_orbitInitialDifference_joint d j).continuousAt.tendsto.comp
      (hC.prodMk_nhds (hF.prodMk_nhds hYto))
    rwa [orbitInitialDifference_diag] at he
  have hRatio : Tendsto (fun s=>E s/A s) l (𝓝 1) := by
    have ha0 : a≠0 := hmj
    have hh := hE.div hA ha0
    change Tendsto (fun s=>E s/A s) l _ at hh
    simpa only [div_self ha0] using hh
  have hRes := hV₀.mul hRatio
  have hRes' : Tendsto (fun s=>V₀ s*(E s/A s)) l (𝓝 (V x)) := by simpa only [mul_one] using hRes
  apply hRes'.congr'
  filter_upwards [hYright,hδ,hm,hA.eventually_ne hmj] with s hs hδs hMs hAs
  have hsec := orbitPoint_initial_difference d j (C s) (F s) (Y s)
  change orbitPoint d (C s) (F s) j-orbitPoint d (C s) (Y s) j=(F s-Y s)*E s at hsec
  rw [hs] at hsec
  have hcomm : orbitPoint d (C s) (F s) j=orbitPoint d (C s) (y s) n := by
    unfold F
    rw [← orbitPoint_add,add_comm,orbitPoint_add,hs]
  rw [hcomm] at hsec
  change (F s-Y s)/(δ s*M s)*(E s/A s)=(orbitPoint d (C s) (y s) n-y s)/(Δ s*M s)
  rw [hScale,hsec]
  field_simp [hδs,hMs,hAs]


open UnboundedLogSatelliteMarking UnboundedMarkedMultiplierCover UnboundedDirectedParabolicLimit in
/-- Actual fixed-period satellite logarithmic chart, with the normalized
directed return limit at every physical phase, including complex
high turns and all primitive rotations. -/
theorem actual_log_satellite_all_phases {d : ℕ} (hd : 2≤d) :
    ∃ R : ℝ,0<R ∧ R<1/2 ∧ ∀ p k : ℕ,2≤k→∀ c₀ z₀ : ℂ,
      ExactPeriodicPoint d c₀ z₀ p→ IsPrimitiveRoot (cycleMultiplier d c₀ z₀ p) k →
      ∃ C Z : ℂ→ℂ,∃ h : ℕ,AnalyticOnNhd ℂ C (logHalfPlane R) ∧
        AnalyticOnNhd ℂ Z (logHalfPlane R) ∧ h<p*k ∧ p∣h ∧ p*k∣k*h ∧
        (∀ j : ℕ,0<j→j<k→¬p*k∣j*h) ∧
        (∀ s∈logHalfPlane R,ExactPeriodicPoint d (C s) (Z s) (p*k) ∧
          cycleMultiplier d (C s) (Z s) (p*k)=1+Complex.exp s ∧
          C (s+logTurn)=C s ∧ Z (s+logTurn)=orbitPoint d (C s) (Z s) h) ∧
        Tendsto C (comap Complex.re atBot) (𝓝 c₀) ∧ Tendsto Z (comap Complex.re atBot) (𝓝 z₀) ∧
        ∀ j<p*k,∀ x : ℂ,Tendsto (fun s : ℂ=>
          let z := orbitPoint d (C s) (Z s) j
          let δ := orbitPoint d (C s) (Z (s+logTurn)) j-z
          let y := z+δ*x
          (orbitPoint d (C s) y (p*k)-y)/(δ*Complex.exp s))
          (comap Complex.re atBot) (𝓝 (directedPetal k (Complex.exp (logTurn/(k:ℂ))) x)) := by
  obtain ⟨R,hR,hR2,H⟩ := actual_log_satellite_marking_moving hd
  refine ⟨R,hR,hR2,?_⟩
  intro p k hk c₀ z₀ hz hξ
  obtain ⟨C,Z,h,hC,hZ,hh,hph,hkh,hord,hG,hCto,hZto,hLim⟩ := H p k hk c₀ z₀ hz hξ
  have hhp : 0<h := by
    by_contra! hn
    have hzero : h=0 := by omega
    exact (hord 1 one_pos (by omega)) (by rw [hzero,mul_zero];exact dvd_zero _)
  let l := comap Complex.re atBot
  have hEvent : ∀ᶠ s in l,s∈logHalfPlane R := tendsto_comap.eventually_lt_atBot _
  have hδ : ∀ᶠ s in l,Z (s+logTurn)-Z s≠0 := by
    filter_upwards [hEvent] with s hs
    rw [(hG s hs).2.2.2]
    intro he
    have hper : IsPeriodicPt (criticalIter d (C s)) h (Z s) := sub_eq_zero.1 he
    have hle := hper.minimalPeriod_le hhp
    rw [(hG s hs).1.2] at hle
    omega
  have hturn : Tendsto (fun s : ℂ=>s+logTurn) l l := by
    apply tendsto_comap_iff.2
    exact (show Tendsto Complex.re l atBot from tendsto_comap).congr
      (fun s=>by simp [logTurn_re])
  have hZturn : Tendsto (fun s=>Z (s+logTurn)) l (𝓝 z₀) := hZto.comp hturn
  have hzN : orbitPoint d c₀ z₀ (p*k)=z₀ := (show IsPeriodicPt (criticalIter d c₀) p z₀ from hz.periodic.2).mul_const k
  have hmN : cycleMultiplier d c₀ z₀ (p*k)=1 := by rw [cycleMultiplier_period_mul hz.periodic,hξ.pow_eq_one]
  refine ⟨C,Z,h,hC,hZ,hh,hph,hkh,hord,hG,hCto,hZto,?_⟩
  intro j hj
  have hmj : cycleMultiplier d c₀ z₀ j≠0 := by
    intro he
    have hh := cycleMultiplier_add d c₀ z₀ (p*k-j) j
    rw [show p*k-j+j=p*k by omega,hmN,he,mul_zero] at hh
    exact one_ne_zero hh
  exact all_phase_directed_limit hzN hmj hCto hZto hZturn hδ
    (Eventually.of_forall (fun _=>Complex.exp_ne_zero _)) hLim

end GeneralMultibrot.UnboundedAllPhaseDirectedLimit

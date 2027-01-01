/-
Private GeneralMultibrot research development.
Complete actual visit Sat assembly: genuine marked log branch,
physical center Frame, actual child parameter chart, and true
critical phase relabeling. No separate near-ratio or return law premise.
-/
module
public import GeneralMultibrot.UnboundedActualCycNearRatio
public import GeneralMultibrot.UnboundedActualCycAssembly
public import GeneralMultibrot.UnboundedActualCriticalPhaseZero
public import GeneralMultibrot.ActualVisitSatelliteData
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedActualSatelliteFromFrame
open UnboundedCuspTheory (CuspDegree)
open UnboundedActualCycLabels UnboundedMarkedMultiplierCover
open UnboundedActualCenterFrame UnboundedActualCycNearRatio
open UnboundedActualCycAssembly UnboundedActualCriticalPhaseZero
open ActualVisitSatelliteData
variable [Deg : CuspDegree]
set_option maxHeartbeats 1800000

/-- A fixed sufficiently small physical multiplier radius can be used
for every actual satellite with uniform center-frame bound. -/
theorem actual_satellite_from_frame {C₁ : ℝ} (hC₁ : 1≤C₁) :
    ∃ ε₀ : ℝ,0<ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε≤ε₀ → ∀ r : ℝ, 0 ≤ r → r<1 → 
      ∃ K : ℝ,0<K ∧ ∀ {p k h : ℕ},2≤k → ∀ {c₀ z₀ c : ℂ},
        ExactPeriodicPoint Deg.d c₀ z₀ p → IsPrimitiveRoot (cycleMultiplier Deg.d c₀ z₀ p) k → 
        ∀ {C Z O ψ : ℂ → ℂ} (A : HyperbolicMultiplierChart Deg.d (p*k) c),
        AnalyticOnNhd ℂ C (logHalfPlane (2*ε)) → AnalyticOnNhd ℂ Z (logHalfPlane (2*ε)) → 
        p∣h → p*k∣k*h → (∀ j : ℕ, 0 < j  →  j < k  →  ¬ p*k∣j*h) → 
        (∀ s∈logHalfPlane (2*ε),ExactPeriodicPoint Deg.d (C s) (Z s) (p*k) ∧
          cycleMultiplier Deg.d (C s) (Z s) (p*k)=1+Complex.exp s ∧
          C (s+logTurn)=C s ∧ Z (s+logTurn)=orbitPoint Deg.d (C s) (Z s) h) → 
        Tendsto C (comap Complex.re atBot) (𝓝 c₀) → Tendsto Z (comap Complex.re atBot) (𝓝 z₀) → 
        (∀ j < p*k,∀ x : ℂ,Tendsto (fun s : ℂ=>
          let z := orbitPoint Deg.d (C s) (Z s) j
          let δ := orbitPoint Deg.d (C s) (Z (s+logTurn)) j-z
          let y := z+δ*x
          (orbitPoint Deg.d (C s) y (p*k)-y)/(δ*Complex.exp s))
          (comap re atBot)
          (𝓝 (UnboundedDirectedParabolicLimit.directedPetal k (Complex.exp (logTurn/(k:ℂ))) x))) → 
        AnalyticOnNhd ℂ O (ball 0 1) → 
        (∀ ζ∈ball (0:ℂ) 1,ExactPeriodicPoint Deg.d (A.ψ ζ) (O ζ) (p*k)) → 
        A.ψ (r:ℂ)=C (Real.log ε+Real.pi*Complex.I) → O (r:ℂ)=Z (Real.log ε+Real.pi*Complex.I) → 
        DifferentiableOn ℂ ψ (ball (1:ℂ) ε) → 
        (∀ s∈logHalfPlane ε,C s=ψ (1+Complex.exp s)) → 
        (∀ μ∈ball (1:ℂ) ε,‖ψ μ‖≤3) → ψ 1=c₀ → 
        ∀ F : Frame C₁,F.n=p*k → (h:ℤ)=F.h → 
        (∃ a : ℤ,∀ i,F.w i=mark Deg.d (p*k) A.ψ O (i+a) 0) → 
        ∃ Y : Visits.Sat K (Real.log ε),Y.n=p*k ∧ Y.k=k ∧ Y.h=h ∧ Y.c=C ∧ Y.ψ=ψ ∧
          ∃ j : ℕ,j<p*k ∧ ∀ i,Y.w i=mark Deg.d (p*k) C Z (i+j) := by
  obtain ⟨η,hη,hCyc⟩ := actual_cyc_from_marked_log
  obtain ⟨δ,hδ,hSat⟩ := actual_visit_satellite_data
  let ε₀ := min (1/2:ℝ) (min η (δ/4))
  have hε₀ : 0<ε₀ := by unfold ε₀;positivity
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε hεle r hr hr1
  have hε1 : ε<1 := lt_of_le_of_lt (hεle.trans (min_le_left _ _)) (by norm_num)
  have hεη : ε≤η := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεδ : ε≤δ/4 := hεle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨K,hK,hNear⟩ := actual_uniform_frame_log_ratio hC₁ hε hε1 hr hr1
  refine ⟨K,hK,?_⟩
  intro p k h hk c₀ z₀ c hz hξ C Z O ψ A hC hZ hph hkh hord hData hCto hZto hDir hO hOm hA hOa hψ hc hnorm hroot F hFn hFh hFw
  have hsub : logHalfPlane ε⊆logHalfPlane (2*ε) := by
    intro s hs
    change s.re<Real.log (2*ε)
    exact lt_trans hs (Real.log_lt_log hε (by linarith))
  have hN := hNear hk hz hξ A hC hZ hph hkh hData hCto hZto hO hOm hA hOa F hFn hFh hFw
  obtain ⟨W,hn,hkW,hhW,hcW,hwW⟩ := hCyc hk hz hε hεη C Z (hC.mono hsub) (hZ.mono hsub) hkh hord
    (fun s hs=>hData s (hsub hs)) hN hDir
  obtain ⟨V,hnV,hkV,hhV,hcV,hwV,hPhase⟩ := actual_cyc_critical_zero W
  have hψ' : DifferentiableOn ℂ ψ (ball 1 (Real.exp (Real.log ε))) := by rwa [Real.exp_log hε]
  have hnorm' : ∀ μ∈ball (1:ℂ) (Real.exp (Real.log ε)),‖ψ μ‖≤3 := by rwa [Real.exp_log hε]
  have hroot' : ∃ z : ℂ,orbitPoint Deg.d (ψ 1) z V.n=z ∧ cycleMultiplier Deg.d (ψ 1) z V.n=1 := by
    refine ⟨z₀,?_⟩
    rw [hroot,hnV,hn,cycleMultiplier_period_mul hz.periodic,hξ.pow_eq_one]
    exact ⟨(show IsPeriodicPt (criticalIter Deg.d c₀) p z₀ from hz.periodic.2).mul_const k,rfl⟩
  obtain ⟨Y,hY,hYψ⟩ := hSat (by rwa [Real.exp_log hε]) V ψ hψ'
    (fun s hs=>by rw [hcV,hcW];exact hc s hs) hnorm' hPhase hroot'
  refine ⟨Y,by rw [show Y.n=V.n from congrArg (fun X : UnboundedNearRoot.Cyc K (Real.log ε)=>X.n) hY,hnV,hn],
    by rw [show Y.k=V.k from congrArg (fun X : UnboundedNearRoot.Cyc K (Real.log ε)=>X.k) hY,hkV,hkW],
    by rw [show Y.h=V.h from congrArg (fun X : UnboundedNearRoot.Cyc K (Real.log ε)=>X.h) hY,hhV,hhW],
    by rw [show Y.c=V.c from congrArg (fun X : UnboundedNearRoot.Cyc K (Real.log ε)=>X.c) hY,hcV,hcW],hYψ,?_⟩
  obtain ⟨j,hj,hjW⟩ := hwV
  refine ⟨j,by rwa [hn] at hj,fun i=>?_⟩
  have hYw : Y.w=V.w := congrArg (fun X : UnboundedNearRoot.Cyc K (Real.log ε)=>X.w) hY
  rw [hYw,hjW i,hwW]

end GeneralMultibrot.UnboundedActualSatelliteFromFrame

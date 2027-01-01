/- Uniform genuine named satellite geometry for parameter-ray profiles:
actual Full, both genuine characteristic rays and wake, true
reciprocal parent/child sides and all derivative comparisons. -/
module
public import GeneralMultibrot.UnboundedActualPhysicalFull
public import GeneralMultibrot.ActualSatelliteCenterWakeRecord
public import GeneralMultibrot.ParamRayConnectorModel
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualNamedSatelliteFull
open UnboundedCuspTheory (CuspDegree)
open UnboundedActualNamedSatelliteVertices UnboundedActualPhysicalFull
open UnboundedActualCenterFrame UnboundedActualCenterWind CenterContactDynamics
open UnboundedActualCenterCuspFamily CenterPhaseDynamics UnboundedActualCycLabels
open UnboundedNearRoot UnboundedNearRoot.Cyc
open ActualParameterBoettcher ActualDynamicalBoettcher ParameterRaysCore
open ActualParamRayExterior ActualSatelliteCenterWakeRecord ActualDynamicalRayOrder ActualRayReturnOrder
open ParamRays ActualLogRayDepth UnboundedParameterChart
set_option maxHeartbeats 1900000

/-- The actual geometric objects in the root parameter-profile theorem
exist uniformly for genuine named attachments. Only the upper bound
on depth of entry into their physical based disks remains to be
proved quantitatively; it is not hidden in these objects. -/
theorem actual_uniform_named_satellite_full {d : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {Φ : ℂ→ℂ} (hExt : ExtMap hd Φ) :
    letI : CuspDegree := ⟨d,hd⟩
    ∃ ε K C₁ C₂ B RT ρ l M t : ℝ,
      0<ε∧ε<1/2∧0<K∧1≤C₁∧1≤C₂∧0<B∧0<RT∧0<ρ∧0<l∧0<M∧ε<t∧t≤ρ/8 ∧
      ∀ p k : ℕ,2≤k → ∀ cPar c : ℂ,cPar∈attractingPeriodLocus d p → IsCenter d c (p*k) →
      ∀ APar : HyperbolicMultiplierChart d p cPar,∀ A : HyperbolicMultiplierChart d (p*k) c,
      ∀ FPar F : ℂ→ℂ,ContinuousOn FPar (closedBall (0:ℂ) 1) → EqOn FPar APar.ψ (ball 0 1) →
      ContinuousOn F (closedBall (0:ℂ) 1) → EqOn F A.ψ (ball 0 1) → InjOn F (closedBall 0 1) →
      F 1∈closure (connectedComponentIn (hyperbolicLocus d) c) →
      ∀ ζ : ℂ,‖ζ‖=1 → IsPrimitiveRoot (ζ^(d-1)) k → F 1=FPar ζ →
      ∀ U : ℝ,1≤U →
      ∃ X : Full K (Real.log ε),X.n=p*k∧X.k=k∧X.U=U∧X.Y.ψ 1=F 1∧X.Y.ψ 0=c ∧
        (∃ j : ℕ,j<k ∧ X.Y.h=p*j ∧ (ζ^(d-1))^j=Complex.exp (UnboundedMarkedMultiplierCover.logTurn/(k:ℂ))) ∧
        Lem2 X ‖deriv A.ψ 0‖ C₂ B RT ∧
        (∀ v : ℂ,RT<‖v‖→v.im<0→coord X.Y.ψ v∈connectedComponentIn (hyperbolicLocus d) c) ∧
        (∃ P : ℂ→ℂ,EqOn X.Y.ψ P (ball 1 ε)∧AnalyticOnNhd ℂ P (ball 1 ρ)∧P 1=F 1∧
          (∀ μ : ℂ,‖μ-1‖≤ρ/8 → l*‖deriv A.ψ 0‖≤‖deriv P μ‖ ∧ ‖deriv P μ‖≤M*‖deriv A.ψ 0‖)∧
          (∀ x∈closedBall (1:ℂ) t,∀ y∈closedBall (1:ℂ) t,
            l/2*‖deriv A.ψ 0‖*‖x-y‖≤‖P x-P y‖ ∧ ‖P x-P y‖≤M*‖deriv A.ψ 0‖*‖x-y‖) ∧
          InjOn P (closedBall (1:ℂ) t)) ∧
        (∃ a b : ℝ,Par X Φ a b∧Wk X Φ a b c) ∧
      ∃ D : Disks X.sat, ∃ Fm : Frame C₁, ∃ j : ℕ,j<p*k∧Fm.k=k∧Fm.nm=p ∧
        ((Fm.S:Set ℂ)=centerMarks d c) ∧
        (∀ i : ℤ,Fm.w i=orbitPoint d c 0 (idx (p*k) i))∧
        (∀ i : ℤ,D.cov i=Fm.P (i+j)) ∧
        (∀ i : ℤ,D.W i 0=orbitPoint d c 0 (idx (p*k) i)) ∧
        (∀ i : ℤ,D.B i 0∈phaseContacts d c (p*k) (idx (p*k) (i+j))) ∧
        (∀ i,X.θ i∈landingAngles d hd c (D.B i 0)) ∧
        (∀ i τ ζ,X.R.diskPt i τ ζ=logRay d hd (A.ψ ζ) (dp (X.θ i) τ)) ∧
        ∃ (G:MarkedPhaseFamily d (k*p) c) (T:ℤ→CuspTuple),
          (∀i,GoodCusp d (k*p) c G (idx (k*p) i) (Fm.P i) (T i))∧
          (∀i,Fm.F i=G.H (idx (k*p) i))∧
          (∀i,(T i).η=Fm.η i ∧ (T i).y=Fm.y i ∧ (T i).τ=Fm.τ i) := by
  letI : CuspDegree := ⟨d,hd⟩
  obtain ⟨ε,K,ρ,l,M,t,C₂,B,RT,C₁,σ,hC₁,hσ,hε,hε1,hK,hρ,hερ,hl,hM,ht,htρ,hεt,hC₂,hB,hRT,hNamed⟩ :=
    actual_uniform_named_satellite_vertices hd E hE
  refine ⟨ε,K,C₁,C₂,B,RT,ρ,l,M,t,hε,hε1,hK,hC₁,hC₂,hB,hRT,hρ,hl,hM,hεt,htρ,?_⟩
  intro p k hk cPar c hcPar hc APar A FPar F hFPar hEqPar hF hEq hFInj hCl ζ hζ hPrim hAttach U hU
  obtain ⟨Y,hYn,hYk,hY1,hY0,hYcont,hYimage,hTurn,hYDer,hYC,hYPar,
    P,hYP,hP,hP1,hDer,hLip,hPInj,hPow,V,β,hβ,hβP,hβμ,hα0,hSame,hRad,
    Fm,hFmk,hFmp,hFmW,hFmS,hFmC,G,T,hT,hGF,hTau⟩ :=
    hNamed p k hk cPar c hcPar hc APar A FPar F hFPar hEqPar hF hEq hFInj hCl ζ hζ hPrim hAttach
  have hp : 0<p := by
    by_contra! hh
    have h0 : p=0 := by omega
    have hn := hc.1
    rw [h0,zero_mul] at hn
    exact (lt_irrefl _ hn)
  have hCenter : A.center=c := (A.center_unique hd (mem_connectedComponentIn (hc.hasAttractingCycle hd))
    ((attractingMultiplier_eq_of_exact_attracting hd hc (by rw [hc.multiplier_zero hd,norm_zero];norm_num)).trans
      (hc.multiplier_zero hd))).symm
  have hY0' : Y.ψ 0=A.ψ 0 := by rwa [A.ψ_zero,hCenter]
  have hβPrim : IsPrimitiveRoot (cycleMultiplier d (F 1) (β 1) p) k := hβμ.symm ▸ hPrim
  obtain ⟨X,hXY,hXU,D,j,hj,hCov,hDW,hDB,hθ,hR⟩ :=
    actual_full_disks_from_named_vertices hε hε1.le hσ hp hk E hE hc hCl A hF hEq hFInj rfl Y hYn V
      hYcont hYimage hY1 hY0' hYP hPow hβ hβP hβPrim hα0 hSame hRad Fm hFmS
      (by change ∀ i : ℤ,Fm.P i 0∈phaseContacts d c (p*k) (idx (p*k) i);rw [mul_comm p k];exact hFmC) U hU
  have hXn : X.n=p*k := by change X.Y.n=_;rw [hXY,hYn]
  have hXk : X.k=k := by change X.Y.k=_;rw [hXY,hYk]
  have hX1 : X.Y.ψ 1=F 1 := by rwa [hXY]
  have hX0 : X.Y.ψ 0=c := by rwa [hXY]
  have hXInj : InjOn X.Y.ψ (ball 1 (Real.exp (Real.log ε))) := by
    rw [hXY,Real.exp_log hε]
    exact (hPInj.mono (fun μ hμ=>ball_subset_closedBall (ball_subset_ball hεt.le hμ))).congr hYP.symm
  have hXc : ContinuousOn X.Y.ψ (ball 0 1) := by rwa [hXY]
  have hXi : X.Y.ψ '' ball 0 1⊆A.ψ '' ball 0 1 := by rwa [hXY]
  have hXβ : ExactPeriodicPoint d (X.Y.ψ 1) (β 1) p := by rw [hXY];exact hβP 1 (mem_ball_self hε)
  have hXξ : IsPrimitiveRoot (cycleMultiplier d (X.Y.ψ 1) (β 1) p) k := hX1.symm ▸ hβPrim
  obtain ⟨a,b,hPar,hWake⟩ := actual_named_satellite_par_wk X hExt E hE hk hXn A
    (hX1.symm ▸ hCl) hXβ hXξ hXInj hXc hXi (by rw [hXY];exact hY0')
  have hLem2 : Lem2 X ‖deriv A.ψ 0‖ C₂ B RT := by
    refine ⟨norm_pos_iff.2 (A.ψ_deriv_ne 0 (mem_ball_self one_pos)),?_,?_,?_⟩
    · intro μ hμ
      rw [hXY]
      exact (hYDer μ (by rwa [Real.exp_log hε] at hμ)).1
    · intro μ hμ
      rw [hXY]
      exact (hYDer μ (by rwa [Real.exp_log hε] at hμ)).2
    · intro v hv hv'
      have h := hYPar v hv hv'
      rw [hXY]
      exact attracting_mem_multibrotSet hd (connectedComponentIn_subset _ _ h)
  refine ⟨X,hXn,hXk,hXU,hX1,hX0,by rwa [hXY],hLem2,?_,?_,⟨a,b,hPar,hCenter ▸ hWake⟩,
    D,Fm,j,hj,hFmk,hFmp,hFmS,?_,hCov,hDW,hDB,hθ,hR,G,T,hT,hGF,hTau⟩
  · intro v hv hv'
    rw [hXY]
    exact hYC v hv hv'
  · exact ⟨P,by rwa [hXY],hP,hP1,hDer,hLip,hPInj⟩
  · simpa only [mul_comm p k] using hFmW

end GeneralMultibrot.UnboundedActualNamedSatelliteFull

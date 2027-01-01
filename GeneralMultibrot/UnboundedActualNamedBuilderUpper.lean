/- Uniform genuine named satellite geometry for parameter-ray profiles:
actual Full, both genuine characteristic rays and wake, true
reciprocal parent/child sides and all derivative comparisons. -/
module
public import GeneralMultibrot.UnboundedActualNamedBuilder
public import GeneralMultibrot.UnboundedActualPhysicalFull
public import GeneralMultibrot.UnboundedActualShortestSiblingPair
public import GeneralMultibrot.ParamRayConnectorModel
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualNamedBuilderUpper
open UnboundedCuspTheory (CuspDegree)
open UnboundedActualNamedSatelliteVertices UnboundedActualPhysicalFull
open UnboundedActualCenterFrame UnboundedActualCenterWind CenterContactDynamics
open UnboundedActualCenterCuspFamily CenterPhaseDynamics UnboundedActualCycLabels
open UnboundedNearRoot UnboundedNearRoot.Cyc
open ActualParameterBoettcher ActualDynamicalBoettcher ParameterRaysCore
open ActualParamRayExterior UnboundedActualShortestSiblingPair ActualDynamicalRayOrder ActualRayReturnOrder
open ParamRays ActualLogRayDepth UnboundedParameterChart
set_option maxHeartbeats 1900000

/-- A uniform true named Full constructor retaining the physical image
and continuity of its patched multiplier disk. -/
def NamedBuilderUpper {d:ℕ}(hd:2≤d)(Φ:ℂ→ℂ)(ε K C₁ C₂ B RT ρ l M t:ℝ):Prop:=
    letI : CuspDegree := ⟨d,hd⟩
      ∀ p k : ℕ,2≤k → ∀ cPar c : ℂ,cPar∈attractingPeriodLocus d p → IsCenter d c (p*k) →
      ∀ APar : HyperbolicMultiplierChart d p cPar,∀ A : HyperbolicMultiplierChart d (p*k) c,
      ∀ FPar F : ℂ→ℂ,ContinuousOn FPar (closedBall (0:ℂ) 1) → EqOn FPar APar.ψ (ball 0 1) →
      ContinuousOn F (closedBall (0:ℂ) 1) → EqOn F A.ψ (ball 0 1) → InjOn F (closedBall 0 1) →
      F 1∈closure (connectedComponentIn (hyperbolicLocus d) c) →
      ∀ ζ : ℂ,‖ζ‖=1 → IsPrimitiveRoot (ζ^(d-1)) k → F 1=FPar ζ →
      ∀ U : ℝ,1≤U →
      ∃ X : Full K (Real.log ε),X.n=p*k∧X.k=k∧X.U=U∧X.Y.ψ 1=F 1∧X.Y.ψ 0=c ∧
        ContinuousOn X.Y.ψ (ball 0 1)∧X.Y.ψ '' ball 0 1⊆A.ψ '' ball 0 1∧
        (∀ J:ℝ,0<J→(sJ J).re<Real.log ε→X.Y.ψ (Real.exp (-1/J))=A.ψ (diskRad J))∧
        (∃ j : ℕ,j<k ∧ X.Y.h=p*j ∧ (ζ^(d-1))^j=Complex.exp (UnboundedMarkedMultiplierCover.logTurn/(k:ℂ))) ∧
        (∃ p' b, X.Y.n=X.Y.k*p'∧ExactPeriodicPoint d (X.Y.ψ 1) b p'∧
          IsPrimitiveRoot (cycleMultiplier d (X.Y.ψ 1) b p') X.Y.k) ∧
        Lem2 X ‖deriv A.ψ 0‖ C₂ B RT ∧
        (∀ v : ℂ,RT<‖v‖→B<v.im→coord X.Y.ψ v∈connectedComponentIn (hyperbolicLocus d) cPar) ∧
        (∀ v : ℂ,RT<‖v‖→v.im<0→coord X.Y.ψ v∈connectedComponentIn (hyperbolicLocus d) c) ∧
        (∃ P : ℂ→ℂ,EqOn X.Y.ψ P (ball 1 ε)∧AnalyticOnNhd ℂ P (ball 1 ρ)∧P 1=F 1∧
          (∀ μ : ℂ,‖μ-1‖≤ρ/8 → l*‖deriv A.ψ 0‖≤‖deriv P μ‖ ∧ ‖deriv P μ‖≤M*‖deriv A.ψ 0‖)∧
          (∀ x∈closedBall (1:ℂ) t,∀ y∈closedBall (1:ℂ) t,
            l/2*‖deriv A.ψ 0‖*‖x-y‖≤‖P x-P y‖ ∧ ‖P x-P y‖≤M*‖deriv A.ψ 0‖*‖x-y‖) ∧
          InjOn P (closedBall (1:ℂ) t)) ∧
        (∃ a b : ℝ,Par X Φ a b∧Wk X Φ a b c∧
          (∀ m : ℤ,(d:ℝ)^(X.n-1)*b-(d:ℝ)^(X.n-1)*a≠m→b-a≤|(d:ℝ)^(X.n-1)*b-(d:ℝ)^(X.n-1)*a-m|)) ∧
      ∃ D : Disks X.sat, ∃ Fm : Frame C₁, ∃ j : ℕ,j<p*k∧Fm.k=k∧Fm.nm=p ∧
        ((Fm.S:Set ℂ)=centerMarks d c) ∧
        (∀ i:ℤ,Fm.P i 0∈phaseContacts d c (p*k) (idx (p*k) i))∧
        (∀ i : ℤ,Fm.w i=orbitPoint d c 0 (idx (p*k) i))∧
        (∀ i : ℤ,D.cov i=Fm.P (i+j)) ∧
        (∀ i : ℤ,D.W i 0=orbitPoint d c 0 (idx (p*k) i)) ∧
        (∀ i : ℤ,D.B i 0∈phaseContacts d c (p*k) (idx (p*k) (i+j))) ∧
        (∀ i,X.θ i∈landingAngles d hd c (D.B i 0)) ∧
        (∀ i τ ζ,X.R.diskPt i τ ζ=logRay d hd (A.ψ ζ) (dp (X.θ i) τ)) ∧
        ∃ (G:MarkedPhaseFamily d (k*p) c) (T:ℤ→CuspTuple),
          (∀i,GoodCusp d (k*p) c G (idx (k*p) i) (Fm.P i) (T i))∧
          (∀i,Fm.F i=G.H (idx (k*p) i))∧
          (∀i,(T i).η=Fm.η i ∧ (T i).y=Fm.y i ∧ (T i).τ=Fm.τ i)

/-- The same named construction, retaining geometry needed when choosing
both a parent and its nearer sibling at the same uniform constants. -/
theorem actual_uniform_named_builder_upper {d : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {Φ : ℂ→ℂ} (hExt : ExtMap hd Φ) :
    ∃ ε K C₁ C₂ B RT ρ l M t : ℝ,
      0<ε∧ε<1/2∧0<K∧1≤C₁∧1≤C₂∧0<B∧0<RT∧0<ρ∧0<l∧0<M∧ε<t∧t≤ρ/8 ∧
      NamedBuilderUpper hd Φ ε K C₁ C₂ B RT ρ l M t := by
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
  obtain ⟨a,b,hPar,hWake,hShort⟩ := actual_named_satellite_shortest_par_wk X hExt E hE hk hXn A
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
  refine ⟨X,hXn,hXk,hXU,hX1,hX0,(by rwa [hXY]),(by rwa [hXY]),(by rwa [hXY]),by rwa [hXY],⟨p,β 1,by change X.n=X.k*p; rw [hXn,hXk,mul_comm],hXβ,by change IsPrimitiveRoot _ X.k; rwa [hXk]⟩,hLem2,?_,?_,?_,⟨a,b,hPar,hCenter ▸ hWake,hShort⟩,
    D,Fm,j,hj,hFmk,hFmp,hFmS,(by simpa only [mul_comm p k] using hFmC),?_,hCov,hDW,hDB,hθ,hR,G,T,hT,hGF,hTau⟩
  · intro v hv hv'
    rw [hXY]
    exact hYPar v hv hv'
  · intro v hv hv'
    rw [hXY]
    exact hYC v hv hv'
  · exact ⟨P,by rwa [hXY],hP,hP1,hDer,hLip,hPInj⟩
  · simpa only [mul_comm p k] using hFmW


/-- Drop only the supplementary actual parent-side field. -/
theorem NamedBuilderUpper.toBase {d:ℕ}{hd:2≤d}{Φ:ℂ→ℂ}{ε K C₁ C₂ B RT ρ l M t:ℝ}
    (h:NamedBuilderUpper hd Φ ε K C₁ C₂ B RT ρ l M t):
    UnboundedActualNamedBuilder.NamedBuilder hd Φ ε K C₁ C₂ B RT ρ l M t:=by
  letI:CuspDegree:=⟨d,hd⟩
  intro p k hk cPar c hcPar hc APar A FPar F hFPar hEqPar hF hEq hFInj hCl ζ hζ hPrim hAttach U hU
  obtain ⟨X,hN,hk,hU,hOne,hZero,hCont,hImg,hRad,hTurn,hCyc,hLem,hUpper,hRest⟩:=h p k hk cPar c hcPar hc APar A FPar F hFPar hEqPar hF hEq hFInj hCl ζ hζ hPrim hAttach U hU
  exact ⟨X,hN,hk,hU,hOne,hZero,hCont,hImg,hRad,hTurn,hCyc,hLem,hRest⟩

end GeneralMultibrot.UnboundedActualNamedBuilderUpper

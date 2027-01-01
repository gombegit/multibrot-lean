/- Uniform noncenter multiplier data on the literal common
operating Tan. The common distortion bound is chosen before any
j or nearby q. The actual sample frame and hybrid mark—not an
abstract leaf assumption—are retained. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveUniformMatedMultiplierSamples
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveUniformMatedMultiplierSamples
namespace GeneralMultibrot.ActualPrimitiveUniformMatedMultiplierFamily
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_uniform_mated_multiplier_family
    {d:ℕ}(hd:2≤d)
    {ρ₀ σ b₀ M₀:ℝ}(hρ0:0≤ρ₀)(hσ0:(1:ℝ)/2<σ)(hσ1:σ<1)(hσρ:ρ₀<σ^d)
    (hb₀:0<b₀)(hM₀:0<M₀)
    {y:ℕ→ℂ}(hy:∀j,y j∈multibrotSet d)(hy0:∀j,y j≠0)
    {p:ℕ→ℕ}{w:ℕ→ℂ}(hp:∀j,ExactPeriodicPoint d (y j) (w j) (p j))
    (hAtt:∀j,‖cycleMultiplier d (y j) (w j) (p j)‖<1)
    (hMul0:∀j,cycleMultiplier d (y j) (w j) (p j)≠0)
    {X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)(hXb:Bornology.IsBounded X)
    (q:ℕ→Tan d X)(L:∀j,Frame d (fn (q j)))(hUX:∀j,closure (L j).U⊆X)
    (hBound:∀j z,z∈closure (L j).U→‖(L j).target.ψ z‖≤ρ₀)
    (hSource:∀j,b₀≤‖deriv (L j).source.φ 0‖)
    (hTarget:∀j α,α∈closedBall (0:ℂ) (1/2)→‖deriv (L j).target.φ α‖≤M₀)
    {H:ℕ→ℂ≃ₜℂ}{βH:ℕ→BeltramiCoeff}(hH:∀j,IsQCAnalytic (H j) (βH j))
    (hH0:∀j,H j 0=0)(hMap:∀j,H j ''filledJuliaSet d (y j)=fill (L j))
    (hHAE:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d (y j)→DifferentiableAt ℂ (H j) z)
    (hConj:∀j,EqOn (fn (q j)) (conjugateIter d (y j) (H j)) X):
    ∃Δ≥1,∃μ:ℕ→Tan d X→ℂ,
      (∀j,AnalyticAt ℂ (μ j) (q j)∧fderiv ℂ (μ j) (q j)≠0)∧
      (∀j,μ j (q j)=cycleMultiplier d (y j) (w j) (p j))∧
      (∀j,∀ᶠ q' in 𝓝 (q j),μ j q'=μ j (q j)→
        ∃T:Frame d (fn q'),T.U⊆(L j).U∧
        ∃a:ℂ,a∈multibrotSet d∧
        (∃w':ℂ,PeriodicPointOfPeriod d a w' (p j)∧cycleMultiplier d a w' (p j)=μ j (q j))∧
        ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
          J ''fill T=filledJuliaSet d a∧
          (∀ᵐ z:ℂ,z∈fill T→DifferentiableAt ℂ J z)∧
          ∀z,greenPotential d a (J z)<1/(d:ℝ)→z∈T.U∧J (fn q' z)=criticalIter d a (J z)):=by
  obtain ⟨Δ,hΔ,hSamples⟩:=actual_uniform_mated_noncenter_multiplier_samples hd
    hρ0 hσ0 hσ1 hσρ hb₀ hM₀
  have hEach(j:ℕ):∃mu:Tan d X→ℂ,AnalyticAt ℂ mu (q j)∧
      mu (q j)=cycleMultiplier d (y j) (w j) (p j)∧fderiv ℂ mu (q j)≠0∧
      ∀ᶠ q' in 𝓝 (q j),mu q'=mu (q j)→
        ∃T:Frame d (fn q'),T.U⊆(L j).U∧
        ∃a:ℂ,a∈multibrotSet d∧
        (∃w':ℂ,PeriodicPointOfPeriod d a w' (p j)∧cycleMultiplier d a w' (p j)=mu (q j))∧
        ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
          J ''fill T=filledJuliaSet d a∧
          (∀ᵐ z:ℂ,z∈fill T→DifferentiableAt ℂ J z)∧
          ∀z,greenPotential d a (J z)<1/(d:ℝ)→z∈T.U∧J (fn q' z)=criticalIter d a (J z):=by
    obtain ⟨mu,hMuA,hMuEq,hMuN,hS⟩:=hSamples (hy j) (hy0 j) (hp j) (hAtt j) (hMul0 j)
      hX hX0 hXb (q j) (L j) (hUX j) (hBound j) (hSource j) (hTarget j)
      (hH j) (hH0 j) (hMap j) (hHAE j) (hConj j)
    refine ⟨mu,hMuA,hMuEq,hMuN,?_⟩
    filter_upwards[hS] with q' hq' he
    obtain ⟨T,hTU,hTV,hT0,a,ha,hMul,J,β,hJ,hJK,hJ0,hJMap,hJAE,hJC⟩:=hq' he
    exact ⟨T,hTU,a,ha,hMul,J,β,hJ,hJK,hJ0,hJMap,hJAE,hJC⟩
  choose μ hμA hμEq hμN hSample using hEach
  exact ⟨Δ,hΔ,μ,(fun j=>⟨hμA j,hμN j⟩),hμEq,hSample⟩
end GeneralMultibrot.ActualPrimitiveUniformMatedMultiplierFamily

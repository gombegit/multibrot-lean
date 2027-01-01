/- Actual quantitative Lemma 7.3(c): uniform buffered scale over the
true all-puncture parameter region, with the source subexponential
bound, independently of all periods. -/
module
public import GeneralMultibrot.UnboundedMovingFilledScaleChain
public import GeneralMultibrot.UnboundedMovingGrowth
public import GeneralMultibrot.UnboundedMovingActualPi
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedMovingScaleChain GeneralMultibrot.UnboundedMovingGrowth
open GeneralMultibrot.UnboundedMovingNavigation GeneralMultibrot.UnboundedMovingGoodMark
open GeneralMultibrot.UnboundedMovingActualMoved GeneralMultibrot.UnboundedMarkedMultiplierCover
open GeneralMultibrot.UnboundedMovingFilledScaleChain
namespace GeneralMultibrot.UnboundedMovingFilledRegionScale
set_option maxHeartbeats 1500000

/-- The exact physical ScaleAt and uniformly subexponential scale
budget, valid at any actual conformal parameter separated from every
inactive unit root. `Acenter` is the established center scale. -/
theorem actual_uniform_filled_region_scale {d:ℕ}(hd:2≤d){Cξ e Acenter:ℝ}(hCξ:1≤Cξ)(he:0<e)(hAcenter:1≤Acenter):
    ∃ r A C':ℝ,∃ M:ℕ,0<r∧r≤1/2∧1≤A∧32≤C'∧
    ∀{p k:ℕ}(hp:0<p)(hk:2≤k)
    {Ψ B Z0:ℂ→ℂ}(hΨ:AnalyticOnNhd ℂ Ψ (ball 0 (1+e)))(hB:AnalyticOnNhd ℂ B (ball 0 (1+e)))
    (hBP:∀w∈ball (0:ℂ) (1+e),ExactPeriodicPoint d (Ψ w) (B w) p)
    (hZ0:AnalyticOnNhd ℂ Z0 (ball 0 1))(hZ00:Z0 0=0)
    (hZ:∀w∈ball (0:ℂ) 1,ExactPeriodicPoint d (Ψ w) (Z0 w) (p*k)∧cycleMultiplier d (Ψ w) (Z0 w) (p*k)=w^(d-1))
    (hLift:∀φ:ℂ→ℂ,AnalyticOnNhd ℂ φ (ball 0 1)→MapsTo φ (ball 0 1) (Om 1 e)→
      ∀z,GoodMark d (p*k) Ψ (φ 0) z→
      ∃Y:ℂ→ℂ,AnalyticOnNhd ℂ Y (ball 0 1)∧Y 0=z∧∀t∈ball (0:ℂ) 1,GoodMark d (p*k) Ψ (φ t) (Y t))
    (hNo:∀w∈ball (0:ℂ) (1+e),w≠0→InjOn (fun l:ℕ=>criticalOrbit d (Ψ w) l) (Iic (2*(p*k))))
    (ζ:ℂ)(hζ:IsPrimitiveRoot ζ k)
    (hOld:∀w∈ball (0:ℂ) (1+e),‖(cycleMultiplier d (Ψ w) (B w) p)⁻¹-ζ‖≤Cξ/k^2)
    (hBase:ScaleAt d k p (Ψ 0) (cycleSet d (p*k) (Ψ 0) 0) (contactLabels d p (Ψ 0) (B 0)) Acenter)
    (L δ:ℝ),1≤L→Real.log (10*k)≤L→0<δ→Real.log (1/δ)≤L→Real.exp (Real.sqrt L)^M≤k→
    ∀w:ℂ,‖w‖≤1+e/2→(∀u:ℂ,u^1=1→δ/4≤‖w-u‖)→
      ∃ A₀:ℝ,∃ z:ℂ,A≤A₀∧C'*(L*A₀)≤Real.exp (Real.sqrt L)^M∧
        GoodMark d (p*k) Ψ w z∧
        ScaleAt d k p (Ψ w) (cycleSet d (p*k) (Ψ w) z) (contactLabels d p (Ψ w) (B w)) A₀:=by
  obtain ⟨r,B₀,C,C',hr,hr1,hB₀,hC,hC',hScale⟩:=actual_uniform_filled_scale_chain hCξ
  let A:=B₀*Acenter
  have hA:1≤A:=by unfold A;nlinarith
  obtain ⟨N₀,hNav⟩:=number_of_steps (m:=1) (by norm_num) he hr hr1
  obtain ⟨M,hGrowth⟩:=growth N₀ hC (show 1≤C'*A by nlinarith)
  refine ⟨r,A,C',M,hr,hr1,hA,hC',?_⟩
  intro p k hp hk Ψ B Z0 hΨ hB hBP hZ0 hZ00 hZ hLift hNo ζ hζ hOld hBase L δ hL1 hL hδ hδL hkBig w hw hwSep
  obtain ⟨N,hN,hSteps⟩:=hNav δ L hδ hL1 hδL w hw hwSep
  let A₀:ℝ:=(C*L)^N*A
  have hA₀:A≤A₀:=le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by nlinarith))
  have hBudget:C'*(L*A₀)≤Real.exp (Real.sqrt L)^M:=by
    have h:=hGrowth L hL1 N hN
    exact le_of_eq_of_le (by unfold A₀;ring) h
  have hBase':ScaleAt d k p (Ψ 0) (cycleSet d (p*k) (Ψ 0) 0) (contactLabels d p (Ψ 0) (B 0)) (A/B₀):=by
    have heq:A/B₀=Acenter:=by unfold A;field_simp
    simpa [heq] using hBase
  obtain ⟨z,hGood,hScale⟩:=hScale hd hp hk he hΨ hB hBP hZ0 hZ00 hZ hLift hNo ζ hζ hOld A L hA hL1 hL hBase'
    N w hSteps (hBudget.trans hkBig)
  exact ⟨A₀,z,hA₀,hBudget,hGood,hScale⟩

end GeneralMultibrot.UnboundedMovingFilledRegionScale

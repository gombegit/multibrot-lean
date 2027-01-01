/- Exact actual-region scales for the single chosen filled cap cycle.
Navigation may leave the cap, but the certified cycle matching returns
the same actual puncture set, including at inactive co-roots. -/
module
public import GeneralMultibrot.UnboundedMovingFilledRegionScale
public import GeneralMultibrot.UnboundedFilledCycleMatching
public import GeneralMultibrot.UnboundedActualCaptureBasic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedMovingFilledRegionScale GeneralMultibrot.UnboundedMovingScaleChain
open GeneralMultibrot.UnboundedMovingGoodMark GeneralMultibrot.UnboundedMovingNavigation
open GeneralMultibrot.UnboundedMovingActualMoved GeneralMultibrot.UnboundedFilledCycleMatching
namespace GeneralMultibrot.UnboundedMovingFilledCapScale
set_option maxHeartbeats 1700000

theorem actual_uniform_filled_cap_scales {d:ℕ}(hd:2≤d){Cξ e Acenter:ℝ}(hCξ:1≤Cξ)(he:0<e)(hAcenter:1≤Acenter):
    ∃A C':ℝ,∃m:ℕ,1≤A∧32≤C'∧
    ∀{p k:ℕ}(hp:0<p)(hk:2≤k){η:ℂ}(hη:‖η‖=1){ε:ℝ}(hε:0<ε)(hε1:ε≤1)
    {Ψ B Z:ℂ → ℂ}(hΨ:AnalyticOnNhd ℂ Ψ (ball 0 (1+e)))(hB:AnalyticOnNhd ℂ B (ball 0 (1+e)))
    (hBP:∀w∈ball (0:ℂ) (1+e),ExactPeriodicPoint d (Ψ w) (B w) p)
    (hZ:AnalyticOnNhd ℂ Z (ball (0:ℂ) 1∪ball η ε))(hZ0:Z 0=0)
    (hZP:∀w∈ball (0:ℂ) 1∪ball η ε,ExactPeriodicPoint d (Ψ w) (Z w) (p*k)∧cycleMultiplier d (Ψ w) (Z w) (p*k)=w^(d-1))
    (hAtOne:∀x∈Om 1 e,x^(d-1)=1  →  ∀z,PeriodicPointOfPeriod d (Ψ x) z (p*k)  → 
      cycleMultiplier d (Ψ x) z (p*k)=1  →  GoodMark d (p*k) Ψ x z)
    (hMap:ball η ε⊆Om 1 e)
    (hLift:∀φ:ℂ → ℂ,AnalyticOnNhd ℂ φ (ball 0 1) → MapsTo φ (ball 0 1) (Om 1 e) → 
      ∀z,GoodMark d (p*k) Ψ (φ 0) z → ∃Y:ℂ → ℂ,AnalyticOnNhd ℂ Y (ball 0 1)∧Y 0=z∧
        ∀t∈ball (0:ℂ) 1,GoodMark d (p*k) Ψ (φ t) (Y t))
    (hNo:∀w∈ball (0:ℂ) (1+e),w≠0 → InjOn (fun l:ℕ=>criticalOrbit d (Ψ w) l) (Iic (2*(p*k))))
    (ζ:ℂ)(hζ:IsPrimitiveRoot ζ k)
    (hOld:∀w∈ball (0:ℂ) (1+e),‖(cycleMultiplier d (Ψ w) (B w) p)⁻¹-ζ‖≤Cξ/k^2)
    (hBase:ScaleAt d k p (Ψ 0) (cycleSet d (p*k) (Ψ 0) 0) (contactLabels d p (Ψ 0) (B 0)) Acenter)
    (L δ:ℝ),1≤L → Real.log (10*k)≤L → 0<δ → Real.log (1/δ)≤L → Real.exp (Real.sqrt L)^m≤k → 
    ∀w∈ball (0:ℂ) 1∪ball η ε,‖w‖≤1+e/2 → δ/4≤‖w-1‖ → 
      ∃A₀:ℝ,A≤A₀∧C'*(L*A₀)≤Real.exp (Real.sqrt L)^m∧
        ScaleAt d k p (Ψ w) (cycleSet d (p*k) (Ψ w) (Z w)) (contactLabels d p (Ψ w) (B w)) A₀:=by
  obtain ⟨r,A,C',m,hr,hr1,hA,hC',hR⟩:=actual_uniform_filled_region_scale hd hCξ he hAcenter
  refine ⟨A,C',m,hA,hC',?_⟩
  intro p k hp hk η hη ε hε hε1 Ψ B Z hΨ hB hBP hZ hZ0 hZP hAtOne hMap hLift hNo ζ hζ hOld hBase L δ hL hlog hδ hδL hkBig w hw hwN hwSep
  obtain ⟨A₀,z,hA₀,hBudget,hG,hSc⟩:=hR hp hk hΨ hB hBP (hZ.mono subset_union_left) hZ0 (fun w hw=>hZP w (Or.inl hw))
    hLift hNo ζ hζ hOld hBase L δ hL hlog hδ hδL hkBig w hwN
    (fun u hu=>by rw [pow_one] at hu;rw [hu];exact hwSep)
  have hEq:=actual_filled_good_mark_cycle_eq hd (Nat.mul_pos hp (by omega)) hη hε hε1 he hΨ hZ hZP hAtOne hMap hw hG
  rw [hEq] at hSc
  exact ⟨A₀,hA₀,hBudget,hSc⟩

end GeneralMultibrot.UnboundedMovingFilledCapScale

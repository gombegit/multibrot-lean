/- Last analytic rank transfer after the actual moving own-class
leaf fixedness. Both the rectangular nested restriction and actual
moving base points are retained. Cofinal noncenter inputs suffice;
rank at boundary is allowed zero. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMovingBoundaryNestedRank
public import GeneralMultibrot.ActualPrimitiveMultiplierLeafRankAtMostOne
public import GeneralMultibrot.ActualPrimitiveMovingLeafCofinalFixedness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMovingBoundaryNestedRank
open GeneralMultibrot.ActualPrimitiveMultiplierLeafRankAtMostOne
namespace GeneralMultibrot.ActualPrimitiveBoundaryRankFromMovingLeaves
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_boundary_rank_from_cofinal_moving_leaves
    {d:ℕ}{U W:Set ℂ}{p:Tan d U}{r C:ℝ}(hr:0<r)(hC:0≤C)
    [CompleteSpace (Tan d U)]
    (ρ:Tan d U→L[ℂ]Tan d W)
    {Pj:ℕ→Tan d U→Tan d W}{P:Tan d U→Tan d W}
    (hPj:∀j,AnalyticOnNhd ℂ (Pj j) (ball p r))
    (hP:AnalyticOnNhd ℂ P (ball p r))
    (hBd:∀j,∀q∈ball p r,‖Pj j q‖≤C)
    (hPt:∀q∈ball p r,Tendsto (fun j=>Pj j q) atTop (𝓝 (P q)))
    {pj:ℕ→Tan d U}(hLim:Tendsto pj atTop (𝓝 p))
    {μ:ℕ→Tan d U→ℂ}
    (hμ:∀ᶠ j in atTop,AnalyticAt ℂ (μ j) (pj j)∧
      ∃v:Tan d U,fderiv ℂ (μ j) (pj j) v≠0)
    (hLeaf:∀ᶠ j in atTop,∀ᶠ q in 𝓝 (pj j),μ j q=μ j (pj j)→Pj j q=ρ q):
    let D:=fderiv ℂ (fun q=>ρ q-P q) p
    D=0∨∃m:Tan d U→L[ℂ]ℂ,∃v:Tan d U,∃w:Tan d W,
      m v=1∧w≠0∧D=m.smulRight w:=by
  have hNear:∀ᶠ j in atTop,pj j∈ball p r:=hLim.eventually_mem (ball_mem_nhds _ hr)
  have hRank:∀ᶠ j in atTop,∃m:Tan d U→L[ℂ]ℂ,∃w:Tan d W,
      fderiv ℂ (fun q=>ρ q-Pj j q) (pj j)=m.smulRight w:=by
    filter_upwards[hμ,hLeaf,hNear] with j hj hfj hnj
    obtain ⟨v,hv⟩:=hj.2
    exact actual_multiplier_leaf_rank_at_most_one hj.1
      ((ρ.analyticAt _).sub (hPj j _ hnj))
      (hfj.mono fun q hq he=>sub_eq_zero.2 (hq he).symm) hv
  obtain ⟨N,hN⟩:=eventually_atTop.1 hRank
  let η(j:ℕ):ℕ:=j+N
  have hη:StrictMono η:=fun n m hnm=>by dsimp[η];omega
  exact actual_moving_boundary_rank_from_actual_leaves hr hC ρ
    (Pj:=Pj∘η) (fun j=>hPj (η j)) hP (fun j=>hBd (η j))
    (fun q hq=>(hPt q hq).comp hη.tendsto_atTop)
    (pj:=pj∘η) (hLim.comp hη.tendsto_atTop)
    (fun j=>hN (η j) (by dsimp[η];omega))

end GeneralMultibrot.ActualPrimitiveBoundaryRankFromMovingLeaves

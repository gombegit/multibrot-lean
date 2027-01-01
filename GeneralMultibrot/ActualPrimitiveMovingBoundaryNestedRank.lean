/- Derivative minors on the SAME rectangular Banach restriction and actual
common ball obtained by the moving boundary projector theorem. No
operator-norm derivative convergence is assumed. Rank≤1 remains an
explicit input at the true noncenter moving base points; the Cauchy
directional limit preserves it. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveProjectorDerivativeLimit
public import GeneralMultibrot.ActualPrimitiveNestedProjectorRankLimit
public import GeneralMultibrot.ActualPrimitiveMovingLabelScalarCompactLimit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveProjectorDerivativeLimit
open GeneralMultibrot.ActualPrimitiveNestedProjectorRankLimit
open GeneralMultibrot.ActualPrimitiveMovingLabelScalarCompactLimit
namespace GeneralMultibrot.ActualPrimitiveMovingBoundaryNestedRank
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem actual_rectangular_residual_directional_limit
    {d:ℕ}{U W:Set ℂ}{p:Tan d U}{r C:ℝ}(hr:0<r)(hC:0≤C)
    {B:ℕ→Tan d U→Tan d W}{G:Tan d U→Tan d W}
    (hB:∀j,AnalyticOnNhd ℂ (B j) (ball p r))
    (hG:AnalyticOnNhd ℂ G (ball p r))
    (hBd:∀j,∀x∈ball p r,‖B j x‖≤C)
    (hLim:∀x∈ball p r,∀z:closure W,Tendsto
      (fun j=>ActualPrimitiveNestedProjectorRankLimit.ev z (B j x)) atTop
      (𝓝 (ActualPrimitiveNestedProjectorRankLimit.ev z (G x))))
    {pj:ℕ→Tan d U}(hP:Tendsto pj atTop (𝓝 p)):
    ∀v:Tan d U,∀z:closure W,Tendsto
      (fun j=>ActualPrimitiveNestedProjectorRankLimit.ev z (fderiv ℂ (B j) (pj j) v)) atTop
      (𝓝 (ActualPrimitiveNestedProjectorRankLimit.ev z (fderiv ℂ G p v))):=by
  intro v z
  let ev:=ActualPrimitiveNestedProjectorRankLimit.ev (d:=d) z
  let f(j:ℕ):Tan d U→ℂ:=ev∘B j
  let g:Tan d U→ℂ:=ev∘G
  have hA:∀j,AnalyticOnNhd ℂ (f j) (ball p r):=fun j x hx=>(ev.analyticAt _).comp (hB j x hx)
  have hGa:AnalyticOnNhd ℂ g (ball p r):=fun x hx=>(ev.analyticAt _).comp (hG x hx)
  have hBound:∀j,∀x∈ball p r,‖f j x‖≤C:=fun j x hx=>((B j x).1.norm_coe_le_norm z).trans (hBd j x hx)
  have hT:=actual_scalar_directional_derivative_limit hr hC hA hGa hBound (fun x hx=>hLim x hx z) hP v
  have hNear:∀ᶠ j in atTop,pj j∈ball p r:=hP.eventually_mem (ball_mem_nhds _ hr)
  have hEq:∀ᶠ j in atTop,fderiv ℂ (f j) (pj j) v=ev (fderiv ℂ (B j) (pj j) v):=by
    filter_upwards[hNear] with j hj
    have h:=(ev.hasFDerivAt.comp (pj j) (hB j _ hj).differentiableAt.hasFDerivAt).fderiv
    rw[h];rfl
  have hEq0:fderiv ℂ g p v=ev (fderiv ℂ G p v):=by
    have h:=(ev.hasFDerivAt.comp p (hG p (mem_ball_self hr)).differentiableAt.hasFDerivAt).fderiv
    rw[h];rfl
  rw[←hEq0]
  exact hT.congr' hEq

theorem actual_moving_boundary_rank_from_actual_leaves
    {d:ℕ}{U W:Set ℂ}{p:Tan d U}{r C:ℝ}(hr:0<r)(hC:0≤C)
    (ρ:Tan d U→L[ℂ]Tan d W)
    {Pj:ℕ→Tan d U→Tan d W}{P:Tan d U→Tan d W}
    (hPj:∀j,AnalyticOnNhd ℂ (Pj j) (ball p r))
    (hP:AnalyticOnNhd ℂ P (ball p r))
    (hBd:∀j,∀q∈ball p r,‖Pj j q‖≤C)
    (hPt:∀q∈ball p r,Tendsto (fun j=>Pj j q) atTop (𝓝 (P q)))
    {pj:ℕ→Tan d U}(hLim:Tendsto pj atTop (𝓝 p))
    (hLeaves:∀j,∃m:Tan d U→L[ℂ]ℂ,∃w:Tan d W,
      fderiv ℂ (fun q=>ρ q-Pj j q) (pj j)=m.smulRight w):
    let D:=fderiv ℂ (fun q=>ρ q-P q) p
    D=0∨∃m:Tan d U→L[ℂ]ℂ,∃v:Tan d U,∃w:Tan d W,
      m v=1∧w≠0∧D=m.smulRight w:=by
  dsimp only
  let B(j:ℕ)(q:Tan d U):Tan d W:=ρ q-Pj j q
  let G(q:Tan d U):Tan d W:=ρ q-P q
  let C':ℝ:=‖ρ‖*(‖p‖+r)+C
  have hC':0≤C':=by dsimp[C'];positivity
  have hBan:∀j,AnalyticOnNhd ℂ (B j) (ball p r):=
    fun j q hq=>(ρ.analyticAt q).sub (hPj j q hq)
  have hGan:AnalyticOnNhd ℂ G (ball p r):=fun q hq=>(ρ.analyticAt q).sub (hP q hq)
  have hBB:∀j,∀q∈ball p r,‖B j q‖≤C':=by
    intro j q hq
    have hqn:‖q‖≤‖p‖+r:=by
      have hD:‖q-p‖<r:=by simpa[dist_eq_norm] using mem_ball.1 hq
      linarith[norm_sub_norm_le q p]
    exact (norm_sub_le _ _).trans (add_le_add ((ρ.le_opNorm q).trans
      (mul_le_mul_of_nonneg_left hqn (norm_nonneg _))) (hBd j q hq))
  have hBP:∀q∈ball p r,∀z:closure W,Tendsto
      (fun j=>ActualPrimitiveNestedProjectorRankLimit.ev z (B j q)) atTop
      (𝓝 (ActualPrimitiveNestedProjectorRankLimit.ev z (G q))):=by
    intro q hq z
    have h: Tendsto (fun j=>ρ q-Pj j q) atTop (𝓝 (ρ q-P q)):=tendsto_const_nhds.sub (hPt q hq)
    exact ((ActualPrimitiveNestedProjectorRankLimit.ev (d:=d) z).continuous.tendsto _).comp h
  exact actual_nested_rank_one_or_zero_limit hLeaves
    (actual_rectangular_residual_directional_limit hr hC' hBan hGan hBB hBP hLim)

theorem actual_moving_boundary_scalar_uniform_on_compact_disc
    {d:ℕ}{U W:Set ℂ}{p:Tan d U}{r C:ℝ}(hr:0<r)(hC:0≤C)
    (ρ:Tan d U→L[ℂ]Tan d W)(ℓ:Tan d W→L[ℂ]ℂ)
    {Pj:ℕ→Tan d U→Tan d W}{P:Tan d U→Tan d W}
    (hPj:∀j,AnalyticOnNhd ℂ (Pj j) (ball p r))
    (hP:AnalyticOnNhd ℂ P (ball p r))
    (hBd:∀j,∀q∈ball p r,‖Pj j q‖≤C)
    (hPt:∀q∈ball p r,Tendsto (fun j=>Pj j q) atTop (𝓝 (P q)))
    {V K:Set ℂ}(hV:IsOpen V)(hK:IsCompact K)(hKV:K⊆V)
    {q:ℂ→Tan d U}(hq:AnalyticOnNhd ℂ q V)(hqMap:MapsTo q V (ball p r)):
    TendstoUniformlyOn (fun j z=>ℓ (ρ (q z)-Pj j (q z)))
      (fun z=>ℓ (ρ (q z)-P (q z))) atTop K:=by
  let B(j:ℕ)(z:ℂ):ℂ:=ℓ (ρ (q z)-Pj j (q z))
  let G(z:ℂ):ℂ:=ℓ (ρ (q z)-P (q z))
  let C':ℝ:=‖ℓ‖*(‖ρ‖*(‖p‖+r)+C)
  have hC':0≤C':=by dsimp[C'];positivity
  have hAB:∀j,DifferentiableOn ℂ (B j) V:=by
    intro j z hz
    exact ((ℓ.analyticAt _).comp (((ρ.analyticAt _).comp (hq z hz)).sub
      ((hPj j _ (hqMap hz)).comp (hq z hz)))).differentiableAt.differentiableWithinAt
  have hAG:DifferentiableOn ℂ G V:=by
    intro z hz
    exact ((ℓ.analyticAt _).comp (((ρ.analyticAt _).comp (hq z hz)).sub
      ((hP _ (hqMap hz)).comp (hq z hz)))).differentiableAt.differentiableWithinAt
  have hBB:∀j z,z∈V→‖B j z‖≤C':=by
    intro j z hz
    have hqn:‖q z‖≤‖p‖+r:=by
      have he:‖q z-p‖<r:=by simpa[dist_eq_norm] using mem_ball.1 (hqMap hz)
      linarith[norm_sub_norm_le (q z) p]
    have hRB:‖ρ (q z)-Pj j (q z)‖≤‖ρ‖*(‖p‖+r)+C:=
      (norm_sub_le _ _).trans (add_le_add ((ρ.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hqn (norm_nonneg _))) (hBd j _ (hqMap hz)))
    exact (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hRB (norm_nonneg _))
  have hBP:∀z∈V,Tendsto (fun j=>B j z) atTop (𝓝 (G z)):=by
    intro z hz
    exact (ℓ.continuous.tendsto _).comp (tendsto_const_nhds.sub (hPt _ (hqMap hz)))
  exact actual_bounded_pointwise_scalar_compact hV hK hKV hC'
    (Eventually.of_forall fun j=>⟨hAB j,hBB j⟩) hAG hBP
end GeneralMultibrot.ActualPrimitiveMovingBoundaryNestedRank

/- Single fixed genuine recovered-model chart producing the exact
OO -> Weak continuation for every absolute period and coefficient
scale. Parameter sample family is not assumed connected. -/
module
public import GeneralMultibrot.ActualPrimitiveChartNorm
public import GeneralMultibrot.TauCeti.Analysis.Complex.PlaneSeparation.Inside
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Domain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology TauCeti
open scoped Classical
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveJetFreeFrameLimit
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveWeakFrameTrap
open GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualPrimitiveChartNorm
namespace GeneralMultibrot.ActualPrimitiveWeakModelChart
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- Fixed chart depends ONLY on the normalized model, before any
near-class sample, period, scale, or defining center is selected. -/
structure ModelChart (g:ℂ→ℂ)(K U:Set ℂ) where
  Q:Set ℂ
  W:Set ℂ
  H:Set ℂ
  Qopen:IsOpen Q
  Qcompact:IsCompact (closure Q)
  QJordan:IsJordanCurve (frontier Q)
  Qchart:ℂ≃ₜ↥Q
  point:ℂ
  pointQ:point∈closure Q
  pointNonzero:point≠0
  Wopen:IsOpen W
  Wcompact:IsCompact (closure W)
  Wmodel:closure W⊆U
  WQ:closure W⊆Q
  Hopen:IsOpen H
  Hconnected:IsPreconnected H
  Hcompact:IsCompact (closure H)
  HW:closure H⊆W
  core:K⊆H
  zero:0∈H
  endMark:g 0∈H
  gcont:ContinuousOn g (closure W)
  R:ℝ
  Rpos:0<R
  robust:∀G:ℂ→ℂ,(∀z∈closure W,dist (G z) (g z)≤R)→
    G 0∈H∧MapsTo G H Q∧∀z∈frontier W,G z∉Q

theorem actual_recovered_model_chart {d:ℕ}(hd:0<d){g:ℂ→ℂ}
    (L:RecoveryFrame d g)(hg:ContinuousOn g L.U)
    {K:Set ℂ}(hK:IsCompact K)(hKU:K⊆L.U)(h0:0∈K)(hg0:g 0∈K):
    Nonempty (ModelChart g K L.U):=by
  obtain ⟨Q,W,H,hQo,hQc,hQJ,hWo,hWc,hWU,hWQ,hHo,hHc,hHcomp,hHW,hKH,hH0,hHg0,hMap,hFr⟩:=
    actual_recovered_frame_fixed_traps hd L hK hKU h0 hg0
  have hQb:IsBounded Q:=hQc.isBounded.subset subset_closure
  have hDomain:IsJordanDomain Q:=⟨hQo,hQJ.isConnected_of_isOpen_of_isBounded hQo hQb,hQb,hQJ⟩
  obtain ⟨φ,hφ,hφd,-⟩:=TauCeti.riemannMapping hQo hDomain.isSimplyConnected hDomain.ne_univ
  let J:ℂ≃ₜ↥Q:=Homeomorph.unitBall.trans (hφd.toHomeomorphOfBijOn hQo hφ).symm
  have h0Q:(0:ℂ)∈Q:=hWQ (subset_closure (hHW (subset_closure hH0)))
  obtain ⟨ρ,hρ,hρQ⟩:=Metric.isOpen_iff.1 hQo 0 h0Q
  let w:ℂ:=(ρ/2:ℝ)
  have hw: w∈Q:=hρQ (by
    rw[mem_ball_zero_iff]
    change ‖((ρ/2:ℝ):ℂ)‖<ρ
    rw[Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    linarith)
  have hw0:w≠0:=by
    dsimp[w]
    exact_mod_cast (show ρ/2≠0 by positivity)
  have hG:=hg.mono hWU
  obtain ⟨R,hR,hRobust⟩:=actual_fixed_trap_robust (G:=g) hQo hWo hHo hWc hHcomp hHW hH0 hHg0 hG hMap hFr
  exact ⟨⟨Q,W,H,hQo,hQc,hQJ,J,w,subset_closure hw,hw0,hWo,hWc,hWU,hWQ,
    hHo,hHc,hHcomp,hHW,hKH,hH0,hHg0,hG,R,hR,hRobust⟩⟩

def ModelChart.nr {g:ℂ→ℂ}{K U:Set ℂ}(X:ModelChart g K U)
    (d p:ℕ)(A:ℂ→ℂ):ℂ→ℝ:=
  chartNorm d p A g (closure X.W) X.Wcompact X.gcont

def ModelChart.openClass {g:ℂ→ℂ}{K U:Set ℂ}(X:ModelChart g K U)
    (d p:ℕ)(A:ℂ→ℂ)(L:ℝ)(Uplus:Set ℂ)(a:ℂ):Set ℂ:=
  OO d p A (X.nr d p A) X.R L Uplus X.Q (closure X.W) a

/-- Full local weak chart closure with NO auxiliary hChart or hNrCont
assumption. The actual set, period, scale and center are literal. -/
theorem actual_model_chart_weak_of_closure
    {d p:ℕ}(hd:2≤d)(hp:3≤p)
    {g:ℂ→ℂ}{K U:Set ℂ}(X:ModelChart g K U)
    (A:ℂ→ℂ)(hA:Continuous A)(L:ℝ)(Uplus:Set ℂ){a c:ℂ}
    (hc:c∈closure (X.openClass d p A L Uplus a)):
    Nonempty (Weak d p A (X.nr d p A) X.R L Uplus X.Q X.H (closure X.W) a c):=by
  refine actual_weak_of_OO_closure hd hp A hA (X.nr d p A) Uplus X.Q X.W X.H
    (closure X.W) X.Qopen X.Qchart X.pointQ X.pointNonzero X.Wopen X.Hconnected
    (subset_closure.trans X.HW) subset_closure (subset_closure.trans X.WQ) X.zero ?_ ?_ hc
  · exact fun c hc=>actual_chart_norm_continuousAt d p A hA g (closure X.W) X.Wcompact X.gcont hc
  · intro c _ hn
    exact X.robust (normalizedReturn d p A c)
      ((actual_chart_norm_pointwise d p A g (closure X.W) X.Wcompact X.gcont c X.Rpos.le).1 hn)

end GeneralMultibrot.ActualPrimitiveWeakModelChart

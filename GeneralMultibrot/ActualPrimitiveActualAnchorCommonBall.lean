/- Common-ball analyticity of the actual unique critical point of a moving
holomorphic return. Its pointwise continuity is proved from a common compact
capture and uniqueness of the derivative zero, not from MRMT interior
holomorphic point evaluation or arbitrary branch choices. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveInteriorCriticalAnchor
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open GeneralMultibrot.ActualPrimitiveInteriorCriticalAnchor
namespace GeneralMultibrot.ActualPrimitiveActualAnchorCommonBall
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem actual_anchor_analytic_on_common_ball
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E]
    {P:Set E}{W K:Set ℂ}(hP:IsOpen P)(hW:IsOpen W)(hK:IsCompact K)(hKW:K⊆W)
    {F:E × ℂ→ℂ}(hF:AnalyticOnNhd ℂ F (P×ˢW))
    {d:ℕ}(hd:2≤d)(a:E→ℂ)
    (hA:∀p∈P,a p∈K)
    (hUnique:∀p∈P,∀z∈K,iteratedDeriv 1 (fun w=>F (p,w)) z=0→z=a p)
    (hOrder:∀p∈P,(∀i:ℕ,0 < i → i<d→iteratedDeriv i (fun w=>F (p,w)) (a p)=0)∧
      iteratedDeriv d (fun w=>F (p,w)) (a p)≠0):
    AnalyticOnNhd ℂ a P:=by
  intro p hp
  have hAcont:ContinuousAt a p:=by
    apply Metric.tendsto_nhds.2
    intro ε hε
    let S:=K\ball (a p) ε
    have hS:IsCompact S:=hK.diff isOpen_ball
    have hNZ:∀ᶠ q in 𝓝 p,∀z∈S,spatialJet F 1 (q,z)≠0:=by
      apply hS.eventually_forall_of_forall_eventually
      intro z hz
      have hNe:spatialJet F 1 (p,z)≠0:=by
        intro he
        rw[actual_spatial_jet_eq hW hF hp 1 z (hKW hz.1)] at he
        exact hz.2 ((hUnique p hp z hz.1 he).symm ▸ mem_ball_self hε)
      exact ((actual_spatial_jet_analytic hF 1 (p,z) ⟨hp,hKW hz.1⟩).continuousAt.tendsto).eventually_mem
        (isClosed_singleton.isOpen_compl.mem_nhds hNe)
    filter_upwards[hP.mem_nhds hp,hNZ] with q hq hz
    by_contra! hBad
    have hSqa:a q∈S:=⟨hA q hq,fun he=>not_lt_of_ge hBad (mem_ball.1 he)⟩
    have hZero:=((hOrder q hq).1 1 (by omega) (by omega))
    exact hz _ hSqa ((actual_spatial_jet_eq hW hF hq 1 _ (hKW (hA q hq))).trans hZero)
  exact actual_critical_anchor_analytic hP hW hF hp (hKW (hA p hp)) hd a hAcont rfl
    (Filter.eventually_of_mem (hP.mem_nhds hp) fun q hq=>⟨hKW (hA q hq),hOrder q hq⟩)

end GeneralMultibrot.ActualPrimitiveActualAnchorCommonBall

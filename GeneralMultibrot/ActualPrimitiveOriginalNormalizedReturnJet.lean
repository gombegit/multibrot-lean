/- Actual coefficient-normalized polynomial family has exactly
the unicritical normalized order-d germ and d-th derivative.
This follows from the genuine Tan-valued finite polynomial family,
not a separate normalization premise. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveOriginalBanachFamily
public import GeneralMultibrot.ActualPrimitiveMatedJetNormalization
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Asymptotics Polynomial
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveCenterRadius GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveOriginalBanachFamily
open GeneralMultibrot.ActualPrimitiveMatedJetNormalization
namespace GeneralMultibrot.ActualPrimitiveOriginalNormalizedReturnJet
set_option autoImplicit false
set_option maxHeartbeats 3500000

theorem actual_nrm_jet_public {d:ℕ}(hd:0<d){g:ℂ→ℂ}(hg:AnalyticAt ℂ g 0)
    (hN:Nrm d g):iteratedDeriv d g 0=(d.factorial:ℂ):=by
  let R:ℂ→ℂ:=fun z=>g z-g 0-z^d
  have hR:AnalyticAt ℂ R 0:=(hg.sub analyticAt_const).sub (analyticAt_id.pow d)
  have hOrd:((d+1:ℕ):ℕ∞)≤analyticOrderAt R 0:=by
    have he:=hR.analyticOrderAt_le_of_isBigO hN
    rw[show (fun z:ℂ=>z^(d+1))=(id:ℂ→ℂ)^(d+1) from rfl,
      analyticOrderAt_pow analyticAt_id,analyticOrderAt_id] at he
    simpa using he
  have hRder:iteratedDeriv d R 0=0:=(natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hR).1 hOrd d (by omega)
  change iteratedDeriv d ((fun z=>g z-g 0)-(fun z:ℂ=>z^d)) 0=0 at hRder
  have hg' : AnalyticAt ℂ (fun z => g z - g 0) 0 := hg.sub analyticAt_const
  have hp : AnalyticAt ℂ (fun z : ℂ => z^d) 0 := analyticAt_id.pow d
  rw[iteratedDeriv_sub hg'.contDiffAt hp.contDiffAt,
    actual_iteratedDeriv_sub_critical_value g hd,iteratedDeriv_fun_pow_zero,if_pos rfl] at hRder
  exact sub_eq_zero.1 hRder

theorem actual_original_normalized_return_jet
    {d n:ℕ}(hd:2≤d)(σ:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)
    {c:ℂ}(hA:(scalePolynomial d n σ).eval c≠0):
    let A:ℂ→ℂ:=fun z=>(scalePolynomial d n σ).eval z
    Nrm d (normalizedReturn d (n+1) A c)∧
      iteratedDeriv d (normalizedReturn d (n+1) A c) 0=(d.factorial:ℂ):=by
  dsimp only
  let A:ℂ→ℂ:=fun z=>(scalePolynomial d n σ).eval z
  let V:=ball (0:ℂ) 1
  have hV:Bornology.IsBounded V:=isBounded_ball
  obtain ⟨q,hqA,hq⟩:=actual_original_normalized_Banach_family hd σ hσ
    (U:=({c}:Set ℂ)) hV (fun z hz=>by have he:z=c:=hz;subst z;exact hA)
  have hEq:EqOn (fn (q c)) (normalizedReturn d (n+1) A c) (closure V):=
    hq c (mem_singleton c)
  have h0:(0:ℂ)∈V:=mem_ball_self one_pos
  have hNF:Nrm d (fn (q c)):=fn_nrm (by omega) isOpen_ball h0 (q c)
  have hN:Nrm d (normalizedReturn d (n+1) A c):=by
    apply EventuallyEq.trans_isBigO ?_ hNF
    filter_upwards[isOpen_ball.mem_nhds h0] with z hz
    rw[←hEq (subset_closure hz),←hEq (subset_closure h0)]
  have hG:Differentiable ℂ (normalizedReturn d (n+1) A c):=by
    unfold normalizedReturn
    exact (((differentiable_criticalIter d c).iterate (n+1)).comp (differentiable_id.div_const (A c))).const_mul _
  exact ⟨hN,actual_nrm_jet_public (by omega) (hG.analyticAt 0) hN⟩
end GeneralMultibrot.ActualPrimitiveOriginalNormalizedReturnJet

/- The actual normalized degree-d jet forces critical analytic
order exactly d−1, with no multiplicity hidden in derivative
notation. This feeds fixed core Rouché on a common parameter
family and excludes any additional critical roots near 0. -/
module
public import GeneralMultibrot.ActualPrimitiveBanachSlice
public import GeneralMultibrot.TauCeti.Analysis.Analytic.Order

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Asymptotics
open GeneralMultibrot.ActualPrimitiveBanachSlice
open TauCeti
namespace GeneralMultibrot.ActualPrimitiveNormalizedCriticalOrder
set_option maxHeartbeats 1700000

theorem actual_normalized_critical_order {d:ℕ}(hd:0<d)
    {f:ℂ→ℂ}(hf:AnalyticAt ℂ f 0)(hn:Nrm d f):
    analyticOrderAt (deriv f) 0=d-1:=by
  let g:ℂ→ℂ:=fun z=>f z-f 0-z^d
  have hg:AnalyticAt ℂ g 0:=(hf.sub analyticAt_const).sub (analyticAt_id.pow d)
  have hDom:g=O[𝓝 0](fun z:ℂ=>z^(d+1)):=hn
  have hHigh:((d+1:ℕ):ENat)≤analyticOrderAt g 0:=by
    have he:=hg.analyticOrderAt_le_of_isBigO hDom
    rw[show (fun z:ℂ=>z^(d+1))=(id:ℂ→ℂ)^(d+1) from rfl,
      analyticOrderAt_pow analyticAt_id,analyticOrderAt_id] at he
    simpa using he
  have hLow:analyticOrderAt (fun z:ℂ=>z^d) 0=d:=by
    rw[show (fun z:ℂ=>z^d)=(id:ℂ→ℂ)^d from rfl,
      analyticOrderAt_pow analyticAt_id,analyticOrderAt_id]
    simp
  have hlt:analyticOrderAt (fun z:ℂ=>z^d) 0<analyticOrderAt g 0:=by
    rw[hLow]
    exact (by exact_mod_cast (Nat.lt_succ_self d) : (d:ENat)<((d+1:ℕ):ENat)).trans_le hHigh
  have hOrd:analyticOrderAt (fun z=>f z-f 0) 0=d:=by
    have he:(fun z:ℂ=>f z-f 0)= (fun z=>z^d)+g:=by funext z;dsimp[g];ring
    rw[he,analyticOrderAt_add_eq_left_of_lt hlt,hLow]
  have hPos:analyticOrderAt (fun z=>f z-f 0) 0=(d-1:ℕ)+1:=by
    rw[hOrd]
    exact_mod_cast (Nat.sub_add_cancel (by omega:1≤d)).symm
  have hh:=analyticOrderAt_deriv_of_pos (hf.sub analyticAt_const) hPos
  have hEq:deriv (fun z=>f z-f 0)=deriv f:=by
    funext z
    rw[deriv_sub_const]
  change analyticOrderAt (deriv (fun z=>f z-f 0)) 0=((d-1:ℕ):ENat) at hh
  rw[hEq,ENat.natCast_sub] at hh
  exact hh

end GeneralMultibrot.ActualPrimitiveNormalizedCriticalOrder

module
public import GeneralMultibrot.TauCeti.Analysis.Analytic.Order
public import GeneralMultibrot.ActualPrimitiveMatedJetNormalization
public import GeneralMultibrot.ActualPrimitiveBanachSlice
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Asymptotics Function
open GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedJetNormalization
namespace GeneralMultibrot.ActualPrimitiveBoundaryNormalizedJet
set_option autoImplicit false
theorem actual_boundary_normalized_jet {d:ℕ}(hd:0<d){g:ℂ→ℂ}(hg:AnalyticAt ℂ g 0)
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
  rw[iteratedDeriv_sub (f := fun z => g z - g 0) (g := fun z : ℂ => z ^ d) (hg.sub analyticAt_const).contDiffAt (analyticAt_id.pow d).contDiffAt,
    actual_iteratedDeriv_sub_critical_value g hd,iteratedDeriv_fun_pow_zero,if_pos rfl] at hRder
  exact sub_eq_zero.1 hRder

end GeneralMultibrot.ActualPrimitiveBoundaryNormalizedJet

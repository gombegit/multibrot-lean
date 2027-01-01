/- Germ identity on the common connected analytic slice gives
identity of the literal bounded continuous Tan representatives,
not merely equality of auxiliary analytic extensions. -/
module
public import Mathlib.Analysis.Analytic.Uniqueness
public import GeneralMultibrot.ActualPrimitiveBanachSlice
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveBanachSlice
namespace GeneralMultibrot.ActualPrimitiveTanGermIdentity

theorem actual_tan_eq_of_germ {d:ℕ}{W:Set ℂ}
    (hW:IsOpen W)(hConn:IsPreconnected W)(h0:(0:ℂ)∈W)
    {f g:Tan d W}(hGerm:fn f=ᶠ[𝓝 (0:ℂ)]fn g):f=g:=by
  have hEq:EqOn (fn f) (fn g) W:=
    ((fn_diff f).1.analyticOnNhd hW).eqOn_of_preconnected_of_eventuallyEq
      ((fn_diff g).1.analyticOnNhd hW) hConn h0 hGerm
  have hCl:EqOn (fn f) (fn g) (closure W):=
    hEq.of_subset_closure (fn_diff f).2 (fn_diff g).2 subset_closure Subset.rfl
  apply Subtype.ext
  ext z
  have h:=hCl z.2
  rw[fn_of f z.2,fn_of g z.2] at h
  exact add_right_cancel h
end GeneralMultibrot.ActualPrimitiveTanGermIdentity

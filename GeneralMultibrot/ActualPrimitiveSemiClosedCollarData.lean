/- EXACT record moved from the genuine physical semi-closed collar
construction. The separate analytic construction of such a Collar
remains in ActualPrimitiveSemiClosedCollar. -/
module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Basic
@[expose] public section
noncomputable section
open Set Topology Function
namespace GeneralMultibrot.ActualPrimitiveSemiClosedCollar
structure Collar (W K:Set ℂ) where
  rad:ℝ×ℝ→ℂ
  cont:ContinuousOn rad (univ×ˢ Ioc (0:ℝ) 1)
  interior:∀s t:ℝ,t∈Ioo 0 1→ rad (s,t)∈W\K
  outer:∀s:ℝ,rad (s,1)∈frontier W
  outerOnto:∀x∈frontier W,∃s:ℝ,rad (s,1)=x
  fib:∀s s' t t':ℝ,t∈Ioc 0 1→t'∈Ioc 0 1→ rad (s,t)=rad (s',t')→
    t=t'∧∃n:ℤ,s'=s+n
  low:∀O:Set ℂ,IsOpen O→K⊆O→∃δ>0,∀s t:ℝ,t∈Ioo 0 δ→ rad (s,t)∈O
  periodic:∀s t:ℝ,t∈Ioc 0 1→∀n:ℤ,rad (s+n,t)=rad (s,t)

end GeneralMultibrot.ActualPrimitiveSemiClosedCollar

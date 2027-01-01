/-
Private all-degree Multibrot. Exact local degree for the actual
periodic fine inverse island of a genuine s-cycle return. The
actual filled-map peripheral degree is recovered from a regular
physical mark, and the compact component factorization counts only
s critical visits, independently of absolute period p.
-/
module
public import GeneralMultibrot.ActualFineIslandReturnPeriod
public import GeneralMultibrot.ActualFilledCapDegree

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualFilledCapDegree
open GeneralMultibrot.ActualFineIslandReturnPeriod GeneralMultibrot.PolynomialCovering
noncomputable section
namespace GeneralMultibrot.ActualPeriodicFilledCapDegree
set_option maxHeartbeats 1600000

theorem actual_periodic_filled_cap_local_degree {ι:Type*}[DecidableEq ι][Fintype ι]
    {d:ℕ}(hd:2≤d)(c:ℂ)(σ:ι≃ι)(B:ι→Set ℂ)
    (hBc:∀i,IsCompact (B i))(hBconn:∀i,IsConnected (B i))(hBf:∀i,IsPreconnected (B i)ᶜ)
    (hBn:∀i,(B i).Nontrivial)(hBd:∀i j,i≠j→Disjoint (B i) (B j))
    (hF:∀i,MapsTo (criticalIter d c) (B i) (B (σ i)))
    {i₀:ι}(hc:c∈B i₀){p:ℕ}(hCycle:∀i j:ι,∃!r:Fin p,((σ:ι→ι)^[r.val]) i=j)
    (s:ℕ)(i:ι){x a:ℂ}(hx:x∈B i)(ha:a∈B (((σ:ι→ι)^[s*p]) i))(haNC:a∉criticalValueSet d c (s*p))
    {Y Y':Set ℂ}
    (A:FilledEnd Y (connectedComponentIn (((criticalIter d c)^[s*p]) ⁻¹'B (((σ:ι→ι)^[s*p]) i)) x))
    (T:FilledEnd Y' (B (((σ:ι→ι)^[s*p]) i)))
    (hCV:Disjoint Y' (criticalValueSet d c (s*p)))
    {G:ℂ→ℂ}(GM:MapsTo G A.D T.D)(hG:DifferentiableOn ℂ G A.D)(hProp:IsProperMap GM.restrict)
    (hGcap:MapsTo G A.C T.C)(hGann:MapsTo G (A.D\A.C) (T.D\T.C))
    (hRel:∀z∈A.D,T.Q (G z)=((criticalIter d c)^[s*p]) (A.Q z))
    {e:ℕ}(hCard:∀z∈T.D\T.C,{v:ℂ|v∈A.D∧G v=z}.ncard=e):e=d^s:=by
  have hPhysical:=actual_filled_peripheral_degree_eq_regular_cap_fiber hd c A T hCV GM hG hProp hGcap hGann hRel hCard ha haNC
  have hLocal:=actual_periodic_fine_full_cycle_degree hd c σ B hBc hBconn hBf hBn hBd hF hc hCycle s i hx ha haNC
  exact hPhysical.symm.trans hLocal

end GeneralMultibrot.ActualPeriodicFilledCapDegree

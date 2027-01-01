/- Actual uniform physical principal-nest annular bounds obtained
from the now constructed Drach finite-degree covering law and the
checked exact planar quasi-additivity theorem. This connects the
analytic work to actual dynamical principal components; the stated
paired dynasty inputs remain explicit. -/
module
public import GeneralMultibrot.ActualDrachRelaxedCovering

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualKLRingModuli GeneralMultibrot.ActualKLFiberTelescope
open GeneralMultibrot.ActualKLDynastyNest GeneralMultibrot.ActualPairedModifiedNest
open GeneralMultibrot.ActualPrimitivePrincipalCensus GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualKLRelaxedCovering GeneralMultibrot.ActualDrachRelaxedCovering
namespace GeneralMultibrot.ActualDrachKLBounds
set_option maxHeartbeats 3500000

/-- Actual uniform positive physical moduli for a genuine paired KL
dynasty. No CoveringLaw or QuasiAdditivityLaw is assumed. -/
theorem actual_kl_dynasty_uniform_bounds {d n:ℕ}(hd:2≤d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    {V W:ℕ→PrincipalState C R R'} {r k t:ℕ→ℕ}
    (h:∀i:ℕ,PairedKLDynastyStep (V i) (W i) (V (i+1)) (r i) (k i) (t i)):
    let Y:=centralPiece hd C.Ca.a (C.Ca.J C.x) R
    ∃delta:ℝ,0<delta∧∀q:ℕ,delta≤physicalMod (Y ((V q).1+1)) (Y ((W q).1+1)):=by
  obtain ⟨A,hA,hCover⟩:=actual_relaxed_covering_law
  exact actual_kl_dynasty_uniform_bounds_of_relaxed_covering hA hd h hCover

/-- From a genuine paired recurrent non-renormalizing principal state,
take the actual infinite KL dynasty and conclude its positive modulus
bound. Neither a chosen infinite dynasty nor an analytic law is assumed. -/
theorem actual_recurrent_kl_dynasty_uniform_bounds {d n:ℕ}(hd:2≤d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    (T:PrincipalState C R R')
    (hRec:∀m:ℕ,∃j:ℕ,0 < j∧criticalOrbit d C.Ca.a j∈centralPiece hd C.Ca.a (C.Ca.J C.x) R m)
    (hNP:∀j:ℕ,0 < j→∃m:ℕ,criticalOrbit d C.Ca.a j∉centralPiece hd C.Ca.a (C.Ca.J C.x) R m):
    let Y:=centralPiece hd C.Ca.a (C.Ca.J C.x) R
    ∃V W:ℕ→PrincipalState C R R',∃r k t:ℕ→ℕ,V 0=T∧
      (∀i:ℕ,PairedKLDynastyStep (V i) (W i) (V (i+1)) (r i) (k i) (t i))∧
      ∃delta:ℝ,0<delta∧∀q:ℕ,delta≤physicalMod (Y ((V q).1+1)) (Y ((W q).1+1)):=by
  obtain ⟨V,W,r,k,t,hT,hStep⟩:=actual_infinite_paired_kl_dynasty_nest hd T hRec hNP
  exact ⟨V,W,r,k,t,hT,hStep,actual_kl_dynasty_uniform_bounds hd hStep⟩

end GeneralMultibrot.ActualDrachKLBounds

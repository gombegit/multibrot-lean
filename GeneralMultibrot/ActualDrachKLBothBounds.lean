/- The complete Drach analytic KL bound simultaneously on both
actual model maps of the SAME paired dynasty, not on independently
chosen nests. -/
module
public import GeneralMultibrot.ActualDrachKLBounds
public import GeneralMultibrot.ActualKLDynastySymmetry

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualKLRingModuli
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualPrimitivePrincipalCensus GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualKLDynastyNest GeneralMultibrot.ActualKLDynastySymmetry
open GeneralMultibrot.ActualDrachKLBounds
namespace GeneralMultibrot.ActualDrachKLBothBounds
set_option maxHeartbeats 4000000

/-- Exact paired positive modulus bounds, with the same index and
actual branch return times on both sides. -/
theorem actual_kl_dynasty_both_uniform_bounds {d n:ℕ}(hd:2≤d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    {V W:ℕ→PrincipalState C R R'} {r k t:ℕ→ℕ}
    (h:∀i:ℕ,PairedKLDynastyStep (V i) (W i) (V (i+1)) (r i) (k i) (t i)):
    let Y:=centralPiece hd C.Ca.a (C.Ca.J C.x) R
    let Y':=centralPiece hd C.Cb.a (C.Cb.J C.y) R'
    ∃delta:ℝ,0<delta∧∀q:ℕ,delta≤physicalMod (Y ((V q).1+1)) (Y ((W q).1+1))∧
      delta≤physicalMod (Y' ((V q).1+1)) (Y' ((W q).1+1)):=by
  obtain ⟨δ,hδ,hY⟩:=actual_kl_dynasty_uniform_bounds hd h
  let V':ℕ→PrincipalState (reverseCharts C) R' R:=fun i=>reverseState (V i)
  let W':ℕ→PrincipalState (reverseCharts C) R' R:=fun i=>reverseState (W i)
  have hRev(i:ℕ):PairedKLDynastyStep (V' i) (W' i) (V' (i+1)) (r i) (k i) (t i):=
    reverse_dynasty_step (h i)
  obtain ⟨δ',hδ',hY'⟩:=actual_kl_dynasty_uniform_bounds hd hRev
  exact ⟨min δ δ',lt_min hδ hδ',fun q=>⟨(min_le_left _ _).trans (hY q),(min_le_right _ _).trans (hY' q)⟩⟩

theorem actual_recurrent_kl_dynasty_both_uniform_bounds {d n:ℕ}(hd:2≤d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    (T:PrincipalState C R R')
    (hRec:∀m:ℕ,∃j:ℕ,0 < j∧criticalOrbit d C.Ca.a j∈centralPiece hd C.Ca.a (C.Ca.J C.x) R m)
    (hNP:∀j:ℕ,0 < j→∃m:ℕ,criticalOrbit d C.Ca.a j∉centralPiece hd C.Ca.a (C.Ca.J C.x) R m):
    let Y:=centralPiece hd C.Ca.a (C.Ca.J C.x) R
    let Y':=centralPiece hd C.Cb.a (C.Cb.J C.y) R'
    ∃V W:ℕ→PrincipalState C R R',∃r k t:ℕ→ℕ,V 0=T∧
      (∀i:ℕ,PairedKLDynastyStep (V i) (W i) (V (i+1)) (r i) (k i) (t i))∧
      ∃delta:ℝ,0<delta∧∀q:ℕ,delta≤physicalMod (Y ((V q).1+1)) (Y ((W q).1+1))∧
        delta≤physicalMod (Y' ((V q).1+1)) (Y' ((W q).1+1)):=by
  obtain ⟨V,W,r,k,t,hT,hStep⟩:=actual_infinite_paired_kl_dynasty_nest hd T hRec hNP
  exact ⟨V,W,r,k,t,hT,hStep,actual_kl_dynasty_both_uniform_bounds hd hStep⟩

end GeneralMultibrot.ActualDrachKLBothBounds

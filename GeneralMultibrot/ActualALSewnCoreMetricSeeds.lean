/- Genuine original source strip test control on the same
physical compact core inside its subsequently selected thin
disk. The actual thin local sheet bound gives the exact
required degree budget; finite low seed neighborhoods are
chosen before the thin contour. -/
module
public import GeneralMultibrot.ActualALSewnOriginalEndSystem
public import GeneralMultibrot.ActualALSewnThinCoreMatching
public import GeneralMultibrot.ActualALSewnOmittedGapMetric
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnSimultaneousMarks GeneralMultibrot.ActualALSewnOriginalEndSystem
open GeneralMultibrot.ActualALSewnLocalMonodromy GeneralMultibrot.ActualALSewnEnlargedIslandRank GeneralMultibrot.ActualALThinIslandSeparation
open GeneralMultibrot.ActualALSewnThinFiberBound GeneralMultibrot.ActualALSewnPhysicalDiskLabels
open GeneralMultibrot.ActualALLocalPeripheralDegree GeneralMultibrot.RouteOrder
open GeneralMultibrot.ActualPrimitiveSourceLowSeeds GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalQuadCore (S)
namespace GeneralMultibrot.ActualALSewnCoreMetricSeeds
set_option maxHeartbeats 2600000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R)(w:target R)

theorem actual_core_initial_metric_buffer
    {m:ℕ}{Kₛ:Fin m→Set ℂ}{P:Option (Fin m)→ℂ→ℂ}{h:Option (Fin m)→ℝ}
    (H:Sys (physicalDomain A.D Kₛ) (physicalF A.D Kₛ) P h)
    (Ex:EndExhaustion (U:=A.D) (K:=Kₛ) P h)
    {T:Fin m→ℂ→ℂ}{k:Fin m→ℝ}
    (hTm:∀j,MapsTo (T j) (S (h (some j))) (S (k j)))
    (hLow:∀j,∀ε>0,∃δ>0,∀z∈S (h (some j)),z.im<δ→(T j z).im<ε)
    {δ:ℝ}(hδ:0<δ):
    ∃O:Fin m→Set ℂ,(∀j,IsOpen (O j))∧(∀j,Kₛ j⊆O j)∧
      ∀j,∀z∈O j∩physicalDomain A.D Kₛ,∃u∈S (h (some j)),P (some j) u=z∧T j u∈S δ:=by
  have hOnto(j:Fin m):∀s>0,∃O∈𝓝ˢ (Kₛ j),O∩physicalDomain A.D Kₛ⊆P (some j) '' S (min s (h (some j))):=by
    intro s hs
    obtain ⟨O,hOo,hKO,hO⟩:=Ex.inner j _ (lt_min hs (H.pos _))
    exact ⟨O,hOo.mem_nhdsSet.mpr hKO,hO⟩
  choose O hO hKO hSeeds using fun j=>actual_source_low_test_neighborhood (H.af (some j)) (hOnto j) (hTm j) (hLow j) hδ
  exact ⟨O,hO,hKO,hSeeds⟩

variable (M:LocalMarks (p:=p) (τ:=τ) D w)
variable (hd:2≤d)(hJ:∀i,TauCeti.IsJordanDomain (M.V i))(hJV:∀i,closure (M.V i)⊆B.D)
variable (hReg:∀i,∀z∈A.D,R.G z∈frontier (M.V i)→deriv R.G z≠0)

include hd hJ hJV hReg in
theorem actual_marked_core_degree_bound {X X' C:Set ℂ}{N:Filter ℂ}{P Q:ℂ→ℂ}{h k:ℝ}
    (A₀:AF X (𝓝ˢ C) P h)(B₀:AF X' N Q k)
    (Cov:MarkedCoverIso P Q R.G h k)(hX:X⊆source R)(hX':X'⊆target R)
    (i:ZMod p)(a:Sheet (R:=R) w)(hNum:(punctures R∩M.V i).encard≤τ)
    (hCore:C⊆openDisk D w M (dk D w M i a)):
    Cov.e.toNat≤deg D w M (dk D w M i a):=by
  have hRank:Gen τ (small D w M i):=actual_sewn_local_rank R (hJ i)
    ((subset_closure).trans (hJV i)) hNum
  refine actual_local_peripheral_degree A₀ B₀ Cov (actual_openDisk_open D w M _) hCore ?_
  intro y hy
  exact actual_thin_disk_fiber_budget D w M i a hRank hd hJ hJV hReg hX ⟨y,hX' hy⟩

end GeneralMultibrot.ActualALSewnCoreMetricSeeds

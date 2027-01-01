/- Actual relative S4 analytic atlas on the already chosen
lagged model/physical filled pair and original measured family.
All compact fine end labels derive from the literal complete
physical inverse palette. Exact local marked deck bound d^s
is on the SAME U.L. The complete covering may have d^(s*p)
global sheets; the auxiliary area uses only local d^s.
Source-only recovery, not freshly kernel verified. -/
module
public import GeneralMultibrot.ActualALWidePhysicalSheetLabels
public import GeneralMultibrot.ActualALRelativePartialLocalMarkedDegree
public import GeneralMultibrot.ActualALRelativeLagFineTime
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical ENNReal
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualDLFilledPrunedTreeCover
open GeneralMultibrot.CanonicalActualALCoverPinning GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualALWideSheetAtlas GeneralMultibrot.ActualALWideSheetMiddleLines
open GeneralMultibrot.ActualALWideSheetEndCensus GeneralMultibrot.ActualALWidePhysicalSheetLabels
open GeneralMultibrot.ActualALIncidentAuxiliaryMetric GeneralMultibrot.ActualALSheetMetricAggregate
open GeneralMultibrot.FoliatedRectangleFlow
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 3300000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (P:RelativePhysicalMarkGeometry A M)
    (s t:ℕ)
local notation "p₀"=>towerPeriod 1 T'.relative (i+1)
local notation "n"=>towerPeriod base T.q (j+1)
variable (U:RelativeFineTimeData A M t)
local notation "C"=>fun k:Fin p₀=>actualFlower M.packet.Child.L (M.packet.r k)
local notation "Zphys"=>⋃ k,C k

include P

/-- The full inverse of one designated target fine compact is
exactly the source fine palette of its true target phase. This
is a literal compact-cap equality, not just matching ray
angles or a local branch count. -/
theorem actual_AL_relative_partial_target_fine_preimage (k:Fin p₀):
    (A.time.A t).D∩(U.R.G)⁻¹'((fun k:Fin p₀=>(A.time.A 0).H '' C k) k)⊆⋃l:{l:Fin U.P.m//U.P.index l=k},(fun l:Fin U.P.m=>(A.time.A t).H '' U.P.D l) l.val:=by
  intro z hz
  have hZsub:Zphys⊆G.K 0:=iUnion_subset M.marked.coarseSub
  have hEq:(A.time.A t).D∩(U.R.G)⁻¹'((A.time.A 0).H '' Zphys)=(A.time.A t).H ''(G.K t∩((criticalIter d c)^[n*t])⁻¹'Zphys):=
    actual_filled_cap_pruned_preimage_eq (A.time.A t) (A.time.A 0) U.R hZsub
  have hzU:z∈⋃l,(fun l:Fin U.P.m=>(A.time.A t).H '' U.P.D l) l:=by
    rw[U.P.sewnUnion,←hEq]
    exact ⟨hz.1,(image_mono (subset_iUnion C k)) hz.2⟩
  obtain ⟨l,v,hv,rfl⟩:=mem_iUnion.1 hzU
  have hF:MapsTo (U.R.G) ((fun l:Fin U.P.m=>(A.time.A t).H '' U.P.D l) l) ((fun k:Fin p₀=>(A.time.A 0).H '' C k) (U.P.index l)):=by
    rintro _ ⟨w,hw,rfl⟩
    rw[GeneralMultibrot.ActualNormalizedFilledEnd.actual_marked_return_cap_point (A.time.A t) (A.time.A 0) U.R (U.P.sub l hw) (M.marked.coarseSub _ (U.P.maps l hw))]
    exact mem_image_of_mem _ (U.P.maps l hw)
  have hl:U.P.index l=k:=by
    by_contra hn
    have hDis:Disjoint ((fun k:Fin p₀=>(A.time.A 0).H '' C k) (U.P.index l)) ((fun k:Fin p₀=>(A.time.A 0).H '' C k) k):=
      Set.disjoint_image_of_injective (A.time.A 0).H.injective (M.marked.coarse.disjoint hn)
    exact disjoint_left.1 hDis (hF (mem_image_of_mem _ hv)) hz.2
  exact mem_iUnion.2 ⟨⟨l,hl⟩,mem_image_of_mem _ hv⟩

variable {m:ℕ}(a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h)
variable (D:MeasuredCanonicalFamily M.marked.B.S.S a)
variable (Mrect:∀k,FullMarkedFlower M.marked.B.S.S (a k))
variable (hSame:∀k,D.R k=(Mrect k).M.R)
variable (Wset:Finset (Fin m))(hw:∀j:Wset,5<(Mrect j.val).M.R.W)
variable (hHoriz:∀j:Wset,(a j.val).e≠none∧(a j.val).f≠none)

include hSame hw hHoriz in
theorem actual_AL_relative_partial_physical_S4_atlas (ht:t≤s*p₀)(hc:c∈RepellingInfinite d):
    ∃B:WideSheetFamily (X:=(physicalDomain (A.time.A t).D (fun l:Fin U.P.m=>(A.time.A t).H '' U.P.D l))) (F:=(U.R.G)) (e:=d^t) a Mrect Wset,
    ∃Mid:∀i:Wset,MiddleLines (Mrect i.val),
    ∃L:SheetEndLabels a Mrect Wset B Mid (fun l:Fin U.P.m=>(A.time.A t).H '' U.P.D l) U.P.index,
    ActualEndpointCensus a D (physicalSheetAtlas a D Mrect hSame Wset hw B)
      L.lo L.hi U.P.index (d^s):=by
  have hXo:IsOpen (physicalDomain (A.time.A t).D (fun l:Fin U.P.m=>(A.time.A t).H '' U.P.D l)):=(A.time.A t).Dopen.sdiff (isCompact_iUnion fun l=>(U.P.compact l).image (A.time.A t).H.continuous).isClosed
  have hXd: (physicalDomain (A.time.A t).D (fun l:Fin U.P.m=>(A.time.A t).H '' U.P.D l))⊆(A.time.A t).D:=sdiff_subset
  have hKd:∀l,(fun l:Fin U.P.m=>(A.time.A t).H '' U.P.D l) l⊆(A.time.A t).D:=fun l=>((image_mono (U.P.sub l)).trans (A.time.A t).HC.le).trans (A.time.A t).CD
  have hKc:∀l,IsCompact ((fun l:Fin U.P.m=>(A.time.A t).H '' U.P.D l) l):=fun l=>(U.P.compact l).image (A.time.A t).H.continuous
  have hKdis:Pairwise (Disjoint on (fun l:Fin U.P.m=>(A.time.A t).H '' U.P.D l)):=fun l r hne=>
    Set.disjoint_image_of_injective (A.time.A t).H.injective (U.P.disjoint hne)
  have hKtd:∀k,(fun k:Fin p₀=>(A.time.A 0).H '' C k) k⊆(A.time.A 0).D:=fun k=>((image_mono (M.marked.coarseSub k)).trans (A.time.A 0).HC.le).trans (A.time.A 0).CD
  obtain ⟨B⟩:=actual_wide_sheet_family (X:=(physicalDomain (A.time.A t).D (fun l:Fin U.P.m=>(A.time.A t).H '' U.P.D l))) (F:=(U.R.G)) (e:=d^t) a Mrect Wset hw hXo
    (U.R.diff.mono hXd) U.reg U.f U.cover U.fibers
  let Mid:∀i:Wset,MiddleLines (Mrect i.val):=fun i=>Classical.choice (actual_wide_middle_lines _ (hw i))
  obtain ⟨L⟩:=actual_wide_sheet_labels a D Mrect hSame Wset hw B Mid (fun l:Fin U.P.m=>(A.time.A t).H '' U.P.D l) (fun k:Fin p₀=>(A.time.A 0).H '' C k) U.P.index
    (A.time.A t).Dopen (A.time.A 0).Dopen hXd U.R.maps U.R.proper hKc hKd hKdis hKtd (fun _=>rfl)
    (actual_AL_relative_partial_target_fine_preimage A M P t U) hHoriz
  have hDegree:=actual_AL_relative_partial_local_marked_degree A M P s t U ht hc
  refine ⟨B,Mid,L,?_⟩
  exact actual_endpoint_census_of_marked_approaches a D Mrect hSame Wset hw U.f U.cover B Mid (fun l:Fin U.P.m=>(A.time.A t).H '' U.P.D l)
    U.S.θ (fun l=>U.S.P (some l)) (fun l=>U.S.h (some l)) U.S.Uend U.P.index U.L L hDegree

end GeneralMultibrot.ActualALMeasuredSelection

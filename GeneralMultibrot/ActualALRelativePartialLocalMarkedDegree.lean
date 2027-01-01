/- Exact degree of the AL-selected relative fine end in the
chosen physical sewn return. A true regular marked target
boundary point and complete cap-fiber census identify the local
degree of the ALREADY chosen MarkedCoverIso U.L l. No whole-
return d^(s*p) factor enters the selected local degree. Fresh
source reconstruction: not yet kernel checked. -/
module
public import GeneralMultibrot.ActualALRelativePartialFineDegree
public import GeneralMultibrot.ActualALRelativeFineMarks
public import GeneralMultibrot.ActualALRelativeLagFineTime
public import GeneralMultibrot.ActualPhaseAFineLocalPeripheral
public import GeneralMultibrot.ActualPeripheralReturnChain
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualDLFilledPrunedTreeCover
open GeneralMultibrot.ActualFineReturnPeripheralDegree GeneralMultibrot.ActualPhaseAFineLocalPeripheral
open GeneralMultibrot.ActualPeripheralReturnChain GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.RepellingAccessibility GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualShortestPortraitSector (exact_periodic_shift)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (P:RelativePhysicalMarkGeometry A M)
    (s t:ℕ)
local notation "p₀"=>towerPeriod 1 T'.relative (i+1)
local notation "n"=>towerPeriod base T.q (j+1)
variable (U:RelativeFineTimeData A M t)
include P in
theorem actual_AL_relative_partial_local_marked_degree (ht:t≤s*p₀)(hc:c∈RepellingInfinite d)(l:Fin U.P.m):
    (U.L l).e.toNat≤d^s:=by
  classical
  let Aₛ := A.time.A t
  let A_b := A.time.A 0
  let C := fun k:Fin p₀=>actualFlower M.packet.Child.L (M.packet.r k)
  let Zphys := ⋃ k,C k
  let Z := A_b.H '' Zphys
  let Y_f := physicalDomain A_b.D (fun k:Fin p₀=>A_b.H '' C k)
  let X_f := physicalDomain Aₛ.D (fun l:Fin U.P.m=>Aₛ.H '' U.P.D l)
  let R:=U.R
  let k:=U.P.index l
  have hZc:IsCompact Zphys:=isCompact_iUnion M.marked.coarse.compact
  have hZsub:Zphys⊆G.K 0:=iUnion_subset M.marked.coarseSub
  have hZcompact:IsCompact Z:=hZc.image (A_b).H.continuous
  have hZC:Z⊆(A_b).C:=(image_mono hZsub).trans (A_b).HC.le
  have hYeq:(A_b).D\Z=Y_f:=by dsimp only [Z,Zphys];rw[image_iUnion];rfl
  have hXeq:(Aₛ).D∩R.G ⁻¹'((A_b).D\Z)=X_f:=by
    have he:(Aₛ).D∩R.G⁻¹'Z=(Aₛ).H ''(G.K t∩((criticalIter d c)^[n*t])⁻¹'Zphys):=
      actual_filled_cap_pruned_preimage_eq Aₛ A_b R hZsub
    ext z;constructor
    · rintro ⟨hz,hFz,hn⟩
      have hN:z∉⋃a,(Aₛ).H '' U.P.D a:=by
        rw[U.P.sewnUnion,←he]
        exact fun hh=>hn hh.2
      exact ⟨hz,hN⟩
    · rintro ⟨hz,hn⟩
      refine ⟨hz,R.maps hz,?_⟩
      intro hh
      apply hn
      rw[U.P.sewnUnion,←he]
      exact ⟨hz,hh⟩
  have hAvoid:∀w∈(A_b).D\Z,(A_b).Q w∉criticalValueSet d c (n*t):=by
    intro w hw hv
    by_cases hCap:w∈(A_b).C
    · have hwK:(A_b).Q w∈G.K 0:=(A_b).Qcap.mapsTo hCap
      have hwZ:=actual_AL_relative_retains_critical_values A M t ⟨hwK,hv⟩
      have hZ':(A_b).H ((A_b).Q w)∈Z:=mem_image_of_mem _ hwZ
      have he:(A_b).H ((A_b).Q w)=w:=(A_b).Qcap.injOn (hZC hZ') hCap ((A_b).QH ((A_b).KV hwK))
      exact hw.2 (he ▸ hZ')
    · exact disjoint_left.1 (M.marked.cv 0 (n*t)) ((A_b).exterior ⟨hw.1,hCap⟩) hv
  have hGlobal:littleFill A.support.P.L⊆filledJuliaSet d c:=fun z hz=>littleCycle_subset_filled G.per.1 A.support.P.L
    (mem_littleCycle.2 ⟨0,G.per.1,z,hz,by simp⟩)
  have hZglobal:Z⊆(A_b).H '' filledJuliaSet d c:=
    image_mono (hZsub.trans ((A.capSub 0).trans hGlobal))
  let a:=P.anchor k
  have ha:a∈C k:=P.bMem k
  have hPa:ExactPeriodicPoint d c a (n*p₀):=by
    dsimp[a];rw[P.b_eq];exact exact_periodic_shift P.yExact _
  have hNo:∀m:ℕ,criticalOrbit d c m≠a:=critical_orbit_cannot_meet_preperiodic hc (m:=0) hPa.1
    (by simpa [orbitPoint] using hPa.periodic.2)
  have hReg:a∉criticalValueSet d c (n*t):=not_mem_criticalValueSet_iff.2 fun m _ _=>(hNo m).symm
  have hFr:a∈frontier (filledJuliaSet d c):=repelling_point_frontier hd hPa.1 hPa.periodic.2 (hc.2.1 _ _ hPa.periodic)
  have haD:(A_b).H a∈(A_b).D:=(A_b).CD ((A_b).HC ▸ mem_image_of_mem (A_b).H (M.marked.coarseSub k ha))
  have hApproach:(A_b).H a∈closure ((A_b).D\Z):=
    actual_cap_frontier_approach (A_b).Dopen haD hFr hZglobal
  let S₁:UniversalEnd ((Aₛ).D∩R.G ⁻¹'((A_b).D\Z)) (𝓝ˢ ((Aₛ).H '' U.P.D l))
      (U.S.θ l) (U.S.P (some l)) (U.S.h (some l)):=by
    rw[hXeq];exact U.S.Uend l
  let S₂:UniversalEnd ((A_b).D\Z) (𝓝ˢ ((A_b).H '' C k))
      (M.marked.B.S.θ k) (M.marked.B.S.P (some k)) (M.marked.B.S.h (some k)):=by
    rw[hYeq];exact M.marked.B.S.Uend k
  obtain ⟨e',he',hDeck,Tlift,Rlift,Td,Rd,Tm,Rm,Te,Re,RT,TR,Tp,Tlow,Rlow⟩:=
    actual_fine_return_local_deck_degree hd c Aₛ A_b (M.marked.cv 0 (n*t)) R.maps R.diff R.proper
      R.cap R.ann R.rel (U.P.sub l) (M.marked.coarseSub k) (U.P.compact l)
      (U.P.maps l) hZcompact.isClosed hAvoid S₁ S₂ ha hReg hApproach
  let L:=U.L l
  have hSame:L.e=e':=actual_peripheral_degree_unique (U.S.S.pos (some l)) S₂.af
    L.Td.continuousOn Td.continuousOn L.Tm Tm L.phys Te L.per Tp L.low Tlow
  have hCount:=actual_AL_relative_partial_fine_fiber_degree A M s t ht U.P l a ha hReg
  change L.e.toNat ≤ _
  rw[hSame,hDeck]
  exact hCount

end GeneralMultibrot.ActualALMeasuredSelection

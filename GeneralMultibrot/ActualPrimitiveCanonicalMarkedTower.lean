/- Actual canonical low funnels provide literal disjoint marked
physical phase disks for the finite source tower and its true local
monodromy. In particular the disk neighborhoods used by the width
retention source model need not be assumed or selected independently
of the canonical measured arc system. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedHeightCollar
public import GeneralMultibrot.PrimitiveActualBaseMonodromy
public import GeneralMultibrot.PrimitiveActualCycleDiagram
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualCycleDiagram GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualMarkedCover
open GeneralMultibrot.ActualPrimitiveFixedHeightCollar
namespace GeneralMultibrot.ActualPrimitiveCanonicalMarkedTower
set_option maxHeartbeats 2500000

/-- Simultaneously prescribed positive heights below half the true
canonical peripheral heights generate disjoint, actual Jordan low disks
and exactly the marked physical tower used for the local monodromy
source. Every compact core and all actual map relations are retained. -/
theorem actual_canonical_low_marked_tower {d p:ℕ}[NeZero p]{c:ℂ}{O:Set ℂ}{K:Fin p→Set ℂ}
    (M:PolynomialPhaseNeighborhoods d p c O K)(L:PhysicalHoles O K)
    (hOb:IsBounded O)(hOs:IsSimplyConnected O)(hConn:∀i,IsPreconnected (K i))
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys (physicalDomain O K) (physicalF O K) P h)
    {φ θ:Fin p→ℂ→ℂ}(E:∀i,ExteriorPair (K i) (φ i) (θ i))
    (A:∀i,UniversalEnd (physicalDomain O K) (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i)))
    (y:Fin p→ℝ)(hy:∀i,0<y i∧y i<h (some i)/2):
    ∃ T:Marked d p c,∃ O':Outer T,O'.U=O∧
      ∀i:ZMod p,T.K i=K (phase i)∧TauCeti.IsJordanDomain (T.B i)∧
        T.B i=T.K i∪P (some (phase i)) '' S (y (phase i))∧
        frontier (T.B i)=(fun t:ℝ=>P (some (phase i)) ((t:ℂ)+(y (phase i):ℂ)*I)) '' Icc 0 1:=by
  have hY(i:Fin p):physicalDomain O K⊆(K i)ᶜ:=fun z hz hki=>hz.2 (mem_iUnion.2 ⟨i,hki⟩)
  choose B hBJ hBE hBF hBK using fun i=>actual_sys_funnel_at H (some i) (L.compact i) (hConn i)
    ⟨M.x i,M.point i⟩ (hY i) (E i) (A i) (hy i).1 (hy i).2
  have hBO(i:Fin p):B i⊆O:=by
    rw [hBE i]
    apply union_subset (L.sub i)
    rintro z ⟨w,hw,rfl⟩
    exact (A i).af.maps (S_mono (by linarith [(hy i).2,H.pos (some i)]) hw) |>.1
  have hBD:Pairwise (Disjoint on B):=by
    intro i j hij
    apply disjoint_left.2
    intro z hz hz'
    rw [hBE i] at hz
    rw [hBE j] at hz'
    rcases hz with hz|⟨u,hu,rfl⟩
    · rcases hz' with hz'|⟨v,hv,rfl⟩
      · exact disjoint_left.1 (L.disj i j hij) hz hz'
      · exact hY i ((A j).af.maps (S_mono (by linarith [(hy j).2,H.pos (some j)]) hv)) hz
    · rcases hz' with hz'|⟨v,hv,he⟩
      · exact hY j ((A i).af.maps (S_mono (by linarith [(hy i).2,H.pos (some i)]) hu)) hz'
      · have hu':u∈S (h (some i)/2):=⟨hu.1,hu.2.trans (hy i).2⟩
        have hv':v∈S (h (some j)/2):=⟨hv.1,hv.2.trans (hy j).2⟩
        exact hij (Option.some.inj (actual_sys_half_distinct H hu' hv' he.symm))
  let T:Marked d p c:=
    {B:=fun i=>B (phase i)
     K:=fun i=>K (phase i)
     Bopen:=fun i=>(hBJ (phase i)).isOpen
     Bbounded:=fun i=>(hBJ (phase i)).isBounded
     Bfull:=fun i=>bounded_simplyConnected_full (hBJ (phase i)).isOpen (hBJ (phase i)).isSimplyConnected (hBJ (phase i)).isBounded
     Bconn:=fun i=>(hBJ (phase i)).isConnected.isPreconnected
     Bdisj:=fun i j hij=>hBD ((ZMod.finEquiv p).symm.injective.ne hij)
     Kconn:=fun i=>⟨⟨M.x (phase i),M.point (phase i)⟩,hConn (phase i)⟩
     Ksub:=fun i=>hBK (phase i)
     Kmap:=fun i=>by simpa only [next_phase] using M.Kmap (phase i)
     zero:=M.zero}
  let O':Outer T:=⟨O,L.openU,hOb,hOs.isPathConnected.isConnected,
    bounded_simplyConnected_full L.openU hOs hOb,fun i=>hBO (phase i)⟩
  exact ⟨T,O',rfl,fun i=>⟨rfl,hBJ (phase i),hBE (phase i),hBF (phase i)⟩⟩

end GeneralMultibrot.ActualPrimitiveCanonicalMarkedTower

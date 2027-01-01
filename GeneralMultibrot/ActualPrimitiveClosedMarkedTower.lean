/- True pairwise disjoint *closed* source phase neighborhoods, with their
complete actual analytic Jordan boundary collars. This strengthens the
checked low marked tower without identifying closures of merely disjoint
open sets. -/
module
public import GeneralMultibrot.ActualPrimitiveCanonicalMarkedTower
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualCycleDiagram GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualMarkedCover
open GeneralMultibrot.ActualPrimitiveFixedHeightCollar GeneralMultibrot.ActualPrimitiveCanonicalMarkedTower
open GeneralMultibrot.ActualLowAnnularJordanCollar
namespace GeneralMultibrot.ActualPrimitiveClosedMarkedTower
set_option maxHeartbeats 2500000

theorem actual_closed_low_marked_tower {d p:ℕ}[NeZero p]{c:ℂ}{O:Set ℂ}{K:Fin p→Set ℂ}
    (M:PolynomialPhaseNeighborhoods d p c O K)(L:PhysicalHoles O K)
    (hOb:IsBounded O)(hOs:IsSimplyConnected O)(hConn:∀i,IsPreconnected (K i))
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys (physicalDomain O K) (physicalF O K) P h)
    {φ θ:Fin p→ℂ→ℂ}(E:∀i,ExteriorPair (K i) (φ i) (θ i))
    (A:∀i,UniversalEnd (physicalDomain O K) (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i)))
    (y:Fin p→ℝ)(hy:∀i,0<y i∧y i<h (some i)/2):
    ∃ T:Marked d p c,∃ O':Outer T,O'.U=O∧
      (∀i:ZMod p,T.K i=K (phase i)∧TauCeti.IsJordanDomain (T.B i)∧
        T.B i=T.K i∪P (some (phase i)) '' S (y (phase i))∧
        frontier (T.B i)=(fun t:ℝ=>P (some (phase i)) ((t:ℂ)+(y (phase i):ℂ)*I)) '' Icc 0 1)∧
      (∀i:ZMod p,IsCompact (closure (T.B i))∧closure (T.B i)⊆O)∧
      Pairwise (Disjoint on fun i=>closure (T.B i))∧
      (∀ i:ZMod p,∃ a:ℝ,0<a∧a<y (phase i)∧y (phase i)+a<h (some (phase i))∧
        JordanCollar (T.K i) a (fun z=>P (some (phase i)) ((y (phase i):ℂ)*I+I*z)) (T.B i)):=by
  obtain ⟨T,O',hOU,hB⟩:=actual_canonical_low_marked_tower M L hOb hOs hConn H E A y hy
  have hY(i:Fin p):physicalDomain O K⊆(K i)ᶜ:=fun z hz hki=>hz.2 (mem_iUnion.2 ⟨i,hki⟩)
  have hHalf (i:ZMod p):closure (T.B i)⊆K (phase i)∪P (some (phase i)) '' S (h (some (phase i))/2):=by
    rw [closure_eq_self_union_frontier,(hB i).2.2.2,(hB i).2.2.1,(hB i).1]
    apply union_subset
    · apply union_subset subset_union_left
      exact (image_mono (S_mono (hy (phase i)).2.le)).trans subset_union_right
    · rintro _ ⟨t,ht,rfl⟩
      exact Or.inr ⟨(t:ℂ)+(y (phase i):ℂ)*I,by simp [S,(hy (phase i)).1,(hy (phase i)).2],rfl⟩
  have hMap(i:Fin p):MapsTo (P (some i)) (S (h (some i)/2)) (physicalDomain O K):=
    fun z hz=>(A i).af.maps (S_mono (by linarith [H.pos (some i)]) hz)
  have hClosedSub(i:ZMod p):closure (T.B i)⊆O:=by
    apply (hHalf i).trans
    exact union_subset (L.sub _) (fun z hz=>by rcases hz with ⟨u,hu,rfl⟩;exact (hMap _ hu).1)
  have hSep:Pairwise (Disjoint on fun i=>closure (T.B i)):=by
    intro i j hij
    apply disjoint_left.2
    intro z hz hz'
    rcases hHalf i hz with hz|⟨u,hu,rfl⟩
    · rcases hHalf j hz' with hz'|⟨v,hv,he⟩
      · exact disjoint_left.1 (L.disj _ _ ((ZMod.finEquiv p).symm.injective.ne hij)) hz hz'
      · exact hY (phase i) (hMap _ hv) (he.symm ▸ hz)
    · rcases hHalf j hz' with hz'|⟨v,hv,he⟩
      · exact hY (phase j) (hMap _ hu) hz'
      · exact hij ((ZMod.finEquiv p).symm.injective (Option.some.inj (actual_sys_half_distinct H hu hv he.symm)))
  refine ⟨T,O',hOU,hB,fun i=>⟨(T.Bbounded i).isCompact_closure,hClosedSub i⟩,hSep,?_⟩
  intro i
  let j:=phase i
  obtain ⟨a,ha,hay,hyah,D,J,hEx,hC,hFib⟩:=actual_complete_fixed_Jordan_collar (L.compact j) (hConn j)
    ⟨M.x j,M.point j⟩ (hY j) (E j) (A j) (hy j).1 ((hy j).2.trans (half_lt_self (H.pos (some j)))) (hy j).2
    (fun z hz w hw hz' hw' he=>actual_sys_half_fibers H (some j) ⟨hz.1,hz'⟩ ⟨hw.1,hw'⟩ he)
  have hDE:D=K j∪P (some j) '' S (y j):=by
    rw [hEx]
    ext z
    constructor
    · intro hz
      by_cases hk:z∈K j
      · exact Or.inl hk
      · exact Or.inr ⟨hz,hk⟩
    · rintro (hz|hz)
      · exact J.inner hz
      · exact hz.1
  have hD:D=T.B i:=by rw [hDE,(hB i).2.2.1,(hB i).1]
  refine ⟨a,ha,hay,hyah,?_⟩
  rw [(hB i).1,←hD]
  exact J

end GeneralMultibrot.ActualPrimitiveClosedMarkedTower

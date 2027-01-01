/- The canonical measured primitive diagram retains the actual physical
end-exhaustion witness used to construct it, so its outer width is
bounded by the genuine Böttcher collar on the same surface. This is
also the precise input for choosing the low marked disks of the actual
retention-source tower. Adapted from our checked actual_cycle_complete_diagram. -/
module
public import GeneralMultibrot.ActualPrimitiveOuterWidth
public import GeneralMultibrot.ActualPrimitiveCanonicalMarkedTower
public import GeneralMultibrot.ActualPrimitiveCycleNeighborhoods
public import GeneralMultibrot.ActualGRLocalReturnShrink
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Bornology
open scoped Classical BigOperators
open GeneralMultibrot GeneralMultibrot.PrimitiveActualCycleDiagram
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.PrimitiveCommonHoleCharts GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.PrimitivePhysicalLocalDegreeWidth GeneralMultibrot.PrimitivePeripheralWidth
open GeneralMultibrot.PrimitiveCanonicalFullDiagram GeneralMultibrot.PrimitiveCanonicalLeafRealization
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitivePhysicalExteriorRank
open GeneralMultibrot.PrimitiveFullPuncturedPreimage GeneralMultibrot.PrimitiveActualCompleteArcs
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.ActualPrimitiveOuterWidth
open GeneralMultibrot.ActualPrimitiveCycleNeighborhoods GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.ActualPrimitivePhysicalDiagram
set_option maxHeartbeats 4500000

variable {d p:ℕ}[NeZero p]{c:ℂ}{U:Set ℂ}{K:Fin p→Set ℂ}

theorem actual_cycle_complete_with_ends (M:PolynomialPhaseNeighborhoods d p c U K) (hd : 2≤d)
    (L : PhysicalHoles U K) (hUb : IsBounded U) (hUs : IsSimplyConnected U)
    (hconn : ∀ i,IsPreconnected (K i)) (hfull : ∀ i,IsPreconnected (K i)ᶜ)
    (hn : ∀ i,(K i).Nontrivial) :
    ∃ (P : Option (Fin p)→ℂ→ℂ) (h : Option (Fin p)→ℝ)
      (H : Sys (physicalDomain U K) (physicalF U K) P h)
      (R φ θ : Fin p→ℂ→ℂ) (k : Fin p→ℝ)
      (m : ℕ) (a : Fin m→Arc P h) (D : MeasuredCanonicalFamily H a),
      EndExhaustion (U:=U) (K:=K) P h ∧
      (∀ i,ExteriorPair (K i) (φ i) (θ i)) ∧
      (∀ i,UniversalEnd ((criticalIter d c)⁻¹' physicalDomain U K) (𝓝ˢ (K i)) (θ i) (R i) (k i)) ∧
      (∀ i,UniversalEnd (physicalDomain U K) (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i))) ∧
      (∀ i,(1/h (some (phase 0)))/(d:ℝ)≤1/h (some i) ∧ 1/h (some i)≤1/h (some (phase 0))) ∧
      Fintype.card {i : Fin m // 0<D.X i}+3≤3*p ∧
      (∀ i j,i≠j→¬(a i).Rel H.pos (a j)) ∧
      (∀ b : Arc P h,2<b.wid→∃ i,b.Rel H.pos (a i)∧0<D.X i) ∧
      (∀ e,∑ k,incid a k e*D.X k≤1/h e) ∧
      ∑ e,(1/h e-∑ k,incid a k e*D.X k)≤53*p := by
  let F := criticalIter d c
  let Y := physicalDomain U K
  let X := F⁻¹' Y
  have Lall : PhysicalHoles (univ:Set ℂ) K :=
    ⟨L.two,isOpen_univ,L.compact,fun _=>subset_univ _,L.disj⟩
  have hSall : IsSimplyConnected (univ:Set ℂ) := convex_univ.isSimplyConnected univ_nonempty
  have hFull : IsPreconnected (⋃i,K i)ᶜ := by
    have he : (⋃i,K i)ᶜ=physicalDomain univ K := by ext z; simp [physicalDomain]
    rw [he]
    exact physical_domain_preconnected Lall hSall hconn hfull hn
  have hcK : c∈⋃i,K i := mem_iUnion.mpr ⟨_,M.critical_value_mem hd⟩
  have hcY : c∉Y := fun hc=>hc.2 hcK
  obtain ⟨hXo,hXb,hXc⟩ := actual_punctured_preimage_geometry hd c L.openU hUb
    hUs.isPathConnected.isConnected.isPreconnected (isCompact_iUnion L.compact) hFull
    (iUnion_subset L.sub) hcK
  obtain ⟨P,h,H,R,φ,θ,k,hYc,Ex,TurnOut,TurnIn,E,A,B⟩ :=
    actual_common_hole_system L hUb hUs hconn hfull hn hXo hXb hXc M.source_subset
      (M.actual_source_neighborhood hd)
  have hYK (i : Fin p) : Y⊆(K i)ᶜ := fun z hz hk=>hz.2 (mem_iUnion.mpr ⟨i,hk⟩)
  let w : Fin p→ℝ := fun i=>1/h (some i)
  have hEdge (i : Fin p) : w i≤(if i=phase 0 then (d:ℝ) else 1)*w (next i) := by
    have hx : F (M.x i)∈M.V (next i) := M.Ksub _ (M.Kmap i (M.point i))
    have hWidth := actual_unicritical_local_degree_width hd c (A i) (B (next i)) L.openDomain hcY
      (M.Vopen _) (M.Vconn _) (M.Vbounded _) (M.Vfull _) (M.Ksub _) hx (M.core i)
    have hIncl := same_hole_width_inclusion (E i) (M.source_subset.trans (hYK i)) (hYK i)
      M.source_subset (A i) (B i)
    change w i≤1/k i at hIncl
    change 1/k i=(if (0:ℂ)∈M.W i then (d:ℝ) else 1)*w (next i) at hWidth
    rw [M.zero_W_iff hd] at hWidth
    by_cases hi : i=phase 0 <;> simp only [hi,ite_true,ite_false] at hWidth hIncl ⊢ <;> exact hIncl.trans_eq hWidth
  have hScale := actual_cyclic_width_scale (show 0<d by omega) w hEdge
  obtain ⟨m,a,D,_,hneq,hcomplete,hinc,herr⟩ := full_measured_diagram H L.openDomain L.two
    (L.core_area H hYc Ex TurnOut TurnIn)
  obtain ⟨S⟩ := actual_low_system L H Ex
  have hRank := actual_exterior_homology_rank L hUb hUs hconn hfull hn
  exact ⟨P,h,H,R,φ,θ,k,m,a,D,Ex,E,A,B,hScale,
    complete_positive_card H D S L.openDomain (physical_end_avoids_compact L) hneq L.two hRank,
    hneq,hcomplete,hinc,herr⟩


/-- Actual whole primitive physical arc diagram, with period-independent
outer reciprocal width. The canonical support includes every wide
horizontal class. Every map/mark/coordinate belongs to the same
actual original little phase cycle of the tested parameter. -/
theorem actual_primitive_physical_diagram (hd:2≤d)(hp:2≤p)(hc:c∈multibrotSet d)
    (R:MarkedReturnData d p c)
    (hDis:∀i j:Fin p,i≠j→Disjoint ((criticalIter d c)^[i.val] ''littleFill R.L)
      ((criticalIter d c)^[j.val] ''littleFill R.L)):
    let O:={z:ℂ|greenPotential d c z<1}
    let K:=fun i:Fin p=>(criticalIter d c)^[i.val] ''littleFill R.L
    ∃ M:PolynomialPhaseNeighborhoods d p c O K,∃ L:PhysicalHoles O K,
    ∃(P:Option (Fin p)→ℂ→ℂ)(h:Option (Fin p)→ℝ)
      (H:Sys (physicalDomain O K) (physicalF O K) P h)
      (φ θ:Fin p→ℂ→ℂ)(m:ℕ)(a:Fin m→Arc P h)(D:MeasuredCanonicalFamily H a)
      (A:Arcs p 1 (1/h (some (phase 0))) (1/h none) 53)
      (b:A.Arc→Arc P h)(idx:A.Arc→Fin m)(forward:A.Arc→Bool),
      IsBounded O∧IsSimplyConnected O∧(∀i,IsPreconnected (K i))∧(∀i,IsPreconnected (K i)ᶜ)∧(∀i,(K i).Nontrivial)∧
      (∀i,ExteriorPair (K i) (φ i) (θ i))∧
      (∀i,UniversalEnd (physicalDomain O K) (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i)))∧
      EndExhaustion (U:=O) (K:=K) P h∧(1/h none≤4*Real.pi)∧
      (∀ i,(1/h (some (phase 0)))/(d:ℝ)≤A.lw i) ∧
      (∀ α,b α=if forward α then a (idx α) else (a (idx α)).rev H.pos) ∧
      (∀ α,idx (A.rev α)=idx α ∧ forward (A.rev α)= !(forward α)) ∧
      (∀ α,A.X α=D.X (idx α) ∧ A.X α=(b α).wid-2) ∧
      (∀ α,(b α).e=some (phase (A.asrc α))) ∧
      (∀ α,(b α).f=some (phase (A.atgt α))) ∧
      (∀ i,A.lw i=1/h (some (phase i))) ∧
      (∀ c : Arc P h,c.e≠none→c.f≠none→2<c.wid→∃ α,c.Eqv (b α) ∧ A.X α=c.wid-2):=by
  let O:={z:ℂ|greenPotential d c z<1}
  let K:=fun i:Fin p=>(criticalIter d c)^[i.val] ''littleFill R.L
  obtain ⟨⟨M⟩,L,hOb,hOs,hC,hF,hN⟩:=actual_primitive_cycle_neighborhoods hd hp hc R.L R.component
    R.connected R.bounded R.full R.skip R.zero hDis
  obtain ⟨P,h,H,_,φ,θ,_,m,a,D,Ex,E,_,V,hsc,hcard,hneq,hcomplete,hinc,herr⟩:=
    actual_cycle_complete_with_ends M hd L hOb hOs hC hF hN
  have hKfill(i:Fin p):K i⊆filledJuliaSet d c:=by
    rintro z ⟨w,hw,rfl⟩
    exact littleCycle_subset_filled (by omega) R.L (mem_littleCycle.2 ⟨i.val,i.isLt,w,hw,rfl⟩)
  have hOnto:∀t:ℝ,0<t→∃Z∈outerF O,Z∩physicalDomain O K⊆P none ''S (min t (h none)):=by
    intro t ht
    obtain ⟨C,hCO,hCc,hCsub⟩:=Ex.outer (min t (h none)) (lt_min ht (H.pos none))
    exact ⟨Cᶜ,⟨C,hCO,hCc,subset_rfl⟩,fun z hz=>hCsub ⟨hz.2,hz.1⟩⟩
  have hOut:=actual_primitive_outer_height hd hc hKfill (H.af none) hOnto
  have hOutW:1/h none≤4*Real.pi:=by
    have hm:0<1/(4*Real.pi):=by positivity
    have he:=one_div_le_one_div_of_le hm hOut
    simpa using he
  have hW:0<1/h (some (phase 0)):=one_div_pos.mpr (H.pos _)
  have hSc:∀i,1/h (some i)≤1*(1/h (some (phase 0))):=fun i=>by simpa only [one_mul] using (hsc i).2
  obtain ⟨A,b,idx,forward,hrep,hrev,hwt,hsrc,htgt,hlw,hall⟩:=actual_complete_arcs H a D hW
    (show (1:ℝ)≤1 by norm_num) (show (1:ℝ)≤1.05 by norm_num) hSc hcard hcomplete hinc herr
  refine ⟨M,L,P,h,H,φ,θ,m,a,D,A,b,idx,forward,hOb,hOs,hC,hF,hN,E,V,Ex,hOutW,?_,hrep,hrev,hwt,hsrc,htgt,hlw,hall⟩
  intro i
  rw [hlw i]
  exact (hsc (phase i)).1

end GeneralMultibrot.ActualPrimitivePhysicalDiagram

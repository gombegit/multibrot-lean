/- Actual primitive diagram with oriented support distinction, all exact physical contour refinements, and same-system trimmed collar cutoff. Originals preserved with SHA archive. -/
module
public import GeneralMultibrot.ActualPrimitivePhysicalDiagram
public import GeneralMultibrot.PrimitiveActualCompleteArcsDistinct
public import GeneralMultibrot.ActualPrimitiveCanonicalMarkedTower
public import GeneralMultibrot.ActualPrimitiveCycleNeighborhoods
public import GeneralMultibrot.ActualGRLocalReturnShrink
public import GeneralMultibrot.ActualPrimitiveOriginalCoreComponents
public import GeneralMultibrot.ActualPrimitiveCanonicalContours
public import GeneralMultibrot.ActualPrimitiveTrimmedEndGeometryChain
public import GeneralMultibrot.ActualPrimitiveCanonicalHomotopyIff
@[expose] public section
/- Preserved original source: ActualPrimitivePhysicalDiagramDistinct.lean -/
section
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
open GeneralMultibrot.PrimitiveFullPuncturedPreimage GeneralMultibrot.PrimitiveActualCompleteArcsDistinct
open GeneralMultibrot.ActualPrimitivePhysicalDiagram
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.ActualPrimitiveOuterWidth
open GeneralMultibrot.ActualPrimitiveCycleNeighborhoods GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.ActualPrimitivePhysicalDiagramDistinct
set_option maxHeartbeats 4500000

variable {d p:ℕ}[NeZero p]{c:ℂ}

theorem actual_primitive_physical_diagram_with_distinctness (hd:2≤d)(hp:2≤p)(hc:c∈multibrotSet d)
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
      (∀ c : Arc P h,c.e≠none→c.f≠none→2<c.wid→∃ α,c.Eqv (b α) ∧ A.X α=c.wid-2)∧
      (∀α β,α≠β→¬(b α).Eqv (b β))∧
      A.horiz=∑j,if (a j).e=none∨(a j).f=none then 0 else D.X j:=by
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
  obtain ⟨A,b,idx,forward,hrep,hrev,hwt,hsrc,htgt,hlw,hall,hDistinct,hMass⟩:=actual_complete_arcs_with_distinctness H a D hW
    (show (1:ℝ)≤1 by norm_num) (show (1:ℝ)≤1.05 by norm_num) hSc hcard hneq hcomplete hinc herr
  refine ⟨M,L,P,h,H,φ,θ,m,a,D,A,b,idx,forward,hOb,hOs,hC,hF,hN,E,V,Ex,hOutW,?_,hrep,hrev,hwt,hsrc,htgt,hlw,hall,hDistinct,hMass⟩
  intro i
  rw [hlw i]
  exact (hsc (phase i)).1

end GeneralMultibrot.ActualPrimitivePhysicalDiagramDistinct

end

/- Preserved original source: ActualPrimitiveRefiningAllContours.lean -/
section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.PrimitiveActualCycleDiagram GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualMarkedCover
open GeneralMultibrot.ActualPrimitiveClosedMarkedTower GeneralMultibrot.ActualPrimitiveOriginalCoreComponents
namespace GeneralMultibrot.ActualPrimitiveRefiningAllContours
set_option maxHeartbeats 3300000

theorem actual_refining_all_marked_contours {d p:ℕ}[NeZero p]{c:ℂ}{O:Set ℂ}{K:Fin p→Set ℂ}
    (M:PolynomialPhaseNeighborhoods d p c O K)(L:PhysicalHoles O K)
    (hOb:IsBounded O)(hOs:IsSimplyConnected O)(hConn:∀i,IsPreconnected (K i))
    (hFull:∀i,IsPreconnected (K i)ᶜ)(hNon:∀i,(K i).Nontrivial)
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys (physicalDomain O K) (physicalF O K) P h)
    {φ θ:Fin p→ℂ→ℂ}(E:∀i,ExteriorPair (K i) (φ i) (θ i))
    (A:∀i,UniversalEnd (physicalDomain O K) (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i)))
    (y:Fin p→ℝ)(hy:∀i,0<y i∧y i<h (some i)/2):
    ∃T:ℕ→Marked d p c,∃U:∀m,Outer (T m),(∀m,(U m).U=O)∧RefiningMarks T∧
      (∀m (i:ZMod p),(T m).K i=K (phase i)∧TauCeti.IsJordanDomain ((T m).B i)∧
        (T m).B i=(T m).K i∪P (some (phase i)) '' S (y (phase i)/((m:ℝ)+1))∧
        frontier ((T m).B i)=(fun t:ℝ=>P (some (phase i)) ((t:ℂ)+((y (phase i)/((m:ℝ)+1)):ℂ)*I)) '' Icc 0 1)∧
      (∀m i,closure ((T m).B i)⊆O)∧∀m,Pairwise (Disjoint on fun i=>closure ((T m).B i)):=by
  let z:ℕ→Fin p→ℝ:=fun m i=>y i/((m:ℝ)+1)
  have hZ(m:ℕ)(i:Fin p):0<z m i∧z m i<h (some i)/2:=by
    refine ⟨div_pos (hy i).1 (by positivity),?_⟩
    have hLe:z m i≤y i:=div_le_self (hy i).1.le (by linarith [show 0≤(m:ℝ) by positivity])
    exact hLe.trans_lt (hy i).2
  choose T U hU hT hTcl hTsep hTcol using fun m=>actual_closed_low_marked_tower M L hOb hOs hConn H E A (z m) (hZ m)
  have hK(m:ℕ)(i:ZMod p):(T m).K i=(T 0).K i:= (hT m i).1.trans (hT 0 i).1.symm
  have hLt(m:ℕ)(i:Fin p):z (m+1) i<z m i:=by
    dsimp [z];push_cast
    exact div_lt_div_of_pos_left (hy i).1 (by positivity) (by linarith)
  have hNest(m:ℕ)(i:ZMod p):closure ((T (m+1)).B i)⊆(T m).B i:=by
    rw [closure_eq_self_union_frontier,(hT (m+1) i).2.2.2,(hT (m+1) i).2.2.1,(hT (m+1) i).1,
      (hT m i).2.2.1,(hT m i).1]
    apply union_subset
    · exact union_subset subset_union_left ((image_mono (S_mono (hLt m _).le)).trans subset_union_right)
    · rintro _ ⟨t,ht,rfl⟩
      exact Or.inr ⟨(t:ℂ)+(z (m+1) (phase i):ℂ)*I,by simp [S,(hZ (m+1) _).1,hLt],rfl⟩
  have hCore(i:ZMod p):(⋂m,closure ((T m).B i))=(T 0).K i:=by
    ext w;constructor
    · intro hw
      by_contra hn
      have hnK:w∉K (phase i):=by rwa [←(hT 0 i).1]
      have hN:({w}:Set ℂ)ᶜ∈physicalF O K (some (phase i)):=
        isClosed_singleton.isOpen_compl.mem_nhdsSet.2 (fun z hz hv=>hnK ((mem_singleton_iff.1 hv) ▸ hz))
      obtain ⟨ε,hε,hLow⟩:=(H.af (some (phase i))).low _ hN
      obtain ⟨m,hm⟩:=exists_nat_gt (y (phase i)/ε)
      have hSmall:z m (phase i)<ε:=by
        dsimp [z]
        apply (div_lt_iff₀ (by positivity :0<(m:ℝ)+1)).2
        have hM: y (phase i)<(m:ℝ)*ε:=(div_lt_iff₀ hε).1 hm
        nlinarith
      have hW:=mem_iInter.1 hw m
      rw [closure_eq_self_union_frontier,(hT m i).2.2.2,(hT m i).2.2.1,(hT m i).1] at hW
      rcases hW with (hKW|⟨t,ht,he⟩)|⟨t,ht,he⟩
      · exact hnK hKW
      · exact (hLow t (S_mono ((hZ m _).2.le.trans (half_le_self (H.pos _).le)) ht) (ht.2.trans hSmall)) (mem_singleton_iff.2 he)
      · let v:ℂ:=(t:ℂ)+(z m (phase i):ℂ)*I
        have hv:v∈S (h (some (phase i))):=by simp [S,v,(hZ m _).1,(hZ m _).2.trans (half_lt_self (H.pos _))]
        exact (hLow v hv (by simpa [v] using hSmall)) (mem_singleton_iff.2 he)
    · intro hw;apply mem_iInter.2;intro m;exact subset_closure ((T m).Ksub i ((hK m i).symm ▸ hw))
  have hR:RefiningMarks T:=⟨hK,hNest,hCore,fun i=>(hT 0 i).1.symm ▸ L.compact (phase i),
    fun i=>(hT 0 i).1.symm ▸ hFull (phase i),fun i=>(hT 0 i).1.symm ▸ hNon (phase i)⟩
  refine ⟨T,U,hU,hR,?_,fun m i=>(hTcl m i).2,hTsep⟩
  intro m i
  simpa only [z,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one] using hT m i

end GeneralMultibrot.ActualPrimitiveRefiningAllContours

end

/- Preserved original source: ActualPrimitiveTrimmedClassLowSystem.lean -/
section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.PrimitiveCanonicalProperClass GeneralMultibrot.RouteArcCount
open GeneralMultibrot.PrimitiveProperHomotopyTails
namespace GeneralMultibrot.ActualPrimitiveTrimmedClassLowSystem
set_option maxHeartbeats 2500000

variable {ι:Type}[Fintype ι]{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(L:LowSystem H)(a:ι→ℝ)(ha:∀e,0≤a e∧a e<L.k e/2)

/-- The genuine raw low collar on the true trimmed surface. -/
def Ocut (e:ι):Set (trimmed H L a):=Subtype.val ⁻¹' (P e '' S (L.k e))

/-- The old compact low-core avoids every actual removed trim and
is the exact complement of the true trimmed low-collar union. -/
theorem actual_trimmed_low_system:
    (∀e,IsOpen (Ocut H L a e))∧Pairwise (Disjoint on Ocut H L a)∧
    IsCompact ((⋃e,Ocut H L a e)ᶜ:Set (trimmed H L a)):=by
  refine ⟨fun i=>(image_open (H.af i) (isOpen_S _) (S_mono ((L.half i).trans (half_le_self (H.pos i).le)))).preimage continuous_subtype_val,?_,?_⟩
  · intro i j hij
    apply disjoint_left.2
    intro z hi hj
    exact disjoint_left.1 (Odisj H L hij) (show (⟨(z:ℂ),z.2.1⟩:Y)∈O H L i from hi) (show (⟨(z:ℂ),z.2.1⟩:Y)∈O H L j from hj)
  · rw [Subtype.isCompact_iff]
    have he:Subtype.val '' ((⋃e,Ocut H L a e)ᶜ:Set (trimmed H L a))=Y\⋃e,P e '' S (L.k e):=by
      ext z;constructor
      · rintro ⟨w,hw,rfl⟩
        exact ⟨w.2.1,fun hh=>by obtain ⟨i,hi⟩:=mem_iUnion.1 hh;exact hw (mem_iUnion.2 ⟨i,hi⟩)⟩
      · intro hz
        have hzT:z∈trimmed H L a:=⟨hz.1,fun i w hw hP=>False.elim (hz.2 (mem_iUnion.2 ⟨i,w,hw,hP⟩))⟩
        exact ⟨⟨z,hzT⟩,fun hh=>by obtain ⟨i,hi⟩:=mem_iUnion.1 hh;exact hz.2 (mem_iUnion.2 ⟨i,hi⟩),rfl⟩
    rw [he];exact L.coreCompact

include ha in
lemma push_maps (e:ι):MapsTo (radialPush (a e) (L.k e/2)) (Ioo 0 (L.k e)) (Ioo (a e) (L.k e)):=by
  intro t ht
  let r:=L.k e/2
  have hr:0<r:=half_pos (L.pos e)
  have hu:a e<r:=(ha e).2
  rcases le_or_gt t r with htr|htr
  · change radialPush (a e) r t∈Ioo (a e) (L.k e)
    rw [radialPush_low hr htr]
    have hM:0<(r-a e)/r:=div_pos (sub_pos.2 hu) hr
    have hMul:=mul_le_mul_of_nonneg_left htr hM.le
    rw [div_mul_cancel₀ _ hr.ne'] at hMul
    have hB:a e+(r-a e)/r*t≤r:=by linarith
    exact ⟨lt_add_of_pos_right _ (mul_pos hM ht.1),hB.trans_lt (half_lt_self (L.pos e))⟩
  · change radialPush (a e) r t∈Ioo (a e) (L.k e)
    rw [radialPush_high hr htr.le]
    exact ⟨hu.trans htr,ht.2⟩

include ha in
/-- The actual forward trim of a point low in its original chart
is still low in the same physical trimmed collar. -/
theorem actual_forward_trim_low
    {E:trimmed H L (fun _=>0)≃ₜtrimmed H L a}
    (hE:∀x,(E x:ℂ)=radialMap H L (fun _=>0) (fun e=>radialPush (a e) (L.k e/2)) x)
    (e:ι){z:trimmed H L (fun _=>0)}(hz:(z:ℂ)∈P e '' S (L.k e)):
    E z∈Ocut H L a e:=by
  obtain ⟨w,hw,hP⟩:=hz
  have hEq:(E z:ℂ)=P e (radialLift (radialPush (a e) (L.k e/2)) w):=by
    rw [hE]
    exact radialMap_eq H L (fun _=>le_rfl) (fun e=>(ha e).1) (push_maps H L a ha) hw hP
  refine ⟨radialLift (radialPush (a e) (L.k e/2)) w,?_,hEq.symm⟩
  have hM:=push_maps H L a ha e hw
  change (radialLift (radialPush (a e) (L.k e/2)) w).im∈Ioo 0 (L.k e)
  rw [radialLift_im]
  exact ⟨lt_of_le_of_lt (ha e).1 hM.1,hM.2⟩

end GeneralMultibrot.ActualPrimitiveTrimmedClassLowSystem

end

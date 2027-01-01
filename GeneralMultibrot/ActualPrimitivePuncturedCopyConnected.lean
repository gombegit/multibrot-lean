/- The punctured primitive-copy continuation uses actual retained
one-point cuts INSIDE compact connected subsets of the punctured
limb. Compactness of the unpunctured limb alone does not suffice.
The precise external geometric input is the wake decomposition of
Schleicher, On Fibers and Local Connectivity of Mandelbrot and
Multibrot Sets, Theorem 4.1 (arXiv:math/9902155), in all degrees.
No tuning homeomorphism or MLC premise occurs. -/
module
public import GeneralMultibrot.ActualNarrowRetainedCutExport
public import GeneralMultibrot.ActualNarrowCopyCutConnectivity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.CutTopology GeneralMultibrot.ActualNarrowCopyCutConnectivity
open GeneralMultibrot.ActualNarrowRetainedCutExport GeneralMultibrot.ActualNarrowGateCore
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.PreperiodicParameterLanding
namespace GeneralMultibrot.ActualPrimitivePuncturedCopyConnected
set_option maxHeartbeats 3000000

/-- If the punctured limb is the central punctured component
closure plus actual compact attached closed sublimbs, then its
points can be joined to a single anchor by compact connected
subsets entirely avoiding the original root. This is stronger
than mere connectedness of the punctured limb. -/
theorem compact_connectors_from_limb_decomposition
    {X:Type*}[TopologicalSpace X] {T H:Set X}{a:X}
    (hH:IsPathConnected H)(hHT:H⊆T)(ha:a∈H)
    {ι:Type*}(S:ι→Set X)(hS:∀i,IsCompact (S i)∧IsPreconnected (S i))
    (hST:∀i,S i⊆T)(hA:∀i,(S i∩H).Nonempty)
    (hCov:T⊆H∪⋃i,S i):
    ∀x∈T,∃C:Set X,IsCompact C∧IsPreconnected C∧C⊆T∧a∈C∧x∈C:=by
  have base(w:X)(hw:w∈H):∃C:Set X,IsCompact C∧IsPreconnected C∧C⊆T∧a∈C∧w∈C:=by
    let J:=hH.joinedIn a ha w hw
    let γ:=J.somePath
    refine ⟨range γ,isCompact_range γ.continuous,(isConnected_range γ.continuous).isPreconnected,
      (range_subset_iff.2 J.somePath_mem).trans hHT,⟨0,γ.source⟩,⟨1,γ.target⟩⟩
  intro x hx
  rcases hCov hx with h|h
  · exact base x h
  · obtain ⟨i,hi⟩:=mem_iUnion.1 h
    obtain ⟨w,hwS,hwH⟩:=hA i
    obtain ⟨C,hCc,hC,hCT,haC,hwC⟩:=base w hwH
    exact ⟨C∪S i,hCc.union (hS i).1,hC.union w hwC hwS (hS i).2,
      union_subset hCT (hST i),Or.inl haC,Or.inr hi⟩

/-- Retained-cut formula restricts literally to any compact
connected subset C of the original limb. In particular its
intersection with the original N contains both specified
endpoints if they belong to C∩N. -/
theorem compact_cut_retention_inside_limb
    {X:Type*}[TopologicalSpace X][LocallyConnectedSpace X][T2Space X]
    {M K N C:Set X} (hKM:K⊆M)(hNK:N⊆K)(hCK:C⊆K)
    (hC:IsPreconnected C)(hCc:IsCompact C)
    (hSep:∀x∈K,x∉N→∃(L:Set X)(v b:X),Line M L v∧N⊆side L b∧x∉side L b):
    IsCompact (C∩N)∧IsPreconnected (C∩N):=by
  classical
  let I:={x:X//x∈K∧x∉N}
  choose L v b hL hRet hEx using (fun i:I=>hSep i i.2.1 i.2.2)
  have hEq:C∩N=C∩⋂i:I,side (L i) (b i):=by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1,mem_iInter.2 fun i=>hRet i hx.2⟩
    · intro hx
      refine ⟨hx.1,?_⟩
      by_contra hn
      exact hEx ⟨x,hCK hx.1,hn⟩ (mem_iInter.1 hx.2 ⟨x,hCK hx.1,hn⟩)
  rw [hEq]
  exact ⟨hCc.inter_right (isClosed_iInter fun i=>isClosed_side (hL i).1 _),
    retained_sides_preconnected (hCK.trans hKM) hC hCc L v b hL⟩

/-- Any true compact connectors avoiding r in the ambient limb can
be cut down to compact connectors in the exact same narrow copy,
with the same two endpoints. Connectedness of N\{r} follows. -/
theorem punctured_copy_connected_from_compact_connectors
    {X:Type*}[TopologicalSpace X][LocallyConnectedSpace X][T2Space X]
    {M K N:Set X}{r a:X}(hKM:K⊆M)(hNK:N⊆K)(ha:a∈N\{r})
    (hCon:∀x∈K\{r},∃C:Set X,IsCompact C∧IsPreconnected C∧C⊆K\{r}∧a∈C∧x∈C)
    (hSep:∀x∈K,x∉N→∃(L:Set X)(v b:X),Line M L v∧N⊆side L b∧x∉side L b):
    IsConnected (N\{r}):=by
  refine ⟨⟨a,ha⟩,?_⟩
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U V hU hV hUV hDis
  rcases hUV ha with hUa|hVa
  · left
    intro x hx
    obtain ⟨C,hCc,hC,hCK,haC,hxC⟩:=hCon x ⟨hNK hx.1,hx.2⟩
    have hCN:C∩N⊆N\{r}:=fun z hz=>⟨hz.2,(hCK hz.1).2⟩
    have hConn: IsPreconnected (C∩N):=
      (compact_cut_retention_inside_limb hKM hNK (hCK.trans sdiff_subset) hC hCc hSep).2
    rcases (isPreconnected_iff_subset_of_disjoint.1 hConn) U V hU hV
      (hCN.trans hUV) (by apply Set.eq_empty_iff_forall_notMem.2;intro z hz;
                           exact (Set.eq_empty_iff_forall_notMem.1 hDis z) ⟨hCN hz.1,hz.2⟩) with h|h
    · exact h ⟨hxC,hx.1⟩
    · exact False.elim ((Set.eq_empty_iff_forall_notMem.1 hDis a) ⟨ha,hUa,h ⟨haC,ha.1⟩⟩)
  · right
    intro x hx
    obtain ⟨C,hCc,hC,hCK,haC,hxC⟩:=hCon x ⟨hNK hx.1,hx.2⟩
    have hCN:C∩N⊆N\{r}:=fun z hz=>⟨hz.2,(hCK hz.1).2⟩
    have hConn: IsPreconnected (C∩N):=
      (compact_cut_retention_inside_limb hKM hNK (hCK.trans sdiff_subset) hC hCc hSep).2
    rcases (isPreconnected_iff_subset_of_disjoint.1 hConn) U V hU hV
      (hCN.trans hUV) (by apply Set.eq_empty_iff_forall_notMem.2;intro z hz;
                           exact (Set.eq_empty_iff_forall_notMem.1 hDis z) ⟨hCN hz.1,hz.2⟩) with h|h
    · exact False.elim ((Set.eq_empty_iff_forall_notMem.1 hDis a) ⟨ha,h ⟨haC,ha.1⟩,hVa⟩)
    · exact h ⟨hxC,hx.1⟩

/-- Exact canonical actual-copy caller. The explicitly separated
hlCov is Schleicher Theorem 4.1's true limb coverage, not a
connectedness assumption on the actual copy. Closed sublimb
compactness/connectedness follow independently from actual_closed_limb.
Each sublimb excludes r and attaches to the same punctured
hyperbolic closure, because its internal denominator is ≥2. -/
theorem actual_canonical_narrow_offroot_connected_from_gate
    {d n:ℕ}(hd:2≤d){r c₀ q₀ a:ℂ}{A B:ℝ}{P₀ V₀:Set ℂ}
    (G₀:Gate (n:=n) hd c₀ q₀ A B 1 P₀ V₀)
    (hRoot:∃N:ℕ,0<N∧∃b:ℂ,orbitPoint d r b N=b∧cycleMultiplier d r b N=1)
    (hRA:Tendsto (ParameterRaysCore.rayPt (canonicalExteriorData d hd) (phaseAngle A)) (𝓝[>]0) (𝓝 r))
    (hRB:Tendsto (ParameterRaysCore.rayPt (canonicalExteriorData d hd) (phaseAngle B)) (𝓝[>]0) (𝓝 r))
    (hRefWake:c₀∈Wake (canonicalExteriorData d hd) A B r (parameterStrip (canonicalExteriorData d hd) (1,(A+B)/2)))
    (hPortrait:∀c∈multibrotSet d,c∈Wake (canonicalExteriorData d hd) A B r
      (parameterStrip (canonicalExteriorData d hd) (1,(A+B)/2))→
      ∃q:ℂ,∃P V:Set ℂ,Gate (n:=n) hd c q A B 1 P V∧1<‖cycleMultiplier d c q n‖)
    {jA jB:ℤ}(hjA:(d:ℝ)^n*A=A+jA)(hjB:(d:ℝ)^n*B=B+jB)
    (ha:a∈actualNarrowCopy hd (canonicalExteriorData d hd) n A B r\{r})
    {H:Set ℂ}(hH:IsPathConnected H)(haH:a∈H)
    (hHT:H⊆Limb (canonicalExteriorData d hd) A B r (parameterStrip (canonicalExteriorData d hd) (1,(A+B)/2))\{r})
    {ι:Type*}(S:ι→Set ℂ)(hS:∀i,IsCompact (S i)∧IsPreconnected (S i))
    (hST:∀i,S i⊆Limb (canonicalExteriorData d hd) A B r (parameterStrip (canonicalExteriorData d hd) (1,(A+B)/2))\{r})
    (hA:∀i,(S i∩H).Nonempty)
    (hCov:Limb (canonicalExteriorData d hd) A B r (parameterStrip (canonicalExteriorData d hd) (1,(A+B)/2))\{r}⊆H∪⋃i,S i):
    IsConnected (actualNarrowCopy hd (canonicalExteriorData d hd) n A B r\{r}):=by
  obtain ⟨hNK,hSep⟩:=actual_narrow_copy_cut_separators_from_gate_profile hd G₀ hRoot hRA hRB hRefWake hPortrait hjA hjB
  obtain ⟨_,_,hKM,_⟩:=actual_closed_limb hd (canonicalExteriorData d hd) hRA hRB
    (a:=parameterStrip (canonicalExteriorData d hd) (1,(A+B)/2))
  exact punctured_copy_connected_from_compact_connectors hKM hNK ha
    (compact_connectors_from_limb_decomposition hH hHT haH S hS hST hA hCov) hSep

end GeneralMultibrot.ActualPrimitivePuncturedCopyConnected

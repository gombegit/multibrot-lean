/- Source-only corrected-map integration; not a post-recovery kernel lock. -/
/- The literal closed/open fine islands on the actual regular
Galois surface. Filling a previously visited island means including
its genuinely punctured regular interior, not adding an artificial
simply connected disk. This is the exact Arch consumed by the
degree-independent RouteOrder proof. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoIslandDown
public import GeneralMultibrot.RouteOrderA
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoRawUpperChain
open GeneralMultibrot.ActualPrimitivePseudoTargetEndAtlas
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoUpperMarkedEnds
open GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp GeneralMultibrot.ActualPrimitivePhysicalCollarClamp
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.PrimitiveActualRegularCover GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.ActualPrimitiveFixedHeightCollar GeneralMultibrot.ActualPrimitivePseudoRegularCover
namespace GeneralMultibrot.ActualPrimitivePseudoUpperArch
set_option maxHeartbeats 2800000
set_option Elab.async false
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer
variable {S:Type}[TopologicalSpace S]
variable (G:S→↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer))(hG:IsCoveringMap G)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)

def physicalG {V:Set ℂ}(G:S→V):S→ℂ:=fun z=>(G z).val
include hG in
theorem physical_g_continuous:Continuous (physicalG G):=continuous_subtype_val.comp hG.continuous
theorem regular_target_open:IsOpen X₀:=ActualPrimitivePseudoGaloisFrame.targetOpen (τ:=τ) Q.O.outer

include Q hG in
theorem physical_g_open:IsOpenMap (physicalG G):=
  (regular_target_open Q).isOpenEmbedding_subtypeVal.isOpenMap.comp hG.isOpenMap

theorem large_fill_pairwise :Pairwise (Disjoint on fun i:ZMod p=>fill (K:=K) (P:=P) (phase i) (Rbig Q i)):=by
  intro i j hij
  have hp:phase i≠phase j:=(ZMod.finEquiv p).symm.injective.ne hij
  apply disjoint_left.2
  intro z hz hz'
  change z∈K (phase i)∪P (some (phase i)) '' CanonicalQuadCore.S (Rbig Q i) at hz
  change z∈K (phase j)∪P (some (phase j)) '' CanonicalQuadCore.S (Rbig Q j) at hz'
  have hH(i:ZMod p):Rbig Q i≤h (some (phase i))/2:=
    ((radius_bounds Q (some (phase i))).2.2.le.trans (Q.L.half _))
  have hMap(i:ZMod p)(w:ℂ)(hw:w∈CanonicalQuadCore.S (Rbig Q i)):
      P (some (phase i)) w∈physicalDomain U K:=
    (H.af _).maps (S_mono ((hH i).trans (half_le_self (H.pos _).le)) hw)
  rcases hz with hki|⟨x,hx,he⟩
  · rcases hz' with hkj|⟨y,hy,he'⟩
    · exact disjoint_left.1 (C.disj _ _ hp) hki hkj
    · exact (hMap j y hy).2 (mem_iUnion.2 ⟨phase i,he'.symm ▸ hki⟩)
  · rcases hz' with hkj|⟨y,hy,he'⟩
    · exact (hMap i x hx).2 (mem_iUnion.2 ⟨phase j,he.symm ▸ hkj⟩)
    · exact hp (Option.some.inj (actual_sys_half_distinct H (S_mono (hH i) hx) (S_mono (hH j) hy) (he.trans he'.symm)))

theorem actual_island_region_disjoint (i j:ZMod p)(hij:i≠j):
    Disjoint (islandRegion Q G i) (islandRegion Q G j):=
  (large_fill_pairwise Q hij).preimage (physicalG G)

include hG Ex in
theorem actual_island_component_open (J:Isl Q G):IsOpen J.2.val:=by
  obtain ⟨z,hz,hJ⟩:=J.2.property
  letI:LocallyPathConnectedSpace X₀:=(regular_target_open Q).locallyPathConnectedSpace
  letI:LocallyPathConnectedSpace S:=hG.isLocalHomeomorph.locallyPathConnectedSpace
  have hR:=radius_bounds Q (some (phase J.1))
  rw [hJ]
  exact (((actual_large_open Q J.1 (Rbig Q J.1) hR.2.1 hR.2.2 Ex).preimage hG.continuous)).connectedComponentIn

theorem actual_island_component_sub (J:Isl Q G):J.2.val⊆islandRegion Q G J.1:=by
  obtain ⟨z,hz,hJ⟩:=J.2.property
  rw [hJ]
  exact connectedComponentIn_subset _ _

theorem actual_island_component_at (i:ZMod p)(z:S)(hz:z∈islandRegion Q G i):
    ∃J:Isl Q G,J.1=i∧z∈J.2.val:=
  ⟨islAt Q G i z hz,rfl,mem_connectedComponentIn hz⟩

theorem actual_component_mark_unique (J J':Isl Q G){z:S}(hz:z∈J.2.val)(hz':z∈J'.2.val):J=J':=by
  have hPhase:J.1=J'.1:=by
    by_contra hn
    exact disjoint_left.1 (actual_island_region_disjoint Q G _ _ hn)
      (actual_island_component_sub Q G J hz) (actual_island_component_sub Q G J' hz')
  rcases J with ⟨i,⟨V,hV⟩⟩
  rcases J' with ⟨i',⟨V',hV'⟩⟩
  change i=i' at hPhase
  subst i'
  change z∈V at hz
  change z∈V' at hz'
  obtain ⟨x,hx,hxV⟩:=hV
  obtain ⟨y,hy,hyV⟩:=hV'
  rw [hxV] at hz
  rw [hyV] at hz'
  have hEq:V=V':=hxV.trans ((connectedComponentIn_eq hz).trans ((connectedComponentIn_eq hz').symm.trans hyV.symm))
  exact congrArg (fun V : {W:Set S|∃x∈islandRegion Q G i,W=connectedComponentIn (islandRegion Q G i) x}=> (⟨i,V⟩:Isl Q G)) (Subtype.ext hEq)

def fineClosed (J:Isl Q G):Set S:=J.2.val∩physicalG G ⁻¹' closure (Q.M.B J.1)
def fineOpen (J:Isl Q G):Set S:=J.2.val∩G ⁻¹' small Q J.1

include hG Ex in
theorem fine_open_isOpen (J:Isl Q G):IsOpen (fineOpen Q G J):=
  (actual_island_component_open Q G hG Ex J).inter ((Q.M.Bopen J.1).preimage (physical_g_continuous Q G hG))

theorem fine_open_sub (J:Isl Q G):fineOpen Q G J⊆fineClosed Q G J:=fun z hz=>⟨hz.1,subset_closure hz.2⟩

include hG Ex in
theorem fine_closed_isClosed (J:Isl Q G):IsClosed (fineClosed Q G J):=by
  rw [←isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  by_cases hX:physicalG G x∈closure (Q.M.B J.1)
  · have hR:=radius_bounds Q (some (phase J.1))
    have hLarge:x∈islandRegion Q G J.1:=actual_closed_fine_in_large Q J.1 (Rbig Q J.1) hR.2.1 hR.2.2 (G x) hX
    obtain ⟨J',hJ',hxJ⟩:=actual_island_component_at Q G J.1 x hLarge
    filter_upwards [(actual_island_component_open Q G hG Ex J').mem_nhds hxJ] with y hy
    intro hy'
    have he:J'=J:=actual_component_mark_unique Q G J' J hy hy'.1
    exact hx ⟨he ▸ hxJ,hX⟩
  · exact mem_of_superset ((isClosed_closure.isOpen_compl.preimage (physical_g_continuous Q G hG)).mem_nhds hX)
      (fun y hy hy'=>hy hy'.2)

include hG Ex in
theorem fine_closed_dense (J:Isl Q G):fineClosed Q G J⊆closure (fineOpen Q G J):=by
  intro x hx
  have hOp:IsOpen J.2.val:=actual_island_component_open Q G hG Ex J
  apply _root_.mem_closure_iff.2
  intro O hO hxO
  have hU:IsOpen (O∩J.2.val):=hO.inter hOp
  have hIm:IsOpen (physicalG G '' (O∩J.2.val)):=physical_g_open Q G hG _ hU
  obtain ⟨u,hu,hB⟩:=_root_.mem_closure_iff.1 hx.2 _ hIm (mem_image_of_mem _ ⟨hxO,hx.1⟩)
  obtain ⟨z,hz,rfl⟩:=hu
  exact ⟨z,hz.1,hz.2,hB⟩

/-- The genuine punctured Galois surface's exact fine islands. -/
def arch [Finite (Isl Q G)]:GeneralMultibrot.RouteOrder.Arch S (Isl Q G) where
  isle:=fineClosed Q G
  intr:=fineOpen Q G
  W:=univ
  fin:=inferInstance
  closed:=fine_closed_isClosed Q G hG Ex
  io:=fine_open_isOpen Q G hG Ex
  disj:=by
    intro J J' z hz hz'
    change z∈J.2.val∩physicalG G ⁻¹' closure (Q.M.B J.1) at hz
    change z∈J'.2.val∩physicalG G ⁻¹' closure (Q.M.B J'.1) at hz'
    exact actual_component_mark_unique Q G J J' hz.1 hz'.1
  sub:=fine_open_sub Q G
  dense:=fine_closed_dense Q G hG Ex

theorem in_fine_of_target (i:ZMod p)(z:S)(hz:physicalG G z∈Q.M.B i):
    ∃J:Isl Q G,J.1=i∧z∈fineOpen Q G J:=by
  have hR:=radius_bounds Q (some (phase i))
  have hL:z∈islandRegion Q G i:=actual_small_large Q i (Rbig Q i) hR.2.1 hz
  refine ⟨islAt Q G i z hL,rfl,mem_connectedComponentIn hL,hz⟩

/-- The regular thin upper surface from the actual physical factor
and the closed-up route surface have exactly the same open interior;
closed fine island boundaries are retained only by the latter. -/
theorem arch_S_empty_iff [Finite (Isl Q G)] (z:S):
    z∈(arch Q G hG Ex).S ∅↔∀i:ZMod p,physicalG G z∉Q.M.B i:=by
  constructor
  · intro hz i hi
    obtain ⟨J,hJ,hF⟩:=in_fine_of_target Q G i z hi
    exact hz.2 (mem_iUnion.2 ⟨J,mem_iUnion.2 ⟨by simp,hF⟩⟩)
  · intro hz
    refine ⟨trivial,?_⟩
    intro h
    obtain ⟨J,hJ⟩:=mem_iUnion.1 h
    obtain ⟨_,hF⟩:=mem_iUnion.1 hJ
    exact hz J.1 hF.2

end GeneralMultibrot.ActualPrimitivePseudoUpperArch

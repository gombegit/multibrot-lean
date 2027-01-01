/- Corrected actual same prior/fine data support finite retained
generation and new positive-boundary transfer. No global conjugacy. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoPriorBaseMarks
public import GeneralMultibrot.ActualPrimitivePseudoClosedComponents
public import GeneralMultibrot.ActualPrimitiveRetainedBandBounds
public import GeneralMultibrot.ActualPrimitiveCollarProduct
public import GeneralMultibrot.ActualPrimitivePseudoThinSourceHoles
public import GeneralMultibrot.ActualPrimitiveFullSemiClosedCollar
public import GeneralMultibrot.ActualPrimitivePseudoPriorFiniteTransfer
public import GeneralMultibrot.ActualPrimitiveNestedPhysicalConc
public import GeneralMultibrot.ActualPrimitiveCompletedBlockFill
public import GeneralMultibrot.ActualPrimitivePrunedLiteralSlice
public import GeneralMultibrot.ActualPrimitiveFiniteGenerationFromContours
public import GeneralMultibrot.ActualPrimitiveNewPositiveBoundaryTransfer
public import GeneralMultibrot.ActualPrimitiveOldLevelRetention
public import GeneralMultibrot.ActualPrimitivePseudoPriorAllCrossings
public import GeneralMultibrot.ActualPrimitiveLiteralBaseOrientation
public import GeneralMultibrot.ActualPrimitivePseudoCompleteDiagramRows
public import GeneralMultibrot.ActualPrimitiveCertifiedCoarseCrossing
public import GeneralMultibrot.ActualPrimitivePseudoWalkBaseAssembly
public import GeneralMultibrot.ActualPrimitiveAllCrossingsFamily
public import GeneralMultibrot.ActualPrimitivePseudoRegisteredLevel
public import GeneralMultibrot.ActualPrimitivePseudoInverseJordan
public import GeneralMultibrot.ActualPrimitiveRetainedCrossingFamily
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
public import GeneralMultibrot.ActualPlanarLevelArch
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoPreparedWithPrior
open GeneralMultibrot.ActualPrimitivePseudoJointAtlasBeforeRefinement GeneralMultibrot.ActualPrimitivePseudoOriginalCoreComponents
open GeneralMultibrot.ActualPrimitivePseudoUniformCoreCutoff GeneralMultibrot.ActualPrimitivePseudoRefinement
open GeneralMultibrot.ActualPlanarLevelArch
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap GeneralMultibrot.ActualPrimitivePseudoInverseJordan
open GeneralMultibrot.ActualPrimitiveRegisteredProject GeneralMultibrot.ActualPrimitiveRetainedCrossingFamily
open GeneralMultibrot.ActualPrimitivePhysicalTrimFrame GeneralMultibrot.ActualPrimitivePseudoRegisteredLevel
open GeneralMultibrot.ActualPrimitivePartTowerOldLabels GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (disk broad)
open GeneralMultibrot.ActualPrimitivePseudoPriorCrossingLevel GeneralMultibrot.ActualPrimitivePseudoRegisteredLevel
open GeneralMultibrot.ActualPrimitiveAllCrossingsFamily GeneralMultibrot.ActualPrimitiveOlderBlockIndices
open GeneralMultibrot.ActualPrimitiveCertifiedCoarseCrossing GeneralMultibrot.ActualPrimitiveRetainedPrefixRegular
open GeneralMultibrot.ActualPrimitiveMeasuredInclusion GeneralMultibrot.ActualPrimitiveNormalizedLeaf
open GeneralMultibrot.ActualPrimitiveWalkBaseData GeneralMultibrot.ActualPrimitivePseudoWalkBaseAssembly
open GeneralMultibrot.ActualPrimitivePseudoMeasuredSource GeneralMultibrot.ActualPrimitivePseudoCertifiedMeasuredSource
open GeneralMultibrot.PrimitiveWalkLossFull GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk
open GeneralMultibrot.ActualPrimitiveLiteralBaseOrientation GeneralMultibrot.ActualPrimitiveLiteralBaseAtlas
open GeneralMultibrot.ActualPrimitiveOrientedBaseGeometry GeneralMultibrot.ActualPrimitivePseudoPriorAllCrossings
open GeneralMultibrot.ActualPrimitiveFiniteGenerationFromContours GeneralMultibrot.ActualPrimitiveNewPositiveBoundaryTransfer
open GeneralMultibrot.ActualPrimitiveOldLevelRetention
open GeneralMultibrot.ActualPrimitivePseudoPriorFiniteTransfer
open GeneralMultibrot.ActualPrimitivePhysicalCoarseBlocks GeneralMultibrot.ActualPrimitiveNestedOldBlockIndices
open GeneralMultibrot.ActualPrimitiveNestedPhysicalConc GeneralMultibrot.ActualPrimitiveBridgeFixedEnds
open GeneralMultibrot.ActualPrimitiveCompletedBlockFill GeneralMultibrot.ActualPrimitivePhysicalConcDetour
open GeneralMultibrot.ActualPrimitiveFilledConcGeometry (newCore fineCore)
open GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitivePrimaryBandPreselection GeneralMultibrot.ActualPrimitiveRetainedBandBounds
open GeneralMultibrot.ActualPrimitiveCollarProduct GeneralMultibrot.ActualPrimitiveFullSemiClosedCollar
open GeneralMultibrot.ActualPrimitivePseudoThinSourceHoles
open GeneralMultibrot.ActualPrimitivePseudoPriorBaseMarks GeneralMultibrot.ActualPrimitivePseudoClosedComponents GeneralMultibrot.ActualPrimitivePseudoRegularCover
open GeneralMultibrot.ActualPrimitiveAllRawBlocks (older older_last older_zero vertex vertex_last)
namespace GeneralMultibrot.ActualPrimitivePseudoPriorBaseBands
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 6000000
variable {d p τ:ℕ}[NeZero p]{a c:ℂ}{φ:ℂ≃ₜℂ}
local notation "F" => criticalIter d a
local notation "G" => criticalIter d c∘φ
local notation "N" => τ*p
variable (hd:2≤d){U:Set ℂ}{K:Fin p→Set ℂ}(C:PhysicalHoles U K)
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}(H:Sys (physicalDomain U K) (physicalF U K) P h)
variable {ψ θ:Fin p→ℂ→ℂ}(hExt:∀i,ExteriorPair (K i) (ψ i) (θ i))
variable (hUE:∀i,UniversalEnd (physicalDomain U K) (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i)))
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable {m:ℕ}{arcs:Fin m→Arc P h}(D:MeasuredCanonicalFamily H arcs)
variable {κ Λ w Wout Cerr:ℝ}(B:Arcs p κ w Wout Cerr)(b:B.Arc→Arc P h)(hneq:∀α β,α≠β→¬(b α).Eqv (b β))
local notation "Kc"=>GeneralMultibrot.CenterPrimitiveConnector.phaseDisks d p a
local notation "Kt"=>⋃i,K i
variable (Pc:PartTower (criticalIter d a) (GeneralMultibrot.CenterPrimitiveConnector.phaseDisks d p a))(Qc:PartTower (criticalIter d c ∘ φ) (⋃ i:Fin p,K i))
variable (MH:MarkedParts (criticalIter d a) (criticalIter d c ∘ φ) (GeneralMultibrot.CenterPrimitiveConnector.phaseDisks d p a) (⋃ i:Fin p,K i) Pc Qc)
variable (Q:PreparedWithPrior (τ:=τ) (Λ:=Λ) (c:=c) (φ:=φ) hd C H hExt hUE Ex D B b hneq Pc Qc MH)
variable {hd C H hExt hUE Ex D B b hneq Pc Qc MH}
local notation "Prep"=>Q.prep
local notation "Prior"=>Q.prior
local notation "It"=>Fin (N+1)
local notation "Utop"=>G^[N]⁻¹'U
local notation "Leaf"=>Q.prep.W.data.Leaf
local notation "Wm"=>Q.prep.W
local notation "g"=>Q.prep.W.data.g
local notation "KT"=>fun i:Fin Q.prep.q₀=>closure (Q.prep.e i).val
local notation "Old"=>oldSet Q
variable (Ret:Set Q.prep.W.data.Leaf)(CL:Levels Q)
variable (v:∀l:Q.prep.W.data.Leaf,l∈Ret→Fin Q.prep.q₀)(hV:∀l hl,v l hl∈Q.prep.e ⁻¹' range ((Q.prep.M.actualTower hd).prim (τ*p)))
variable (hEnd:∀l hl,(Q.prep.W.cert l).W.tgt (lastIdx (Q.prep.W.cert l))=some (v l hl))
local notation "Eold"=>Q.oldToFine
local notation "Wold₀"=>Wold (τ:=τ) Q.eold
local notation "prim₀"=>Q.prior.prim
local notation "bands"=>Q.prior.bands
local notation "Wfine"=>fun i:Fin Q.qold=>(Q.prep.e (Eold i)).val
theorem actual_fine_in_original_bands(j:Fin Q.qold):
    closure (Q.prep.e (Eold j)).val⊆refineNeighborhood H D Wold₀ prim₀ bands j:=by
  obtain ⟨z,hz⟩:=((actual_pseudo_original_inverse_core (τ:=τ) Q.prep.refinement hd (Q.eold j)).2.2.2.1).nonempty
  have h:=(Q.prior.cutoff Q.prep.chosen Q.after j z hz).1
  rwa[Q.oldToFine_eq j z hz] at h
theorem actual_fine_in_old(j:Fin Q.qold):closure (Q.prep.e (Eold j)).val⊆Wold₀ j:=
  fun _ hz=>(actual_fine_in_original_bands Q j hz).1
theorem actual_old_sub(j:Fin Q.qold):closure (Wold₀ j)⊆Utop:=by
  obtain ⟨i,z,hz,hY⟩:=(Q.eold j).property
  have hM:MapsTo (G^[N]) (Q.eold j).val ((Q.prep.T 0).B i):=by
    rw[hY]
    exact connectedComponentIn_subset _ _
  exact fun z h=>Q.oldInside i (hM.closure (actual_pseudo_iterate_proper (by omega:0<d) c φ N).continuous h)
theorem actual_old_sep:Pairwise (Disjoint on fun j:Fin Q.qold=>closure (Wold₀ j)):=by
  intro i j hne
  exact actual_pseudo_level_closed_disjoint (n:=N) hd Q.oldJordan Q.oldDisj (Q.eold.injective.ne hne)
theorem actual_fine_primary_core(i:Fin p):oldCore Q (Eold (prim₀ i))=K i:=by
  unfold oldCore
  rw[Equiv.symm_apply_apply]
  exact Q.prior.prim_eq i
theorem actual_fine_primary_index(i:Fin p):
    Q.prep.e (Eold (prim₀ i))=(Q.prep.M.actualTower hd).prim N (ZMod.finEquiv p i):=by
  let j:=ZMod.finEquiv p i
  let k:=Eold (prim₀ i)
  let k':=Q.prep.e.symm ((Q.prep.M.actualTower hd).prim N j)
  obtain ⟨z,hz⟩:=(Q.prep.M.Kconn j).nonempty
  have hzK:z∈K i:=by rw[Q.prep.fineCore j] at hz;simpa[phase,j] using hz
  have hzCore:z∈pseudoOriginalCore (τ:=τ) (Q.eold (prim₀ i)):=(Q.prior.prim_eq i).symm.subset hzK
  have hzFine:z∈closure (Q.prep.e k).val:=by
    rw[←Q.oldToFine_eq (prim₀ i) z hzCore]
    exact subset_closure (mem_connectedComponentIn (core_mem Q.prep.refinement Q.prep.chosen _ hzCore.2))
  have hzFine':z∈closure (Q.prep.e k').val:=by
    change z∈closure (Q.prep.e (Q.prep.e.symm ((Q.prep.M.actualTower hd).prim N j))).val
    rw[Q.prep.e.apply_symm_apply];exact subset_closure (Q.prep.M.core_primary N j hz)
  have he:k=k':=by by_contra hne;exact disjoint_left.1 (Q.prep.Cs.disj _ _ hne) hzFine hzFine'
  exact congrArg Q.prep.e he |>.trans (Q.prep.e.apply_symm_apply _)
theorem actual_primary_old_label(j:Fin Q.prep.q₀)(hj:j∈Q.prep.e ⁻¹' range ((Q.prep.M.actualTower hd).prim N)):
    ∃i:Fin p,j=Eold (prim₀ i):=by
  obtain ⟨k,hk⟩:=hj
  refine ⟨phase k,Q.prep.e.injective ?_⟩
  rw[actual_fine_primary_index Q,phase,(ZMod.finEquiv p).apply_symm_apply]
  exact hk.symm
theorem actual_old_collar_domain(j:Fin Q.qold):
    closure (Wold₀ j)\KT (Eold j)⊆physicalDomain Utop KT:=by
  intro z hz
  refine ⟨actual_old_sub Q j hz.1,?_⟩
  intro h
  obtain ⟨k,hk⟩:=mem_iUnion.1 h
  let i:=Q.oldToFine.symm k
  have he:Eold i=k:=Q.oldToFine.apply_symm_apply _
  by_cases hi:i=j
  · apply hz.2;rw[←he,hi] at hk;exact hk
  · have hOld:z∈Wold₀ i:=actual_fine_in_old Q i (he.symm ▸ hk)
    exact disjoint_left.1 (actual_old_sep Q hi) (subset_closure hOld) hz.1
theorem actual_old_fine_collar(j:Fin Q.qold):
    Nonempty (↥(Ioc (0:ℝ) 1)×↥(frontier (Wold₀ j))≃ₜ↥(closure (Wold₀ j)\KT (Eold j))):=by
  have hJ:=actual_pseudo_marked_fine_inverse_jordan (by omega:0<d) (Q.prep.T 0) Q.oldJordan Q.oldDisj (Q.eold j)
  have hP:=actual_pseudo_source_closed_hole_full Q.prep.O.outer hd Q.prep.fineJordan Q.prep.fineDisj (Q.prep.e (Eold j))
  have hSub:=actual_fine_in_old Q j
  obtain ⟨U⟩:=actual_semiclosed_collar hJ hP.1 hP.2.1 hP.2.2.1 hP.2.2.2 hSub
  exact ⟨actual_collar_product U hJ.isOpen hJ.isBounded hP.1 hSub⟩
variable (ℓ:Q.prep.W.data.Leaf)(hl:ℓ∈Ret)
local notation "Wc"=>Q.prep.W.cert ℓ
local notation "Vert"=>fun t=>older Wc (v ℓ hl) (Old t)
def horiz:Horiz H D:=by
  let u:=Q.prep.W.coord ℓ
  have h:=actual_leaf_row Q ℓ
  exact ⟨u.val.1,h.2.2,h.1,h.2.1⟩
local notation "u"=>horiz Q ℓ
local notation "x"=>(Q.prep.W.coord ℓ).val.2
local notation "leftPhase"=>src H D u
local notation "rightPhase"=>dst H D u
theorem actual_horiz_width:x∈Ioo 0 (D.X (u).val):=by
  let j:=Q.prep.W.coord ℓ
  obtain ⟨k,hk⟩:=mem_iUnion.1 j.property
  obtain ⟨hkJ,hx⟩:=mem_iUnion.1 hk
  have he:j.val.1=k:=by simpa using hx.1
  change j.val.2∈Ioo 0 (D.X j.val.1)
  rw[he];exact hx.2.1
theorem actual_horiz_leaf(y:ℝ):g ℓ y=D.q (u).val ((x:ℂ)+y*I):=by rw[Q.prep.W.leaf_eq];rfl
theorem actual_horiz_source:leftPhase=phase (Q.prep.W.data.start ℓ):=by
  have he:=src_eq H D u
  change (arcs (Q.prep.W.coord ℓ).val.1).e=some leftPhase at he
  rw[Q.prep.W.source_mark ℓ] at he
  exact Option.some.inj he.symm
theorem actual_horiz_left_label:
    Eold (prim₀ leftPhase)=primaryIndex (τ:=τ) hd Q.prep.e Q.prep.W.data.start ℓ:=by
  apply Q.prep.e.injective
  rw[actual_fine_primary_index Q,actual_horiz_source Q ℓ,phase,(ZMod.finEquiv p).apply_symm_apply]
  exact (Q.prep.e.apply_symm_apply _).symm
local notation "δ"=> (bands u).δ
local notation "e"=>Eold (prim₀ leftPhase)
local notation "fEnd"=>Eold (prim₀ rightPhase)
include hV hEnd in
theorem actual_prepared_retained_band_bounds:
    (Q.prep.W.cert ℓ).W.left ⟨0,(Q.prep.W.cert ℓ).W.pos⟩≤δ∧1-δ≤(Q.prep.W.cert ℓ).W.right (lastIdx Wc)∧v ℓ hl=fEnd:=by
  have hx:=actual_horiz_width Q ℓ
  have hL:∀y∈Ioc (0:ℝ) δ,g ℓ y∈closure (Wold₀ (prim₀ leftPhase)):=by
    intro y hy
    rw[actual_horiz_leaf Q ℓ]
    exact subset_closure ((bands u).low x ⟨hx.1.le,hx.2.le⟩ y hy)
  have hR:∀y∈Ico (1-δ) (1:ℝ),g ℓ y∈closure (Wold₀ (prim₀ rightPhase)):=by
    intro y hy
    rw[actual_horiz_leaf Q ℓ]
    exact subset_closure ((bands u).high x ⟨hx.1.le,hx.2.le⟩ y hy)
  have hHit:∀y∈Ioo (0:ℝ) 1,∀i∈Q.prep.e ⁻¹' range ((Q.prep.M.actualTower hd).prim N),g ℓ y∈KT i→
      (y≤δ∧i=e)∨(1-δ≤y∧i=fEnd):=by
    intro y hy j hj hz
    obtain ⟨k,rfl⟩:=actual_primary_old_label Q j hj
    rw[actual_horiz_leaf Q ℓ] at hz
    have h:=actual_primary_hit_bands H D Wold₀ prim₀ (actual_old_sep Q) bands Wfine
      (actual_fine_in_original_bands Q) u x hx y hy k hz
    exact h.elim (fun h=>Or.inl ⟨h.1,congrArg (Eold ∘ prim₀) h.2⟩)
      (fun h=>Or.inr ⟨h.1,congrArg (Eold ∘ prim₀) h.2⟩)
  have he:e=pseudoPrimaryIndex (τ:=τ) hd Q.prep.e Q.prep.W.data.start ℓ:=actual_horiz_left_label Q ℓ
  have hePrim:e∈Q.prep.e ⁻¹' range ((Q.prep.M.actualTower hd).prim N):=by
    rw[he];exact ⟨Q.prep.W.data.start ℓ,Q.prep.e.apply_symm_apply _ |>.symm⟩
  let EL:=(actual_old_fine_collar Q (prim₀ leftPhase)).some
  let ER:=(actual_old_fine_collar Q (prim₀ rightPhase)).some
  exact GeneralMultibrot.ActualPrimitiveRetainedBandBounds.actual_retained_bounds (f:=fEnd) (Q.prep.W.cert ℓ).W δ (1-δ) _ _
    (((Q.prep.T 0).level_geometry hd N (Q.eold (prim₀ leftPhase))).2.1.isCompact_closure)
    (((Q.prep.T 0).level_geometry hd N (Q.eold (prim₀ rightPhase))).2.1.isCompact_closure)
    hL hR
    (by rw[←he];exact actual_old_collar_domain Q (prim₀ leftPhase))
    (actual_old_collar_domain Q (prim₀ rightPhase))
    (by rw[←he];exact EL) ER
    (he ▸ hePrim) (by simpa only[he] using hHit)
    (v ℓ hl) (hV ℓ hl) (hEnd ℓ hl)
theorem actual_old_zero_eq_primary:Old 0=Q.prep.e ⁻¹' range ((Q.prep.M.actualTower hd).prim N):=by
  ext j;constructor
  · intro hj
    have hz:=actual_top_core_nonempty Q j
    obtain ⟨z,hz⟩:=hz
    have hz0:z∈core G Kt 0:=hj hz
    have hzU:z∈⋃i:Fin p,K i:=by
      simpa only[ActualPrimitiveFiniteMarkedPartMap.core,Function.iterate_zero,preimage_id] using hz0
    obtain ⟨i,hi⟩:=mem_iUnion.1 hzU
    let k:=Eold (prim₀ i)
    have he:oldCore Q k=K i:=
      actual_fine_primary_core Q i
    have hjk:j=k:=by
      by_contra hne
      exact disjoint_left.1 (actual_top_core_disjoint Q hne) hz (he.symm ▸ hi)
    subst j
    exact ⟨ZMod.finEquiv p i,(actual_fine_primary_index Q i).symm⟩
  · exact actual_primary_in_all_old Q ⟨0,by omega⟩

include hV in
/-- The first-return certified walk contains exactly two old-level-0
vertices (first and last); no interior source is primary. Hence
there is precisely one coarse root block, with true initial and
terminal retained times. -/
theorem actual_base_vertices:Vert 0=({0,Fin.last (Q.prep.W.cert ℓ).W.n}:Set (Fin ((Q.prep.W.cert ℓ).W.n+1))):=by
  ext j
  have hOld:=actual_old_zero_eq_primary Q
  change vertex Wc (v ℓ hl) j∈Old 0↔_
  rw[hOld]
  constructor
  · intro hj
    by_cases h:j.val<(Q.prep.W.cert ℓ).W.n
    · rw[vertex,dif_pos h] at hj
      by_cases h0:j.val=0
      · exact Or.inl (Fin.ext h0)
      · exact False.elim ((Q.prep.W.cert ℓ).W.trim ⟨j.val,h⟩ (Nat.pos_of_ne_zero h0) hj)
    · right;apply Fin.ext;rw[Fin.val_last];have:=j.isLt;omega
  · intro hj
    rcases hj with rfl|h
    · rw[vertex,Fin.val_zero,dif_pos (Q.prep.W.cert ℓ).W.pos,(Q.prep.W.cert ℓ).W.first]
      exact ⟨Q.prep.W.data.start ℓ,(Q.prep.e.apply_symm_apply _).symm⟩
    · rw[mem_singleton_iff] at h
      subst j;rw[vertex_last];exact hV ℓ hl
include hV in
theorem actual_base_block_count:count (Vert 0)=1:=by
  have he:=actual_base_vertices Q Ret v hV ℓ hl
  have hp:positions (Vert 0)=({0,Fin.last (Q.prep.W.cert ℓ).W.n}:Finset (Fin ((Q.prep.W.cert ℓ).W.n+1))):=by
    ext j;rw[positions_mem,he];simp
  have hne:(0:Fin ((Q.prep.W.cert ℓ).W.n+1))≠Fin.last (Q.prep.W.cert ℓ).W.n:=by
    intro h;have he:=congrArg Fin.val h;rw[Fin.val_last,Fin.val_zero] at he;exact ((Q.prep.W.cert ℓ).W.pos.ne he)
  rw[count,hp,Finset.card_pair hne]
local notation "zeroBlock"=> (⟨0,by
    rw[actual_base_block_count Q Ret v hV ℓ hl];decide⟩:Fin (count (Vert 0)))
local notation "h0"=>older_zero Wc (v ℓ hl) (Old 0)
    (actual_start_old Q ℓ 0 (Nat.zero_le _))
local notation "h1"=>older_last Wc (v ℓ hl) (Old 0)
    (actual_finish_old Q Ret v hV ℓ hl 0 (Nat.zero_le _))
theorem actual_base_first_fine:
    first (Vert 0) (Q.prep.W.cert ℓ).W.pos h0 h1 zeroBlock=⟨0,(Q.prep.W.cert ℓ).W.pos⟩:=by
  apply Fin.ext
  change (pos (Vert 0) (Q.prep.W.cert ℓ).W.pos h0 h1 (zeroBlock).castSucc).val=0
  have he:(zeroBlock).castSucc=0:=rfl
  rw[he,pos_zero];rfl
theorem actual_base_last_fine:
    ActualPrimitiveOlderBlockIndices.last (Vert 0) (Q.prep.W.cert ℓ).W.pos h0 h1 zeroBlock=lastIdx Wc:=by
  apply Fin.ext
  change (pos (Vert 0) (Q.prep.W.cert ℓ).W.pos h0 h1 (zeroBlock).succ).val-1=(Q.prep.W.cert ℓ).W.n-1
  have he:(zeroBlock).succ=Fin.last (count (Vert 0)):=Fin.ext (actual_base_block_count Q Ret v hV ℓ hl).symm
  rw[he,pos_last];rfl
end GeneralMultibrot.ActualPrimitivePseudoPriorBaseBands

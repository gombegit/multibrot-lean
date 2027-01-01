/- Corrected actual same prior/fine data support finite retained
generation and new positive-boundary transfer. No global conjugacy. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoPriorBaseBands
public import GeneralMultibrot.ActualPrimitivePseudoPriorCompletedFill
public import GeneralMultibrot.ActualPrimitiveMeasuredBaseCompression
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
open GeneralMultibrot.ActualPrimitivePseudoPriorBaseBands GeneralMultibrot.ActualPrimitivePseudoPriorCompletedFill
open GeneralMultibrot.ActualPrimitivePseudoPriorNestedConc GeneralMultibrot.ActualPrimitiveMeasuredBaseCompression
open GeneralMultibrot.ActualPrimitivePrimaryBandPreselection
open GeneralMultibrot.ActualPrimitiveAllRawBlocks (older older_last older_zero vertex_last)
namespace GeneralMultibrot.ActualPrimitivePseudoPriorWholeClass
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
variable (hPre:(criticalIter d c ∘ φ)⁻¹'U⊆U)
local notation "BL"=>blockLen Q Ret v
local notation "AC"=>allActualCrossings Q Ret CL v hV hEnd hPre
variable (ℓ:Q.prep.W.data.Leaf)(hl:ℓ∈Ret)
local notation "Wc"=>Q.prep.W.cert ℓ
local notation "Vert"=>fun t=>older Wc (v ℓ hl) (Old t)
local notation "u"=>horiz Q ℓ
local notation "x"=>(Q.prep.W.coord ℓ).val.2
local notation "iL"=>src H D u
local notation "iR"=>dst H D u
local notation "eOld"=>Q.oldToFine
local notation "pOld"=>Q.prior.prim
local notation "δ"=>(Q.prior.bands u).δ
local notation "l"=>(Q.prep.W.cert ℓ).W.left ⟨0,(Q.prep.W.cert ℓ).W.pos⟩
local notation "r"=>(Q.prep.W.cert ℓ).W.right (lastIdx Wc)
local notation "Bound"=>actual_prepared_retained_band_bounds Q Ret v hV hEnd ℓ hl
local notation "zeroBlock"=> (⟨0,by
    rw[actual_base_block_count Q Ret v hV ℓ hl];decide⟩:Fin (count (Vert 0)))
local notation "hZero"=>show (0:ℕ)≤N from Nat.zero_le _
local notation "X"=>rawAt Q Ret CL v hV hEnd hPre ℓ hl 0 hZero zeroBlock
local notation "Y"=>compactAt Q Ret CL v hV hEnd hPre ℓ hl 0 hZero zeroBlock
local notation "E0"=>(CL.level 0 hZero).E
local notation "B0"=>(CL.crossing 0 hZero).B
local notation "label"=>selectedLabel Q
local notation "i0"=>Q.prior.base.symm iL
local notation "i1"=>Q.prior.base.symm iR
local notation "At"=>baseAtlas Qc Q.prior.base Q.prior.base_eq C H Ex hExt hUE
local notation "D0"=>relabelMeasured Qc Q.prior.base Q.prior.base_eq H D

theorem actual_base_start_index:(X).i=i0:=by
  have hLabel:=actual_cross_start_label Q Ret CL v hV hEnd hPre ℓ hl 0 hZero zeroBlock
  rw[actual_base_first_fine Q Ret v hV ℓ hl,(Q.prep.W.cert ℓ).W.first] at hLabel
  have hLabel' := hLabel.trans (actual_horiz_left_label Q ℓ).symm
  have he:(Qc.P 0).E (X).i=K iL:=by
    rw[←selectedLabel_core Q 0 hZero (X).i,hLabel']
    exact actual_fine_primary_core Q iL
  by_contra hne
  obtain ⟨z,hz⟩:=(Qc.P 0).nonempty (X).i
  have hEq:(Qc.P 0).E (X).i=(Qc.P 0).E i0:=by rw[he,Q.prior.base_eq,Q.prior.base.apply_symm_apply]
  exact disjoint_left.1 ((Qc.P 0).disj hne) hz (hEq ▸ hz)
theorem actual_base_finish_index:(X).j=i1:=by
  have hLabel:=actual_cross_finish_label Q Ret CL v hV hEnd hPre ℓ hl 0 hZero zeroBlock
  rw[actual_base_last_fine Q Ret v hV ℓ hl] at hLabel
  have hLast:(lastIdx Wc).succ=Fin.last (Q.prep.W.cert ℓ).W.n:=Fin.ext (by change (Q.prep.W.cert ℓ).W.n-1+1=(Q.prep.W.cert ℓ).W.n;have:=(Q.prep.W.cert ℓ).W.pos;omega)
  rw[hLast,vertex_last] at hLabel
  have hLabel' := hLabel.trans (Bound).2.2
  have he:(Qc.P 0).E (X).j=K iR:=by
    rw[←selectedLabel_core Q 0 hZero (X).j,hLabel']
    exact actual_fine_primary_core Q iR
  by_contra hne
  obtain ⟨z,hz⟩:=(Qc.P 0).nonempty (X).j
  have hEq:(Qc.P 0).E (X).j=(Qc.P 0).E i1:=by rw[he,Q.prior.base_eq,Q.prior.base.apply_symm_apply]
  exact disjoint_left.1 ((Qc.P 0).disj hne) hz (hEq ▸ hz)
theorem actual_base_middle_time(z:unitInterval):(X).γ z=g ℓ (l+(z:ℝ)*(r-l)):=by
  have he:=chosenCrossing_spec Q Ret CL v hV hEnd hPre
    0 hZero ℓ hl (zeroBlock).val (blockIndex Q Ret v ℓ hl 0 zeroBlock).isLt
  rw[(X).time.raw_eq]
  unfold rawAt
  rw[he.1,he.2.1,
    actual_base_first_fine Q Ret v hV ℓ hl,
    actual_base_last_fine Q Ret v hV ℓ hl]
include hV hEnd hl in
theorem actual_base_left_buffer(y:ℝ)(hy:0<y)(hy1:y≤l):
    MH.k 0 (g ℓ y)∈broad E0 B0 ((MH.e 0).symm i0):=by
  have hx:=actual_horiz_width Q ℓ
  have hV:g ℓ y∈(Q.prior.buffer 0).V i0:=by
    rw[actual_horiz_leaf Q ℓ]
    exact Q.prior.band_low u x ⟨hx.1.le,hx.2.le⟩ y ⟨hy,hy1.trans (Bound).1⟩
  have hy1':y<1:=hy1.trans_lt (((Q.prep.W.cert ℓ).W.bounds ⟨0,(Q.prep.W.cert ℓ).W.pos⟩).2.1.trans ((Q.prep.W.cert ℓ).W.bounds ⟨0,(Q.prep.W.cert ℓ).W.pos⟩).2.2)
  have hDom:g ℓ y∈physicalDomain U K:=by
    rw[actual_horiz_leaf Q ℓ]
    exact D.rect.maps _ (GeneralMultibrot.CanonicalQuadCore.bx_pt hx ⟨hy,hy1'⟩)
  have hNC:g ℓ y∉(Qc.P 0).E i0:=by rw[Q.prior.base_eq,Q.prior.base.apply_symm_apply];exact fun h=>hDom.2 (mem_iUnion.2 ⟨iL,h⟩)
  rw[CL.literalE,CL.literalB]
  have hh:=(Q.prior.buffer 0).inverseV i0 _ ⟨hV,hNC⟩
  simp only[broad,centerDisk,centerRadius,(MH.e 0).apply_symm_apply]
  exact image_mono ball_subset_closedBall hh
include hV hEnd hl in
theorem actual_base_right_buffer(y:ℝ)(hy:y<1)(hyr:r≤y):
    MH.k 0 (g ℓ y)∈broad E0 B0 ((MH.e 0).symm i1):=by
  have hx:=actual_horiz_width Q ℓ
  have hV:g ℓ y∈(Q.prior.buffer 0).V i1:=by
    rw[actual_horiz_leaf Q ℓ]
    exact Q.prior.band_high u x ⟨hx.1.le,hx.2.le⟩ y ⟨(Bound).2.1.trans hyr,hy⟩
  have hy0:0<y:=(((Q.prep.W.cert ℓ).W.bounds (lastIdx Wc)).1.trans ((Q.prep.W.cert ℓ).W.bounds (lastIdx Wc)).2.1).trans_le hyr
  have hDom:g ℓ y∈physicalDomain U K:=by
    rw[actual_horiz_leaf Q ℓ]
    exact D.rect.maps _ (GeneralMultibrot.CanonicalQuadCore.bx_pt hx ⟨hy0,hy⟩)
  have hNC:g ℓ y∉(Qc.P 0).E i1:=by rw[Q.prior.base_eq,Q.prior.base.apply_symm_apply];exact fun h=>hDom.2 (mem_iUnion.2 ⟨iR,h⟩)
  rw[CL.literalE,CL.literalB]
  have hh:=(Q.prior.buffer 0).inverseV i1 _ ⟨hV,hNC⟩
  simp only[broad,centerDisk,centerRadius,(MH.e 0).apply_symm_apply]
  exact image_mono ball_subset_closedBall hh

variable (mark:B.Arc→C(unitInterval,ℂ))(BG:BaseGeometry MH U B.X mark)
variable (hAt:BG.atlas=baseAtlas Qc Q.prior.base Q.prior.base_eq C H Ex hExt hUE)(au:B.Arc)
variable (hRef:relabelArc (Equiv.optionCongr Q.prior.base) (arcs (horiz Q ℓ).val)=(show Arc (baseAtlas Qc Q.prior.base Q.prior.base_eq C H Ex hExt hUE).P (baseAtlas Qc Q.prior.base Q.prior.base_eq C H Ex hExt hUE).h from by rw[←hAt];exact BG.ref au))
include hAt hRef in
theorem actual_prepared_whole_base_class:Hom (fineCore E0) (Y).a (mark au):=by
  have hx:=actual_horiz_width Q ℓ
  have hLeftPos:0<l:=((Q.prep.W.cert ℓ).W.bounds ⟨0,(Q.prep.W.cert ℓ).W.pos⟩).1
  have hr:r<1:=((Q.prep.W.cert ℓ).W.bounds (lastIdx Wc)).2.2
  have hlr:l<r:=by
    by_cases he:(⟨0,(Q.prep.W.cert ℓ).W.pos⟩:Fin (Q.prep.W.cert ℓ).W.n)=lastIdx Wc
    · rw[he];exact ((Q.prep.W.cert ℓ).W.bounds (lastIdx Wc)).2.1
    · exact ((Q.prep.W.cert ℓ).W.bounds ⟨0,(Q.prep.W.cert ℓ).W.pos⟩).2.1.trans_le
        (((Q.prep.W.cert ℓ).W.order _ _ (lt_of_le_of_ne (by exact Nat.zero_le _) he)).trans ((Q.prep.W.cert ℓ).W.bounds (lastIdx Wc)).2.1.le)
  have hL:(relabelArc (Equiv.optionCongr Q.prior.base) (arcs (u).val)).e=some i0:=by
    change (Equiv.optionCongr Q.prior.base).symm (arcs (u).val).e=some i0
    rw[src_eq H D u];rfl
  have hR:(relabelArc (Equiv.optionCongr Q.prior.base) (arcs (u).val)).f=some i1:=by
    change (Equiv.optionCongr Q.prior.base).symm (arcs (u).val).f=some i1
    rw[dst_eq H D u];rfl
  have hs:=actual_base_start_index Q Ret CL v hV hEnd hPre ℓ hl
  have ht:=actual_base_finish_index Q Ret CL v hV hEnd hPre ℓ hl
  exact actual_measured_retained_base_class MH U At B.X mark BG hAt E0
    (actual_center_chart Q CL 0 hZero)
    B0 (CL.crossing 0 hZero).B_pos (CL.crossing 0 hZero).B_sep D0 (u).val hx au hRef i0 i1 hL hR
    l r hLeftPos hlr hr (Y).a (Y).raw.proper
    (by rw[←hs];have hh:=(Y).raw.start;rw[(Y).left] at hh;exact hh)
    (by rw[←ht];have hh:=(Y).raw.finish;rw[(Y).right] at hh;exact hh)
    (by rw[←hs];exact (Y).stubL)
    (by rw[←ht];exact (Y).stubR)
    (fun z hz=>by
      have hB:=actual_base_left_buffer Q Ret CL v hV hEnd ℓ hl z z.property.1 hz
      rw[actual_horiz_leaf Q ℓ] at hB
      exact hB)
    (fun z hz=>by
      have hB:=actual_base_right_buffer Q Ret CL v hV hEnd ℓ hl z z.property.2 hz
      rw[actual_horiz_leaf Q ℓ] at hB
      exact hB)
    (fun z=>by
      rw[(Y).middle,Nat.zero_add]
      have he:=actual_base_middle_time Q Ret CL v hV hEnd hPre ℓ hl z
      unfold rawAt at he
      rw[he,actual_horiz_leaf Q ℓ,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub]
      rfl)

local notation "sub"=>oldSet_mono Q
local notation "h0"=>actual_start_old Q ℓ
local notation "h1"=>actual_finish_old Q Ret v hV ℓ hl
variable (rGen:ℕ)(ht:0+rGen≤τ*p)
local notation "t"=>0+rGen
local notation "SVTy"=>Subdivision (Q.prep.W.cert ℓ).W.pos (Vert 0) (Vert t)
    (vertexSubset Wc (v ℓ hl) (Old 0) (Old t) (sub (Nat.zero_le t)))
    (older_zero Wc (v ℓ hl) (Old 0) (h0 0 (by omega))) (older_last Wc (v ℓ hl) (Old 0) (h1 0 (by omega))) zeroBlock
variable (Z:preparedSubdivision Q Ret v hV ℓ hl 0 rGen ht
    (⟨0,by rw[actual_base_block_count Q Ret v hV ℓ hl];decide⟩))
local notation "SI"=>sliceIndex Q Ret v hV ℓ hl 0 rGen ht zeroBlock Z
local notation "RL"=>retainedLen MH U κ Utop N Ret BL g AC t ℓ
local notation "RS"=>retainedSeg MH U κ Utop N Ret BL g AC t ℓ

include ht in
/-- The singleton coarse root block subdivides into ALL finer blocks.
No path-class argument enters this count; the actual fine vertex
enumeration has exactly its own first and last vertices. -/
theorem actual_base_slice_all:range SI=univ:=by
  have hc:=actual_base_block_count Q Ret v hV ℓ hl
  let p₀:=pos (Vert 0) (Q.prep.W.cert ℓ).W.pos (older_zero Wc (v ℓ hl) (Old 0) (h0 0 (by omega))) (older_last Wc (v ℓ hl) (Old 0) (h1 0 (by omega)))
  let p₁:=pos (Vert t) (Q.prep.W.cert ℓ).W.pos (older_zero Wc (v ℓ hl) (Old t) (h0 t (by omega))) (older_last Wc (v ℓ hl) (Old t) (h1 t (by omega)))
  have hL:p₁ Z.l=0:=by
    have hh:(zeroBlock).castSucc=0:=Fin.ext (by simp)
    rw[Z.left,hh,pos_zero]
  have hR:p₁ Z.r=Fin.last (Q.prep.W.cert ℓ).W.n:=by
    have hh:(zeroBlock).succ=Fin.last (count (Vert 0)):=Fin.ext hc.symm
    rw[Z.right,hh,pos_last]
  have hL0:Z.l=0:=p₁.injective (hL.trans (pos_zero _ _ _ _).symm)
  have hr:Z.r=Fin.last (count (Vert t)):=p₁.injective (hR.trans (pos_last _ _ _ _).symm)
  have hSize:Z.size=count (Vert t):=by rw[Subdivision.size,hL0,hr];simp
  ext j;constructor
  · intro _;exact mem_univ _
  · intro _
    have hj:j.val<count (Vert t):=by simpa[blockLen,hl] using j.isLt
    refine ⟨⟨j.val,by rw[hSize];exact hj⟩,?_⟩
    apply Fin.ext
    change Z.l.val+j.val=j.val
    rw[hL0];simp

include hAt hRef hl in
/-- The actual whole Kahn field on every finer level: use the one
actual nontrivial coarse base class, and the same globally retained
fine list in its entire original order. -/
theorem actual_prepared_whole_all_levels
    (hMark:¬Trivial (fineCore E0) (mark au)):
    ∃w:C(unitInterval,ℂ),Conc (newCore (CL.level t ht).E (range (olderAt Pc 0 rGen)))
      (List.range RL |>.map RS) w∧Hom (fineCore E0) w (mark au):=by
  have hBase:=actual_prepared_whole_base_class Q Ret CL v hV hEnd hPre ℓ hl mark BG hAt au hRef
  have hNon:¬Trivial (fineCore E0) (Y).a:=fun h=>hMark (triv_congr hBase.symm h)
  obtain ⟨Z,w,hC,hH⟩:=actual_prepared_pruned_fill Q Ret CL v hV hEnd hPre ℓ hl 0 rGen ht zeroBlock hNon
  rw[actual_prepared_slice_prune_eq Q Ret CL v hV hEnd hPre ℓ hl 0 rGen ht zeroBlock Z] at hC
  have hAll:=actual_base_slice_all Q Ret v hV ℓ hl rGen ht Z
  have hKeep:((List.finRange RL).filter (fun j=>decide (retainedIdx MH U κ Utop N Ret BL g AC t ht ℓ hl j∈range (sliceIndex Q Ret v hV ℓ hl 0 rGen ht zeroBlock Z))))=List.finRange RL:=by
    apply List.filter_eq_self.2
    intro j _
    exact decide_eq_true (hAll.symm.subset (mem_univ _))
  rw[hKeep] at hC
  have he:((List.finRange RL).map (fun j=>RS j.val))=(List.range RL).map RS:=by
    apply List.ext_getElem
    · simp
    · intro j hj h'j;simp
  rw[he] at hC
  exact ⟨w,hC,hH.trans hBase⟩
end GeneralMultibrot.ActualPrimitivePseudoPriorWholeClass

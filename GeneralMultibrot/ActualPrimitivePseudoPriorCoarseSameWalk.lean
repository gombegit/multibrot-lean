/- Corrected actual same prior/fine data support finite retained
generation and new positive-boundary transfer. No global conjugacy. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoPriorTopSameWalk
public import GeneralMultibrot.ActualPrimitivePseudoSameTopWalk
public import GeneralMultibrot.ActualPrimitiveTopBlockIdentity
public import GeneralMultibrot.ActualPrimitiveEqualOldPositions
public import GeneralMultibrot.ActualPrimitiveSameTopRawClass
public import GeneralMultibrot.ActualPrimitiveSameWalkFilter
public import GeneralMultibrot.ActualPrimitiveCoarseSameClass
public import GeneralMultibrot.ActualPrimitiveNewCoreDifference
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
open GeneralMultibrot.ActualPrimitiveTopBlockIdentity GeneralMultibrot.ActualPrimitiveEqualOldPositions
open GeneralMultibrot.ActualPrimitiveSameTopRawClass GeneralMultibrot.ActualPrimitiveSameWalkFilter
open GeneralMultibrot.ActualPrimitiveCoarseSameClass GeneralMultibrot.ActualPrimitiveNewCoreDifference
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.ActualPrimitiveSourceSegmentClasses
open GeneralMultibrot.ActualPrimitiveLiteralTrimMetric GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery (J)
open GeneralMultibrot.ActualPrimitivePseudoPriorTopSameWalk
open GeneralMultibrot.ActualPrimitiveAllRawBlocks (older older_last older_zero)
namespace GeneralMultibrot.ActualPrimitivePseudoPriorCoarseSameWalk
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
variable {D₀:ℕ}(hDeg:d^τ≤D₀)
local notation "Bbase"=>Q.prep.base hDeg
variable (Ret:Set Q.prep.W.data.Leaf)(CL:Levels Q)
variable (v:∀l:Q.prep.W.data.Leaf,l∈Ret→Fin Q.prep.q₀)(hV:∀l hl,v l hl∈Q.prep.e ⁻¹' range ((Q.prep.M.actualTower hd).prim (τ*p)))
variable (hEnd:∀l hl,(Q.prep.W.cert l).W.tgt (lastIdx (Q.prep.W.cert l))=some (v l hl))
variable (hPre:(criticalIter d c ∘ φ)⁻¹'U⊆U)
local notation "BL"=>blockLen Q Ret v
local notation "AC"=>allActualCrossings Q Ret CL v hV hEnd hPre
variable (ℓ:Q.prep.W.data.Leaf)(hl:ℓ∈Ret)
local notation "Wc"=>Q.prep.W.cert ℓ
local notation "Vert"=>fun t=>older Wc (v ℓ hl) (Old t)
local notation "h0"=>actual_start_old Q ℓ
local notation "h1"=>actual_finish_old Q Ret v hV ℓ hl
local notation "sub"=>oldSet_mono Q
local notation "CAt"=>compactAt Q Ret CL v hV hEnd hPre ℓ hl
local notation "hnN"=>show N≤N from le_rfl
variable (n:ℕ)(hn:n≤τ*p)(j:Fin (count (older (Q.prep.W.cert ℓ) (v ℓ hl) (oldSet Q n))))
local notation "SVTy"=>Subdivision (Q.prep.W.cert ℓ).W.pos (Vert n) (Vert N)
  (vertexSubset Wc (v ℓ hl) (Old n) (Old N) (sub hn))
  (older_zero Wc (v ℓ hl) (Old n) (h0 n hn)) (older_last Wc (v ℓ hl) (Old n) (h1 n hn)) j

local notation "oldTop" => range (fun i => Fin.cast
  (congrArg (fun t => (Pc.P t).n) (Nat.add_sub_of_le hn)) (olderAt Pc n (N-n) i))

/-- Actual unpruned direct fill into the top segment list. -/
theorem actual_unpruned_top_fill:
    ∃Z:SVTy,∃c:C(unitInterval,ℂ),Conc
      (newCore (CL.level N hnN).E (oldTop))
      (List.ofFn fun k:Fin Z.size=>(CAt N hnN (Z.ix k)).a) c∧
      Hom (fineCore (CL.level n hn).E) c (CAt n hn j).a:=by
  have H : ∀ t (he : n+(N-n)=t) (ht : t≤N) (hnt : n≤t),
      ∃Z:Subdivision (Q.prep.W.cert ℓ).W.pos (Vert n) (Vert t)
        (vertexSubset Wc (v ℓ hl) (Old n) (Old t) (sub hnt))
        (older_zero Wc (v ℓ hl) (Old n) (h0 n hn)) (older_last Wc (v ℓ hl) (Old n) (h1 n hn)) j,
      ∃c:C(unitInterval,ℂ),Conc
        (newCore (CL.level t ht).E (range (fun i => Fin.cast
          (congrArg (fun u => (Pc.P u).n) he) (olderAt Pc n (N-n) i))))
        (List.ofFn fun k:Fin Z.size=>(CAt t ht (Z.ix k)).a) c∧
        Hom (fineCore (CL.level n hn).E) c (CAt n hn j).a:=by
    intro t he ht hnt
    subst t
    obtain ⟨Z,raw,hRaw,hFixed⟩:=actual_prepared_nested_fixed_conc Q Ret CL v hV hEnd hPre ℓ hl n (n+(N-n)) hn ht hnt j
    obtain ⟨c,hC,hH⟩:=actual_prepared_completed_fill Q Ret CL v hV hEnd hPre ℓ hl n (N-n) ht j Z raw hRaw hFixed
    exact ⟨Z,c,hC,hH⟩
  exact H N (Nat.add_sub_of_le hn) hnN hn

variable (ℓ':Q.prep.W.data.Leaf)(hl':ℓ'∈Ret)(hwalk:(PseudoPrepared.base hd C H D B b hneq Q.prep hDeg).walk ℓ=(PseudoPrepared.base hd C H D B b hneq Q.prep hDeg).walk ℓ')
local notation "Wc'"=>Q.prep.W.cert ℓ'
local notation "Vert'"=>fun t=>older Wc' (v ℓ' hl') (Old t)
local notation "h0'"=>actual_start_old Q ℓ'
local notation "h1'"=>actual_finish_old Q Ret v hV ℓ' hl'
local notation "CAt'"=>compactAt Q Ret CL v hV hEnd hPre ℓ' hl'
variable (j':Fin (count (older (Q.prep.W.cert ℓ') (v ℓ' hl') (oldSet Q n))))(hj:j.val=j'.val)
local notation "nEq"=>actual_same_walk_count Q hDeg ℓ ℓ' hwalk
include hwalk hj in
theorem actual_same_walk_unpruned_class:
    Hom (fineCore (CL.level n hn).E) (CAt n hn j).a (CAt' n hn j').a:=by
  obtain ⟨Z,c,hC,hH⟩:=actual_unpruned_top_fill Q Ret CL v hV hEnd hPre ℓ hl n hn j
  obtain ⟨Z',c',hC',hH'⟩:=actual_unpruned_top_fill Q Ret CL v hV hEnd hPre ℓ' hl' n hn j'
  have hVert:=actual_same_old_vertex_positions Q hDeg Ret v hEnd ℓ hl ℓ' hl' hwalk n
  let v0:=older_zero Wc (v ℓ hl) (Old n) (h0 n hn)
  let v1:=older_last Wc (v ℓ hl) (Old n) (h1 n hn)
  let v0':=older_zero Wc' (v ℓ' hl') (Old n) (h0' n hn)
  let v1':=older_last Wc' (v ℓ' hl') (Old n) (h1' n hn)
  have hEdge:=actual_old_positions_edges (Q.prep.W.cert ℓ).W.pos (Q.prep.W.cert ℓ').W.pos nEq (Vert n) (Vert' n) v0 v1 v0' v1' hVert j j' hj
  have hAllV:=actual_all_top_vertices Q Ret v ℓ hl
  have hV':=actual_all_top_vertices Q Ret v ℓ' hl'
  let hSub:=vertexSubset Wc (v ℓ hl) (Old n) (Old N) (sub hn)
  let hSub':=vertexSubset Wc' (v ℓ' hl') (Old n) (Old N) (sub hn)
  have hL:Z.l.val=Z'.l.val:=
    (actual_subdivision_top_left (Q.prep.W.cert ℓ).W.pos (Vert n) v0 v1 j (Vert N) hAllV hSub Z).trans
      (hEdge.1.trans (actual_subdivision_top_left (Q.prep.W.cert ℓ').W.pos (Vert' n) v0' v1' j' (Vert' N) hV' hSub' Z').symm)
  have hR:Z.r.val=Z'.r.val:=
    (actual_subdivision_top_right (Q.prep.W.cert ℓ).W.pos (Vert n) v0 v1 j (Vert N) hAllV hSub Z).trans
      ((congrArg (·+1) hEdge.2).trans (actual_subdivision_top_right (Q.prep.W.cert ℓ').W.pos (Vert' n) v0' v1' j' (Vert' N) hV' hSub' Z').symm)
  have hSize:Z.size=Z'.size:=by unfold Subdivision.size;rw[hL,hR]
  have hTop(k:Fin Z.size):Hom (fineCore (CL.level N hnN).E)
      (CAt N hnN (Z.ix k)).a (CAt' N hnN (Z'.ix (Fin.cast hSize k))).a:=by
    let i:Fin (Q.prep.W.cert ℓ).W.n:=⟨(Z.ix k).val,by
      exact (Z.ix k).isLt.trans_eq (actual_top_count Q Ret v ℓ hl)⟩
    let i':Fin (Q.prep.W.cert ℓ').W.n:=⟨(Z'.ix (Fin.cast hSize k)).val,by
      exact (Z'.ix (Fin.cast hSize k)).isLt.trans_eq (actual_top_count Q Ret v ℓ' hl')⟩
    have hi:i.val=i'.val:=by
      change Z.l.val+k.val=Z'.l.val+(Fin.cast hSize k).val
      rw[hL] <;> rfl
    have he:topIndex Q Ret v ℓ hl i=Z.ix k:=Fin.ext rfl
    have he':topIndex Q Ret v ℓ' hl' i'=Z'.ix (Fin.cast hSize k):=Fin.ext rfl
    rw[←he,←he']
    exact actual_same_walk_top_compact_class Q hDeg Ret CL v hV hEnd hPre ℓ hl ℓ' hl' hwalk i i' hi
  have hp:=actual_forall₂_ofFn (fineCore (CL.level N hnN).E) hSize
    (fun k:Fin Z.size=>(CAt N hnN (Z.ix k)).a)
    (fun k:Fin Z'.size=>(CAt' N hnN (Z'.ix k)).a) hTop
  have hEq : ∀ t (he : n+(N-n)=t) (ht : t≤N),
      ActualPrimitiveFilledConcGeometry.oldCore (CL.level t ht).E (range (fun i => Fin.cast
        (congrArg (fun u => (Pc.P u).n) he) (olderAt Pc n (N-n) i)))=fineCore (CL.level n hn).E:=by
    intro t he ht
    subst t
    exact actual_old_core_eq_older Pc n (N-n) (CL.level n hn).E (CL.level (n+(N-n)) ht).E
      (actual_center_chart Q CL n hn) (actual_center_chart Q CL (n+(N-n)) ht)
  have hOld := hEq N (Nat.add_sub_of_le hn) hnN
  rw[←hOld] at hH hH' ⊢
  exact actual_coarse_same_class (CL.level N hnN).E (CL.crossing N hnN).B (oldTop)
    (CL.crossing N hnN).B_pos (CL.crossing N hnN).B_sep hC hH hC' hH' hp
local notation "len"=>retainedLen MH U κ Utop N Ret BL g AC
local notation "seg"=>retainedSeg MH U κ Utop N Ret BL g AC
local notation "BL'"=>BL n ℓ'
local notation "a0"=>fun k:Fin (BL n ℓ)=>(ActualPrimitiveAllCrossingsFamily.completeAt MH U κ Utop N Ret BL g AC n hn ℓ hl k.val k.isLt).a
local notation "a1"=>fun k:Fin (BL n ℓ')=>(ActualPrimitiveAllCrossingsFamily.completeAt MH U κ Utop N Ret BL g AC n hn ℓ' hl' k.val k.isLt).a

include hwalk hl hl' in
/-- Actual hSame, including correct retained len and exact ordinal
segment classes. The comparison of unpruned coarse lists is done
first; only then is Trivial tested on both lists simultaneously. -/
theorem actual_same_walk_retained:
    len n ℓ=len n ℓ'∧∀k<len n ℓ,Hom (fineCore (CL.level n hn).E) (seg n ℓ k) (seg n ℓ' k):=by
  have hCount:=actual_same_unpruned_count Q hDeg Ret v hEnd ℓ hl ℓ' hl' hwalk n
  have hLen:BL n ℓ=BL n ℓ':=by simpa only[blockLen,dif_pos hl,dif_pos hl'] using hCount
  have hUn:List.Forall₂ (Hom (fineCore (CL.level n hn).E)) ((List.finRange (BL n ℓ)).map a0)
      ((List.finRange (BL n ℓ')).map a1):=by
    rw[←List.ofFn_eq_map,←List.ofFn_eq_map]
    apply actual_forall₂_ofFn _ hLen
    intro k
    let u:Fin (count (Vert n)):=⟨k.val,by simpa[blockLen,hl] using k.isLt⟩
    let u':Fin (count (Vert' n)):=⟨(Fin.cast hLen k).val,by simpa[blockLen,hl'] using (Fin.cast hLen k).isLt⟩
    exact actual_same_walk_unpruned_class Q hDeg Ret CL v hV hEnd hPre ℓ hl n hn u ℓ' hl' hwalk u' rfl
  have hF:=actual_same_filtered_list (fineCore (CL.level n hn).E) hUn
  have hK₀:=actual_kept_compact_list MH U κ Utop N Ret BL g AC n hn ℓ hl
  have hK₁:=actual_kept_compact_list MH U κ Utop N Ret BL g AC n hn ℓ' hl'
  change List.Forall₂ (Hom (⋃i,disk (CL.level n hn).E i))
      (((List.finRange (BL n ℓ)).map a0).filter (fun a=>decide (¬Trivial (⋃i,disk (CL.level n hn).E i) a)))
      (((List.finRange (BL n ℓ')).map a1).filter (fun a=>decide (¬Trivial (⋃i,disk (CL.level n hn).E i) a))) at hF
  have hF : List.Forall₂ (Hom (fineCore (CL.level n hn).E))
      ((List.finRange (len n ℓ)).map (fun m=>seg n ℓ m.val))
      ((List.finRange (len n ℓ')).map (fun m=>seg n ℓ' m.val)) := by
    rw [hK₀,hK₁]
    exact hF
  have hLen':len n ℓ=len n ℓ':=by simpa only[List.length_map,List.length_finRange] using hF.length_eq
  refine ⟨hLen',fun k hk=>?_⟩
  have hK':k<len n ℓ':=hLen' ▸ hk
  have h:=hF.get (i:=k) (by simpa using hk) (by simpa using hK')
  simpa using h
end GeneralMultibrot.ActualPrimitivePseudoPriorCoarseSameWalk

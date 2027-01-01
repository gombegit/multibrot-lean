/- Corrected actual same prior/fine data support finite retained
generation and new positive-boundary transfer. No global conjugacy. -/
module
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
open GeneralMultibrot.ActualPrimitiveAllRawBlocks (older older_last older_zero vertex vertex_succ)
namespace GeneralMultibrot.ActualPrimitivePseudoPriorTopSameWalk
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
local notation "hnN"=>show N≤N from le_rfl
local notation "h0"=>actual_start_old Q ℓ
local notation "h1"=>actual_finish_old Q Ret v hV ℓ hl
theorem actual_all_top_vertices:Vert N=univ:=by
  dsimp only [older]
  rw[oldSet_top_eq Q]
  simp
theorem actual_top_count:count (Vert N)=(Q.prep.W.cert ℓ).W.n:=
  actual_count_univ _ (actual_all_top_vertices Q Ret v ℓ hl)
def topIndex(i:Fin (Q.prep.W.cert ℓ).W.n):Fin (count (Vert N)):=⟨i.val,by rw[actual_top_count Q Ret v ℓ hl];exact i.isLt⟩
local notation "TIdx"=>topIndex Q Ret v ℓ hl
local notation "RAt"=>rawAt Q Ret CL v hV hEnd hPre ℓ hl
local notation "CAt"=>compactAt Q Ret CL v hV hEnd hPre ℓ hl
local notation "BIdx"=>blockIndex Q Ret v ℓ hl
local notation "z0"=>older_zero Wc (v ℓ hl) (Old N) (h0 N le_rfl)
local notation "z1"=>older_last Wc (v ℓ hl) (Old N) (h1 N le_rfl)
include hV in
theorem actual_top_first(i:Fin (Q.prep.W.cert ℓ).W.n):first (Vert N) (Q.prep.W.cert ℓ).W.pos z0 z1 (TIdx i)=i:=by
  apply Fin.ext
  exact actual_first_univ (Q.prep.W.cert ℓ).W.pos (Vert N)
    (actual_all_top_vertices Q Ret v ℓ hl) z0 z1 (TIdx i)
include hV in
theorem actual_top_last(i:Fin (Q.prep.W.cert ℓ).W.n):last (Vert N) (Q.prep.W.cert ℓ).W.pos z0 z1 (TIdx i)=i:=by
  apply Fin.ext
  exact actual_last_univ (Q.prep.W.cert ℓ).W.pos (Vert N)
    (actual_all_top_vertices Q Ret v ℓ hl) z0 z1 (TIdx i)
theorem actual_top_raw_eq(i:Fin (Q.prep.W.cert ℓ).W.n):(RAt N hnN (TIdx i)).γ=((Q.prep.W.cert ℓ).W.seg i).γ:=by
  have hSpec:=chosenCrossing_spec Q Ret CL v hV hEnd hPre
    N hnN ℓ hl (TIdx i).val (BIdx N (TIdx i)).isLt
  apply ContinuousMap.ext
  intro z
  rw[(RAt N hnN (TIdx i)).time.raw_eq]
  unfold rawAt
  rw[hSpec.1,hSpec.2.1,
    actual_top_first Q Ret v hV ℓ hl i,
    actual_top_last Q Ret v hV ℓ hl i,
    ((Q.prep.W.cert ℓ).W.seg i).eq]

local notation "MTop"=>literalLevel MH U κ N (CL.level N hnN) (CL.crossing N hnN)
  (chooseShell MH U κ Utop N Ret BL g AC N hnN)
theorem actual_top_thin_eq:(MTop).X=physicalDomain Utop KT:=by
  change (CL.crossing N hnN).trim.F.thin=physicalDomain Utop KT
  rw[(CL.crossing N hnN).trim.thin_eq,
    ←actual_old_union Q CL N hnN,
    oldSet_top_eq Q]
  simp[physicalDomain]
theorem actual_top_chosen_raw(i:Fin (Q.prep.W.cert ℓ).W.n)(z:J):
    ((CAt N hnN (TIdx i)).raw.raw.path z:ℂ)=(((Q.prep.W.cert ℓ).W.seg i).γ (clos z)):=
  ((CAt N hnN (TIdx i)).raw.raw.exactPath z).trans
    (by rw[(CAt N hnN (TIdx i)).raw_eq];exact congrArg (fun p:C(unitInterval,ℂ)=>p (clos z)) (actual_top_raw_eq Q Ret CL v hV hEnd hPre ℓ hl i))
/- The actual source quotient of a top retained edge is exactly
the gapPath of the very same certified physical segment. Access to
Base.walk equality therefore gives a genuine top physical PHom. -/
/-- Generic certified projection transport: equality of entire
physical walk data transports the source/target and path pointwise
over the identical natural edge index. This avoids rewriting a
dependent Fin through a field equality by bare rw. -/
theorem actual_walk_edge_transport {q:ℕ}{U:Set ℂ}{K:Fin q→Set ℂ}
    {Prim:Set (Fin q)}{p₀:ℝ→ℂ}{e:Fin q}
    (W W':PhysicalWalk (U:=U) (K:=K) Prim p₀ e)(he:W=W')
    (i:Fin W.n)(j:Fin W'.n)(hj:i.val=j.val):
    W.src i=W'.src j∧W.tgt i=W'.tgt j∧(W.seg i).γ=(W'.seg j).γ:=by
  subst W'
  have h:i=j:=Fin.ext hj
  subst j
  exact ⟨rfl,rfl,rfl⟩

variable (ℓ':Q.prep.W.data.Leaf)(hl':ℓ'∈Ret)(hwalk:(PseudoPrepared.base hd C H D B b hneq Q.prep hDeg).walk ℓ=(PseudoPrepared.base hd C H D B b hneq Q.prep hDeg).walk ℓ')
local notation "Wc'"=>Q.prep.W.cert ℓ'
include hwalk in
theorem actual_same_walk_count:(Q.prep.W.cert ℓ).W.n=(Q.prep.W.cert ℓ').W.n:=by
  have h: (PseudoPrepared.base hd C H D B b hneq Q.prep hDeg).slen ℓ=(PseudoPrepared.base hd C H D B b hneq Q.prep hDeg).slen ℓ':=((PseudoPrepared.base hd C H D B b hneq Q.prep hDeg).walk_eq hwalk).1
  change (Q.prep.W.data.W ℓ).n=(Q.prep.W.data.W ℓ').n at h
  simpa only[Q.prep.W.same ℓ,Q.prep.W.same ℓ'] using h
variable (i:Fin (Q.prep.W.cert ℓ).W.n)(i':Fin (Q.prep.W.cert ℓ').W.n)(hi:i.val=i'.val)
include hwalk hi in
theorem actual_same_walk_labels_and_raw:
    (Q.prep.W.cert ℓ).W.src i=(Q.prep.W.cert ℓ').W.src i'∧(Q.prep.W.cert ℓ).W.tgt i=(Q.prep.W.cert ℓ').W.tgt i'∧
    PHom (gapPath ((Q.prep.W.cert ℓ).W.seg i).γ ((Q.prep.W.cert ℓ).W.seg i).inner)
      (gapPath ((Q.prep.W.cert ℓ').W.seg i').γ ((Q.prep.W.cert ℓ').W.seg i').inner):=by
  have hn:i.val<(Q.prep.W.data.W ℓ).n:=by rw[←Q.prep.W.same ℓ];exact i.isLt
  let j:Fin (Q.prep.W.data.W ℓ).n:=⟨i.val,hn⟩
  let j':Fin (Q.prep.W.data.W ℓ').n:=⟨i'.val,by rw[←Q.prep.W.same ℓ'];exact i'.isLt⟩
  obtain ⟨hs,ht,hp⟩:=GeneralMultibrot.ActualPrimitivePseudoSameTopWalk.actual_same_walk_classes
    Q.prep hDeg ℓ ℓ' hwalk j j' hi
  have he:=actual_walk_edge_transport (Q.prep.W.cert ℓ).W (Q.prep.W.data.W ℓ) (Q.prep.W.same ℓ) i j rfl
  have he':=actual_walk_edge_transport (Q.prep.W.cert ℓ').W (Q.prep.W.data.W ℓ') (Q.prep.W.same ℓ') i' j' rfl
  have ep:gapPath ((Q.prep.W.data.W ℓ).seg j).γ ((Q.prep.W.data.W ℓ).seg j).inner=gapPath ((Q.prep.W.cert ℓ).W.seg i).γ ((Q.prep.W.cert ℓ).W.seg i).inner:=by
    funext u;apply Subtype.ext
    change ((Q.prep.W.data.W ℓ).seg j).γ (toClosed u)=((Q.prep.W.cert ℓ).W.seg i).γ (toClosed u)
    rw[he.2.2]
  have ep':gapPath ((Q.prep.W.data.W ℓ').seg j').γ ((Q.prep.W.data.W ℓ').seg j').inner=gapPath ((Q.prep.W.cert ℓ').W.seg i').γ ((Q.prep.W.cert ℓ').W.seg i').inner:=by
    funext u;apply Subtype.ext
    change ((Q.prep.W.data.W ℓ').seg j').γ (toClosed u)=((Q.prep.W.cert ℓ').W.seg i').γ (toClosed u)
    rw[he'.2.2]
  rw[ep,ep'] at hp
  exact ⟨he.1.trans (hs.trans he'.1.symm),he.2.1.trans (ht.trans he'.2.1.symm),hp⟩
local notation "TIdx'"=>topIndex Q Ret v ℓ' hl'
local notation "RAt'"=>rawAt Q Ret CL v hV hEnd hPre ℓ' hl'
local notation "CAt'"=>compactAt Q Ret CL v hV hEnd hPre ℓ' hl'
local notation "X₀"=>RAt N hnN (TIdx i)
local notation "X₁"=>RAt' N hnN (TIdx' i')
local notation "Y₀"=>CAt N hnN (TIdx i)
local notation "Y₁"=>CAt' N hnN (TIdx' i')
include hwalk hi in
theorem actual_same_walk_top_compact_class:
    Hom (⋃j,disk (CL.level N hnN).E j) (Y₀).a (Y₁).a:=by
  obtain ⟨hs,ht,hP⟩:=actual_same_walk_labels_and_raw Q hDeg ℓ ℓ' hwalk i i' hi
  let map:=selectedLabel Q N hnN
  have hMap:Injective map:=by
    intro j j' he
    exact oldFine_injective Q ⟨N,Nat.lt_succ_self _⟩ he
  have hStart₀:map (X₀).i=(Q.prep.W.cert ℓ).W.src i:=by
    unfold map
    rw[actual_cross_start_label Q Ret CL v hV hEnd hPre ℓ hl N hnN (TIdx i),
      actual_top_first Q Ret v hV ℓ hl i]
  have hStart₁:map (X₁).i=(Q.prep.W.cert ℓ').W.src i':=by
    unfold map
    rw[actual_cross_start_label Q Ret CL v hV hEnd hPre ℓ' hl' N hnN (TIdx' i'),
      actual_top_first Q Ret v hV ℓ' hl' i']
  have hFinish₀:map (X₀).j=vertex Wc (v ℓ hl) i.succ:=by
    unfold map
    rw[actual_cross_finish_label Q Ret CL v hV hEnd hPre ℓ hl N hnN (TIdx i),
      actual_top_last Q Ret v hV ℓ hl i]
  have hFinish₁:map (X₁).j=vertex Wc' (v ℓ' hl') i'.succ:=by
    unfold map
    rw[actual_cross_finish_label Q Ret CL v hV hEnd hPre ℓ' hl' N hnN (TIdx' i'),
      actual_top_last Q Ret v hV ℓ' hl' i']
  have hv:vertex Wc (v ℓ hl) i.succ=vertex Wc' (v ℓ' hl') i'.succ:=by
    rw[vertex_succ Wc (v ℓ hl) (hEnd ℓ hl) i,
      vertex_succ Wc' (v ℓ' hl') (hEnd ℓ' hl') i'] at ht
    exact Option.some.inj ht
  have hI:(Y₀).raw.i=(Y₁).raw.i:=by
    rw[(Y₀).left,(Y₁).left]
    exact congrArg (MH.e N).symm (hMap (hStart₀.trans (hs.trans hStart₁.symm)))
  have hJ:(Y₀).raw.j=(Y₁).raw.j:=by
    rw[(Y₀).right,(Y₁).right]
    exact congrArg (MH.e N).symm (hMap (hFinish₀.trans (hv.trans hFinish₁.symm)))
  exact actual_same_top_raw_center_class MH U Utop κ N (CL.level N hnN) MTop
    (Y₀).a (Y₁).a (g ℓ) (g ℓ') (Y₀).raw (Y₁).raw hI hJ
    (actual_top_thin_eq Q Ret CL v hV hEnd hPre).symm
    (gapPath ((Q.prep.W.cert ℓ).W.seg i).γ ((Q.prep.W.cert ℓ).W.seg i).inner)
    (gapPath ((Q.prep.W.cert ℓ').W.seg i').γ ((Q.prep.W.cert ℓ').W.seg i').inner)
    (fun z=>by
      rw[(Y₀).raw_eq]
      exact congrArg (fun p:C(unitInterval,ℂ)=>p (clos z)) (actual_top_raw_eq Q Ret CL v hV hEnd hPre ℓ hl i).symm)
    (fun z=>by
      rw[(Y₁).raw_eq]
      exact congrArg (fun p:C(unitInterval,ℂ)=>p (clos z)) (actual_top_raw_eq Q Ret CL v hV hEnd hPre ℓ' hl' i').symm)
    hP
local notation "nEq"=>actual_same_walk_count Q hDeg ℓ ℓ' hwalk
include hwalk hEnd in
theorem actual_same_walk_vertex(j:Fin ((Q.prep.W.cert ℓ).W.n+1))(j':Fin ((Q.prep.W.cert ℓ').W.n+1))(he:j.val=j'.val):
    vertex Wc (v ℓ hl) j=vertex Wc' (v ℓ' hl') j':=by
  by_cases hj:j.val<(Q.prep.W.cert ℓ).W.n
  · have hj':j'.val<(Q.prep.W.cert ℓ').W.n:=by rw[←he,←nEq];exact hj
    rw[vertex,dif_pos hj,vertex,dif_pos hj']
    exact (actual_same_walk_labels_and_raw Q hDeg ℓ ℓ' hwalk
      ⟨j.val,hj⟩ ⟨j'.val,hj'⟩ he).1
  · have hj':¬j'.val<(Q.prep.W.cert ℓ').W.n:=by rw[←he,←nEq];exact hj
    rw[vertex,dif_neg hj,vertex,dif_neg hj']
    have heLast:(lastIdx Wc).val=(lastIdx Wc').val:=by
      change (Q.prep.W.cert ℓ).W.n-1=(Q.prep.W.cert ℓ').W.n-1
      rw[nEq]
    have hA:(Q.prep.W.cert ℓ).W.tgt (lastIdx Wc)=(Q.prep.W.cert ℓ').W.tgt (lastIdx Wc'):=
      (actual_same_walk_labels_and_raw Q hDeg ℓ ℓ' hwalk
        (lastIdx Wc) (lastIdx Wc') heLast).2.1
    rw[hEnd ℓ hl,hEnd ℓ' hl'] at hA
    exact Option.some.inj hA
local notation "Vert'"=>fun t=>older Wc' (v ℓ' hl') (Old t)
include hwalk hEnd in
theorem actual_same_old_vertex_positions(t:ℕ)(j:Fin ((Q.prep.W.cert ℓ).W.n+1)):
    j∈Vert t↔Fin.cast (congrArg (·+1) nEq) j∈Vert' t:=by
  change vertex Wc (v ℓ hl) j∈Old t↔vertex Wc' (v ℓ' hl') (Fin.cast (congrArg (·+1) nEq) j)∈Old t
  rw[actual_same_walk_vertex Q hDeg Ret v hEnd ℓ hl ℓ' hl' hwalk j (Fin.cast (congrArg (·+1) nEq) j) rfl]
include hwalk hEnd in
theorem actual_same_unpruned_count(t:ℕ):count (Vert t)=count (Vert' t):=
  actual_old_positions_count nEq (Vert t) (Vert' t)
    (actual_same_old_vertex_positions Q hDeg Ret v hEnd ℓ hl ℓ' hl' hwalk t)
end GeneralMultibrot.ActualPrimitivePseudoPriorTopSameWalk

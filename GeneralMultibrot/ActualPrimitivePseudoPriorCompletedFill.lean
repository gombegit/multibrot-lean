/- Corrected actual same prior/fine data support finite retained
generation and new positive-boundary transfer. No global conjugacy. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoPriorNestedConc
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
open GeneralMultibrot.ActualPrimitivePseudoPriorNestedConc
open GeneralMultibrot.ActualPrimitiveAllRawBlocks (older older_last older_zero vertex)
namespace GeneralMultibrot.ActualPrimitivePseudoPriorCompletedFill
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
local notation "idx"=>blockIndex Q Ret v ℓ hl
local notation "RAt"=>rawAt Q Ret CL v hV hEnd hPre ℓ hl
local notation "lab"=>selectedLabel Q
local notation "sub"=>oldSet_mono Q
local notation "hs"=>actual_start_old Q ℓ
local notation "hf"=>actual_finish_old Q Ret v hV ℓ hl
def compactAt(t:ℕ)(ht:t≤N)(j:Fin (count (Vert t))) :=
  completeAt MH U κ Utop N Ret BL g AC t ht ℓ hl j.val (idx t j).isLt
theorem actual_cross_start_label(t:ℕ)(ht:t≤N)(j:Fin (count (Vert t))):
    lab t ht (RAt t ht j).i=(Q.prep.W.cert ℓ).W.src (first (Vert t) (Q.prep.W.cert ℓ).W.pos
      (older_zero Wc (v ℓ hl) (Old t) (hs t (by omega))) (older_last Wc (v ℓ hl) (Old t) (hf t (by omega))) j):=by
  have he:=chosenCrossing_spec Q Ret CL v hV hEnd hPre
    t ht ℓ hl j.val (idx t j).isLt
  exact actual_endpoint_label Q CL t ht _ _ he.2.2.1
theorem actual_cross_finish_label(t:ℕ)(ht:t≤N)(j:Fin (count (Vert t))):
    lab t ht (RAt t ht j).j=vertex Wc (v ℓ hl) (last (Vert t) (Q.prep.W.cert ℓ).W.pos
      (older_zero Wc (v ℓ hl) (Old t) (hs t (by omega))) (older_last Wc (v ℓ hl) (Old t) (hf t (by omega))) j).succ:=by
  have he:=chosenCrossing_spec Q Ret CL v hV hEnd hPre
    t ht ℓ hl j.val (idx t j).isLt
  exact actual_endpoint_label Q CL t ht _ _ he.2.2.2

variable (n r:ℕ)(hnt:n+r≤τ*p)(i:Fin (count (older (Q.prep.W.cert ℓ) (v ℓ hl) (oldSet Q n))))
local notation "t"=>n+r
local notation "hn"=>show n≤N from by omega
local notation "XS"=>RAt n hn i
local notation "YS"=>compactAt Q Ret CL v hV hEnd hPre ℓ hl n hn i
abbrev preparedSubdivision:=Subdivision (Q.prep.W.cert ℓ).W.pos (Vert n) (Vert t)
    (vertexSubset Wc (v ℓ hl) (Old n) (Old t) (sub (Nat.le_add_right n r)))
    (older_zero Wc (v ℓ hl) (Old n) (hs n (by omega))) (older_last Wc (v ℓ hl) (Old n) (hf n (by omega))) i
variable (SV:preparedSubdivision Q Ret v hV ℓ hl n r hnt i)
local notation "SubTy"=>preparedSubdivision Q Ret v hV ℓ hl n r hnt i
local notation "XT"=>fun j:Fin SV.size=>RAt t hnt (SV.ix j)
local notation "YT"=>fun j:Fin SV.size=>compactAt Q Ret CL v hV hEnd hPre ℓ hl t hnt (SV.ix j)
local notation "j₀"=>⟨0,SV.size_pos⟩
local notation "j₁"=>⟨SV.size-1,by have:=SV.size_pos;omega⟩
theorem actual_nested_start_same:
    (XT j₀).i=olderAt Qc n r (XS).i:=by
  apply actual_same_old_label Q n r hnt
  rw[actual_cross_start_label Q Ret CL v hV hEnd hPre ℓ hl n hn i,
    actual_cross_start_label Q Ret CL v hV hEnd hPre ℓ hl t hnt (SV.ix j₀)]
  exact congrArg (Q.prep.W.cert ℓ).W.src SV.first_zero.symm
theorem actual_nested_finish_same:
    (XT j₁).j=olderAt Qc n r (XS).j:=by
  apply actual_same_old_label Q n r hnt
  rw[actual_cross_finish_label Q Ret CL v hV hEnd hPre ℓ hl n hn i,
    actual_cross_finish_label Q Ret CL v hV hEnd hPre ℓ hl t hnt (SV.ix j₁)]
  exact congrArg (fun z=>vertex Wc (v ℓ hl) z.succ) SV.last_final.symm

/-- The actual new physical union is exactly the newly filled labels
of the Subdivision, with no separately chosen coarse/fine disk. -/
theorem actual_new_physical_labels:
    range (lab t hnt)\range (lab n hn)=Old t\Old n:=by
  have h(m₀:ℕ)(ht:m₀≤N):range (lab m₀ ht)=Old m₀:=by
    let T:It:=⟨m₀,Nat.lt_succ_of_le ht⟩
    ext j;constructor
    · rintro ⟨k,rfl⟩
      exact ((oldLabel Q T).symm k).property
    · intro hj
      exact ⟨oldLabel Q T ⟨j,hj⟩,oldLabel_exact Q T ⟨j,hj⟩⟩
  rw[h t hnt,h n hn]

/-- Actual finite whole/cut for one coarser block before pruning.
The selected Subdivision has exactly the raw physical Conc produced
by actual_prepared_nested_fixed_conc. -/
theorem actual_prepared_completed_fill
    (cRaw:C(unitInterval,ℂ))(hConc:Conc (⋃j∈Old t\Old n,KT j) (List.ofFn fun j:Fin SV.size=>(XT j).γ) cRaw)
    (hFixed:Fixed (lev G Kt n) (XS).γ cRaw):
    ∃c:C(unitInterval,ℂ),Conc (newCore (CL.level t hnt).E (range (olderAt Pc n r)))
      (List.ofFn fun j:Fin SV.size=>(YT j).a) c∧
      Hom (fineCore (CL.level n hn).E) c (YS).a:=by
  obtain ⟨Tr⟩:=actual_new_boundary Q CL n r hnt
  have hC:Conc (Closed Tr.A) (List.ofFn fun j:Fin SV.size=>(XT j).γ) cRaw:=by
    rw[Tr.closes,actual_new_physical_labels Q n r hnt]
    exact hConc
  have hEndpoints(j:Fin SV.size):((XT j).γ 0∈Closed Tr.A→(XT j).γ 0∈Boundary Tr.A)∧
      ((XT j).γ 1∈Closed Tr.A→(XT j).γ 1∈Boundary Tr.A):=by
    have h0: (XT j).γ 0∈frontier (Q.prep.e (lab t hnt (XT j).i)).val:=by
      have hEq:=selectedLabel_contour Q CL t hnt (XT j).i
      dsimp only at hEq
      rw[hEq];exact (XT j).start
    have h1: (XT j).γ 1∈frontier (Q.prep.e (lab t hnt (XT j).j)).val:=by
      have hEq:=selectedLabel_contour Q CL t hnt (XT j).j
      dsimp only at hEq
      rw[hEq];exact (XT j).finish
    let f:=actual_new_crossing_endpoint MH n r
      (oldCore Q)
      (fun i:Fin Q.prep.q₀=>(Q.prep.e i).val)
      (actual_top_core_nonempty Q)
      (actual_top_core_disjoint Q)
      (lab n hn) (lab t hnt)
      (selectedLabel_core Q n hn)
      (selectedLabel_core Q t hnt)
      (actual_top_closed_disjoint Q)
      (CL.level t hnt).E (CL.crossing t hnt).B Tr
    exact ⟨f (XT j).i h0,f (XT j).j h1⟩
  exact actual_completed_block_fill Q.tower MH Q.matchF U Utop κ Ret BL g AC n r hnt ℓ hl (idx n i)
    SV.size_pos (fun j=>idx t (SV.ix j))
    (fun k hk=>actual_center_count Q CL k (hk.trans hnt))
    (fun z hz=>actual_retained_collar Q CL n r hnt (XS).i hz)
    (fun z hz=>actual_retained_collar Q CL n r hnt (XS).j hz)
    (actual_nested_start_same Q Ret CL v hV hEnd hPre ℓ hl n r hnt i SV)
    (actual_nested_finish_same Q Ret CL v hV hEnd hPre ℓ hl n r hnt i SV)
    Tr.A Tr.disj Tr.oldExterior Tr.fineExterior Tr.mapped cRaw hC hFixed hEndpoints
    (fun j u=>actual_rawAt_regular Q Ret CL v hV hEnd hPre ℓ hl t hnt (SV.ix j) u)
/-- No Conc premise is added at the prepared boundary: the actual
certified measured walk determines the physical Conc and subdivision,
and the same completeAt data determines the pruned center class. The
coarse compact class is required nontrivial because this is exactly a
retained (keptSet) coarse block. -/
theorem actual_prepared_pruned_fill
    (hNon:¬Trivial (fineCore (CL.level n hn).E) (YS).a):
    ∃Z:SubTy,∃w:C(unitInterval,ℂ),
      Conc (newCore (CL.level t hnt).E (range (olderAt Pc n r)))
        ((List.ofFn fun j:Fin Z.size=>
          (compactAt Q Ret CL v hV hEnd hPre ℓ hl t hnt (Z.ix j)).a).filter
            (fun a=>decide (¬Trivial (fineCore (CL.level t hnt).E) a))) w∧
      Hom (fineCore (CL.level n hn).E) w (YS).a:=by
  obtain ⟨Z,cRaw,hRaw,hFixed⟩:=actual_prepared_nested_fixed_conc Q Ret CL v hV hEnd hPre ℓ hl n t hn hnt (Nat.le_add_right n r) i
  obtain ⟨c,hC,hH⟩:=actual_prepared_completed_fill Q Ret CL v hV hEnd hPre ℓ hl n r hnt i Z cRaw hRaw hFixed
  have hOld:GeneralMultibrot.ActualPrimitiveFilledConcGeometry.oldCore (CL.level t hnt).E
      (range (olderAt Pc n r))=fineCore (CL.level n hn).E:=by
    ext z;constructor
    · intro hz
      obtain ⟨j,hj⟩:=mem_iUnion.1 hz
      obtain ⟨k,hk⟩:=j.property
      refine mem_iUnion.2 ⟨k,?_⟩
      change z∈GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery.disk (CL.level n hn).E k
      rw[←actual_center_chart Q CL n hn k,
        ←olderAt_eq Pc n r k,hk,
        actual_center_chart Q CL t hnt j.val]
      exact hj
    · intro hz
      obtain ⟨k,hk⟩:=mem_iUnion.1 hz
      refine mem_iUnion.2 ⟨⟨olderAt Pc n r k,mem_range_self k⟩,?_⟩
      change z∈GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery.disk (CL.level t hnt).E (olderAt Pc n r k)
      rw[←actual_center_chart Q CL t hnt,
        olderAt_eq,actual_center_chart Q CL n hn]
      exact hk
  have hProperFine:∀a∈(List.ofFn fun j:Fin Z.size=>
      (compactAt Q Ret CL v hV hEnd hPre ℓ hl t hnt (Z.ix j)).a),
      Proper (fineCore (CL.level t hnt).E) a:=by
    intro a ha
    obtain ⟨j,hj⟩:= (List.mem_ofFn' _ _).1 ha
    rw[←hj]
    exact (compactAt Q Ret CL v hV hEnd hPre ℓ hl t hnt (Z.ix j)).raw.proper
  obtain ⟨w,hw,hHom⟩:=GeneralMultibrot.ActualPrimitivePrunedLiteralSlice.actual_pruned_center_slice
    (CL.level n hn).E (CL.level t hnt).E (CL.crossing t hnt).B (range (olderAt Pc n r)) hOld
    (CL.crossing t hnt).B_pos (CL.crossing t hnt).B_sep _ (YS).a c hC hH hNon hProperFine
  exact ⟨Z,w,hw,hHom⟩
/-- The finer order embedding includes exactly the block indices in
the literal interval, before any path or class is examined. -/
def sliceIndex:Fin SV.size↪o Fin (BL t ℓ):=
  OrderEmbedding.ofStrictMono (fun j=>idx t (SV.ix j)) (by
    intro u v huv
    change SV.l.val+u.val<SV.l.val+v.val
    exact Nat.add_lt_add_left huv _)
local notation "SI"=>sliceIndex Q Ret v hV ℓ hl n r hnt i SV
local notation "RI"=>retainedIdx MH U κ Utop N Ret BL g AC t hnt ℓ hl
local notation "RL"=>retainedLen MH U κ Utop N Ret BL g AC t ℓ
local notation "RS"=>retainedSeg MH U κ Utop N Ret BL g AC t ℓ
local notation "fnA"=>fun j:Fin (BL t ℓ)=>(completeAt MH U κ Utop N Ret BL g AC t hnt ℓ hl j.val j.isLt).a

/-- Actual pruning order equals the restriction of the same global
retained order. This compares raw positions by membership in SI,
not by the equality or class of their compact representatives. -/
theorem actual_prepared_slice_prune_eq:
    ((List.ofFn fun j:Fin SV.size=>(YT j).a).filter
        (fun a=>decide (¬Trivial (fineCore (CL.level t hnt).E) a)))=
      (((List.finRange RL).filter (fun j=>decide (RI j∈range SI))).map (fun j=>RS j.val)):=by
  classical
  have hKeep(j:Fin (BL t ℓ)):j∈range RI↔¬Trivial (fineCore (CL.level t hnt).E) (fnA j):=by
    have hRange:range RI=(keptSet MH U κ Utop N Ret BL g AC t hnt ℓ hl:Set (Fin (BL t ℓ))):=by
      unfold retainedIdx;exact Finset.range_orderEmbOfFin _ _
    rw[hRange]
    change j∈keptSet MH U κ Utop N Ret BL g AC t hnt ℓ hl↔_
    rw[keptSet,Finset.mem_filter]
    exact ⟨fun h=>(not_congr ((completeAt MH U κ Utop N Ret BL g AC t hnt ℓ hl j.val j.isLt).trivial_iff)).1 h.2,
      fun h=>⟨Finset.mem_univ _,(not_congr ((completeAt MH U κ Utop N Ret BL g AC t hnt ℓ hl j.val j.isLt).trivial_iff)).2 h⟩⟩
  have hEq:=GeneralMultibrot.ActualPrimitivePrunedLiteralSlice.actual_slice_filter_order
    SI RI (fun j=>¬Trivial (fineCore (CL.level t hnt).E) (fnA j)) hKeep fnA
  have hLeft:((List.ofFn fun j:Fin SV.size=>(YT j).a).filter (fun a=>decide (¬Trivial (fineCore (CL.level t hnt).E) a)))=
      (((List.finRange SV.size).map SI).filter (fun j=>decide (¬Trivial (fineCore (CL.level t hnt).E) (fnA j)))).map fnA:=by
    rw[List.ofFn_eq_map]
    rw[List.filter_map,List.filter_map,List.map_map]
    rfl
  have hRight:(((List.finRange RL).filter (fun j=>decide (RI j∈range SI))).map (fun j=>RS j.val))=
      (((List.finRange RL).map RI).filter (fun j=>decide (j∈range SI))).map fnA:=by
    rw[List.filter_map,List.map_map]
    apply List.map_congr_left
    intro j hj
    exact retainedSeg_eq MH U κ Utop N Ret BL g AC t hnt ℓ hl j.val j.isLt
  exact hLeft.trans (hEq.symm.trans hRight.symm)
end GeneralMultibrot.ActualPrimitivePseudoPriorCompletedFill

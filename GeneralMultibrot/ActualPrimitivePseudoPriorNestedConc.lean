/- Corrected actual same prior/fine data support finite retained
generation and new positive-boundary transfer. No global conjugacy. -/
module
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
open GeneralMultibrot.ActualPrimitiveAllRawBlocks (older older_last older_zero vertex)
namespace GeneralMultibrot.ActualPrimitivePseudoPriorNestedConc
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
def blockIndex(t:ℕ)(i:Fin (count (Vert t))):Fin (BL t ℓ):=⟨i.val,by simpa[blockLen,hl] using i.isLt⟩
def rawAt(t:ℕ)(ht:t≤N)(i:Fin (count (Vert t))):
    AnyCrossing MH U κ t (CL.level t ht) (CL.crossing t ht) (g ℓ) Utop:=
  (AC).cross t ht ℓ hl i.val (blockIndex Q Ret v ℓ hl t i).isLt

theorem chosenCrossing_spec(t:ℕ)(ht:t≤N)(l:Leaf)(hl:l∈Ret)(n:ℕ)(hn:n<BL t l):
    let V:=older (Q.prep.W.cert l) (v l hl) (Old t)
    let h0:=actual_start_old Q l t ht
    let hf:=actual_finish_old Q Ret v hV l hl t ht
    let i:Fin (count V):=⟨n,by simpa [blockLen,hl] using hn⟩
    let a:=first V (Q.prep.W.cert l).W.pos (older_zero (Q.prep.W.cert l) (v l hl) (Old t) h0)
      (older_last (Q.prep.W.cert l) (v l hl) (Old t) hf) i
    let b:=last V (Q.prep.W.cert l).W.pos (older_zero (Q.prep.W.cert l) (v l hl) (Old t) h0)
      (older_last (Q.prep.W.cert l) (v l hl) (Old t) hf) i
    let X:=(AC).cross t ht l hl n hn
    X.time.l=(Q.prep.W.cert l).W.left a∧X.time.r=(Q.prep.W.cert l).W.right b∧
    KT ((Q.prep.W.cert l).W.src a)=closure ((CL.crossing t ht).W X.i)∧
    KT (vertex (Q.prep.W.cert l) (v l hl) b.succ)=closure ((CL.crossing t ht).W X.j):=
  (actual_raw_crossing_at Q Ret CL v hV hEnd hPre t ht l hl ⟨n,by simpa [blockLen,hl] using hn⟩).choose_spec

theorem oldSet_mono : Monotone Old:=by
  intro n t hnt i hi
  change oldCore Q i⊆core G Kt n at hi
  change oldCore Q i⊆core G Kt t
  apply hi.trans
  rw[(Qc.P n).actual_whole_union,(Qc.P t).actual_whole_union]
  obtain ⟨E,hE⟩:=actual_part_into_top Qc n t hnt
  intro z hz
  obtain ⟨j,hj⟩:=mem_iUnion.1 hz
  exact mem_iUnion.2 ⟨E j,hE j ▸ hj⟩

theorem actual_old_union(t:ℕ)(ht:t≤N):
    (⋃j∈Old t,KT j)=⋃i,closure ((CL.crossing t ht).W i):=by
  let lab:=oldLabel Q ⟨t,Nat.lt_succ_of_le ht⟩
  ext z
  constructor
  · intro hz
    obtain ⟨j,hj⟩:=mem_iUnion.1 hz
    obtain ⟨hj,hz⟩:=mem_iUnion.1 hj
    have hE:KT j=closure ((CL.crossing t ht).W (lab ⟨j,hj⟩)):=by
      rw [CL.literalW]
      change KT j=closure (Q.prep.e (oldFine Q ⟨t,Nat.lt_succ_of_le ht⟩ (lab ⟨j,hj⟩))).val
      rw[oldLabel_exact]
    exact mem_iUnion.2 ⟨lab ⟨j,hj⟩,hE ▸ hz⟩
  · intro hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    let j:=lab.symm i
    refine mem_iUnion.2 ⟨j.val,mem_iUnion.2 ⟨j.property,?_⟩⟩
    rw [CL.literalW] at hi
    exact hi

/-- Crossing endpoints and all middle points are in the actual
old exterior (outside the unsmoothed compact cores). -/
theorem actual_old_frontier_regular(t:ℕ)(ht:t≤N)(i:Fin (Qc.P t).n)
    {z:ℂ}(hz:z∈frontier ((CL.crossing t ht).W i)):
    z∈lev G Kt t:=by
  intro hCore
  rw[(Qc.P t).actual_whole_union] at hCore
  obtain ⟨j,hj⟩:=mem_iUnion.1 hCore
  have hEq:∀j,(Qc.P t).E j⊆(CL.crossing t ht).W j:=by
    rw[CL.literalW]
    exact actual_old_core_positive Q ⟨t,Nat.lt_succ_of_le ht⟩
  have hW:Pairwise (Disjoint on fun i=>closure ((CL.crossing t ht).W i)):=
    (CL.crossing t ht).trim.C.separated
  by_cases e:j=i
  · subst j
    exact (show z∉(CL.crossing t ht).W i from
      by rw[frontier,((CL.crossing t ht).jordan i).isOpen.interior_eq] at hz;exact hz.2) (hEq i hj)
  · exact disjoint_left.1 (hW e) (subset_closure (hEq j hj)) (frontier_subset_closure hz)

include CL in
theorem actual_old_coarse_domain_regular(t:ℕ)(ht:t≤N):
    coarseDomain Utop KT (Old t)⊆lev G Kt t:=by
  intro z hz hCore
  rw[(Qc.P t).actual_whole_union] at hCore
  obtain ⟨j,hj⟩:=mem_iUnion.1 hCore
  apply hz.2
  rw[actual_old_union Q CL t ht]
  refine mem_iUnion.2 ⟨j,subset_closure ?_⟩
  rw[CL.literalW]
  exact actual_old_core_positive Q ⟨t,Nat.lt_succ_of_le ht⟩ j hj

/-- The exact crossing is a proper compact path in the positive
coarse-hole complement, even though its endpoints are in the
larger original unsmoothed exterior. -/
theorem actual_rawAt_proper(t:ℕ)(ht:t≤N)(i:Fin (count (Vert t))):
    Proper (coarseDomain Utop KT (Old t))ᶜ (rawAt Q Ret CL v hV hEnd hPre ℓ hl t ht i).γ:=by
  let X:=rawAt Q Ret CL v hV hEnd hPre ℓ hl t ht i
  refine ⟨?_,?_,?_⟩
  · intro hz
    apply hz.2
    rw[actual_old_union Q CL t ht]
    exact mem_iUnion.2 ⟨X.i,frontier_subset_closure X.start⟩
  · intro hz
    apply hz.2
    rw[actual_old_union Q CL t ht]
    exact mem_iUnion.2 ⟨X.j,frontier_subset_closure X.finish⟩
  · intro y hy hy' hz
    apply hz
    refine ⟨X.time.raw_range (mem_range_self y),?_⟩
    rw[actual_old_union Q CL t ht]
    intro hBad
    obtain ⟨j,hj⟩:=mem_iUnion.1 hBad
    exact X.middle y hy hy' j hj

/-- The entire literal raw crossing, not merely its open middle,
lies in the true unsmoothed exterior. -/
theorem actual_rawAt_regular(t:ℕ)(ht:t≤N)(i:Fin (count (Vert t)))(u:unitInterval):
    (rawAt Q Ret CL v hV hEnd hPre ℓ hl t ht i).γ u∈lev G Kt t:=by
  let X:=rawAt Q Ret CL v hV hEnd hPre ℓ hl t ht i
  by_cases h0:u=0
  · subst u
    exact actual_old_frontier_regular Q CL t ht X.i X.start
  by_cases h1:u=1
  · subst u
    exact actual_old_frontier_regular Q CL t ht X.j X.finish
  apply actual_old_coarse_domain_regular Q CL t ht
  refine ⟨X.time.raw_range (mem_range_self u),?_⟩
  rw[actual_old_union Q CL t ht]
  intro hBad
  obtain ⟨j,hj⟩:=mem_iUnion.1 hBad
  exact X.middle u h0 h1 j hj

/-- Every top positive disk has its own true ambient chart; no new
coarse region is selected for the fixed Conc construction. -/
theorem actual_top_positive_disk_chart(i:Fin Q.prep.q₀):∃E:ℂ≃ₜℂ,E ''closedBall 0 1=KT i:=by
  have hj:=actual_top_jordan Q i
  obtain ⟨E,_,_,he⟩:=hj.isJordanCurve_frontier.exists_homeomorph_image_sphere
  have hI:(Q.prep.e i).val=TauCeti.filledHull (frontier (Q.prep.e i).val)\frontier (Q.prep.e i).val:=
    hj.isJordanCurve_frontier.eq_filledHull_sdiff_of_isOpen_of_isBounded hj.isOpen hj.isBounded
  exact ⟨E,he.trans ((congrArg closure hI).trans hj.isJordanCurve_frontier.closure_filledHull_sdiff).symm⟩

variable (n t:ℕ)(hn:n≤τ*p)(ht:t≤τ*p)(hnt:n≤t)
local notation "sub"=>oldSet_mono Q hnt
local notation "h0"=>actual_start_old Q ℓ n hn
local notation "hf"=>actual_finish_old Q Ret v hV ℓ hl n hn
variable (i:Fin (count (older (Q.prep.W.cert ℓ) (v ℓ hl) (oldSet Q n))))
local notation "XS"=>rawAt Q Ret CL v hV hEnd hPre ℓ hl n hn i
local notation "XT"=>fun j=>rawAt Q Ret CL v hV hEnd hPre ℓ hl t ht j

/-- Every old crossing decomposes into a consecutive finite list
of the same actual finer crossings, by fixed endpoints inside
the original old exterior. This is the literal physical input
to actual_whole_physical_fill_step (including m=1). -/
theorem actual_prepared_nested_fixed_conc:
    ∃T:Subdivision (Q.prep.W.cert ℓ).W.pos (Vert n) (Vert t) (vertexSubset Wc (v ℓ hl) (Old n) (Old t) sub)
      (older_zero Wc (v ℓ hl) (Old n) h0) (older_last Wc (v ℓ hl) (Old n) hf) i,
    ∃cRaw:C(unitInterval,ℂ),Conc (⋃j∈Old t\Old n,KT j)
      (List.ofFn (fun j:Fin T.size=>(XT (T.ix j)).γ)) cRaw∧Fixed (lev G Kt n) (XS).γ cRaw:=by
  obtain ⟨T⟩:=actual_subdivision_data Wc (v ℓ hl) (Old n) (Old t) sub h0 hf i
  refine ⟨T,?_⟩
  have hOld:=chosenCrossing_spec Q Ret CL v hV hEnd hPre
    n hn ℓ hl i.val (blockIndex Q Ret v ℓ hl n i).isLt
  have hPathOld(u:unitInterval):(XS).γ u=g ℓ
      ((Q.prep.W.cert ℓ).W.left (first (Vert n) (Q.prep.W.cert ℓ).W.pos (older_zero Wc (v ℓ hl) (Old n) h0) (older_last Wc (v ℓ hl) (Old n) hf) i)+
       (u:ℝ)*((Q.prep.W.cert ℓ).W.right (last (Vert n) (Q.prep.W.cert ℓ).W.pos (older_zero Wc (v ℓ hl) (Old n) h0) (older_last Wc (v ℓ hl) (Old n) hf) i)-
        (Q.prep.W.cert ℓ).W.left (first (Vert n) (Q.prep.W.cert ℓ).W.pos (older_zero Wc (v ℓ hl) (Old n) h0) (older_last Wc (v ℓ hl) (Old n) hf) i))):=by
    rw [(XS).time.raw_eq]
    unfold rawAt
    rw[hOld.1,hOld.2.1]
  have hPathFine(j:Fin (count (Vert t)))(u:unitInterval):
      (XT j).γ u=g ℓ
        ((Q.prep.W.cert ℓ).W.left (first (Vert t) (Q.prep.W.cert ℓ).W.pos (older_zero Wc (v ℓ hl) (Old t) (sub h0)) (older_last Wc (v ℓ hl) (Old t) (sub hf)) j)+
         (u:ℝ)*((Q.prep.W.cert ℓ).W.right (last (Vert t) (Q.prep.W.cert ℓ).W.pos (older_zero Wc (v ℓ hl) (Old t) (sub h0)) (older_last Wc (v ℓ hl) (Old t) (sub hf)) j)-
          (Q.prep.W.cert ℓ).W.left (first (Vert t) (Q.prep.W.cert ℓ).W.pos (older_zero Wc (v ℓ hl) (Old t) (sub h0)) (older_last Wc (v ℓ hl) (Old t) (sub hf)) j))):=by
    have hh:=chosenCrossing_spec Q Ret CL v hV hEnd hPre
      t ht ℓ hl j.val (blockIndex Q Ret v ℓ hl t j).isLt
    rw[(XT j).time.raw_eq]
    dsimp only [rawAt]
    rw[hh.1,hh.2.1]
  exact actual_nested_fixed_conc Wc (v ℓ hl) (Old n) (Old t) sub h0 hf i T (XS).γ (fun j=>(XT j).γ)
    hPathOld (actual_rawAt_proper Q Ret CL v hV hEnd hPre ℓ hl n hn i)
    hPathFine (actual_rawAt_proper Q Ret CL v hV hEnd hPre ℓ hl t ht)
    Q.prep.W.hA Q.prep.Cs Q.prep.Hs Q.prep.Es (Q.prep.W.data.smooth ℓ).continuousOn
    (fun j _=>actual_top_positive_disk_chart Q j)
    (lev G Kt n)
    (actual_old_coarse_domain_regular Q CL n hn)
    (actual_old_frontier_regular Q CL n hn (XS).i (XS).start)
    (actual_old_frontier_regular Q CL n hn (XS).j (XS).finish)
end GeneralMultibrot.ActualPrimitivePseudoPriorNestedConc

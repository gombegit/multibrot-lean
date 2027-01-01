/- Literal finite corrected retained coarse crossings from the same
measured leaf certificate/old labels. No independent raw geometry or
metric choices are made; reuse generic center RawFamily. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoPriorCrossingLevel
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
open GeneralMultibrot.ActualPrimitiveAllRawBlocks GeneralMultibrot.ActualPrimitiveCertifiedPhysicalWalk
open GeneralMultibrot.ActualPrimitivePseudoOriginalCoreComponents
namespace GeneralMultibrot.ActualPrimitivePseudoPriorAllCrossings
set_option autoImplicit false
set_option maxHeartbeats 6000000
variable {d p τ:ℕ}[NeZero p]{a c:ℂ}{φ:ℂ≃ₜℂ}
variable (hd:2≤d){U:Set ℂ}{K:Fin p→Set ℂ}(C:PhysicalHoles U K)
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}(H:Sys (physicalDomain U K) (physicalF U K) P h)
variable {ψ θ:Fin p→ℂ→ℂ}(hExt:∀i,ExteriorPair (K i) (ψ i) (θ i))
variable (hUE:∀i,UniversalEnd (physicalDomain U K) (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i)))
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable {m:ℕ}{arcs:Fin m→Arc P h}(D:MeasuredCanonicalFamily H arcs)
variable {κ Λ w Wout Cerr:ℝ}(B:Arcs p κ w Wout Cerr)(b:B.Arc→Arc P h)(hneq:∀α β,α≠β→¬(b α).Eqv (b β))
variable (Pc:PartTower (criticalIter d a) (GeneralMultibrot.CenterPrimitiveConnector.phaseDisks d p a))(Qc:PartTower (criticalIter d c ∘ φ) (⋃ (i:Fin p), K i))
variable (MH:MarkedParts (criticalIter d a) (criticalIter d c ∘ φ) (GeneralMultibrot.CenterPrimitiveConnector.phaseDisks d p a) (⋃ (i:Fin p), K i) Pc Qc)
variable (Q:PreparedWithPrior (τ:=τ) (Λ:=Λ) (c:=c) (φ:=φ) hd C H hExt hUE Ex D B b hneq Pc Qc MH)
variable {hd C H hExt hUE Ex D B b hneq Pc Qc MH}

def oldSet(t:ℕ):Set (Fin (Q.prep).q₀):=
  Q.oldToFine.symm ⁻¹' oldLabels Qc (fun j=>pseudoOriginalCore (τ:=τ) (Q.eold j)) t

def oldLabel(t:(Fin (τ*p+1))):↥(oldSet Q t.val)≃Fin (Qc.P t.val).n where
  toFun j:=(Q.prior).label t ⟨Q.oldToFine.symm j.val,j.property⟩
  invFun i:=⟨oldFine Q t i,by
    change Q.oldToFine.symm (oldFine Q t i)∈oldLabels Qc (fun j=>pseudoOriginalCore (τ:=τ) (Q.eold j)) t.val
    unfold oldFine
    rw[Q.oldToFine.symm_apply_apply]
    exact (((Q.prior).label t).symm i).property⟩
  left_inv j:=by
    apply Subtype.ext
    change Q.oldToFine (((Q.prior).label t).symm ((Q.prior).label t ⟨Q.oldToFine.symm j.val,j.property⟩)).val=j.val
    rw[Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  right_inv i:=by
    apply ((Q.prior).label t).symm.injective
    rw[Equiv.symm_apply_apply]
    apply Subtype.ext
    exact Q.oldToFine.symm_apply_apply _

theorem oldSet_top_eq:oldSet Q (τ*p)=univ:=by
  ext i
  change G (τ:=τ) Q.eold (Q.oldToFine.symm i)⊆core (criticalIter d c ∘ φ) (⋃ (i:Fin p), K i) (τ*p)↔i∈univ
  rw[(Q.prior).top_eq]
  exact iff_of_true ((Qc.P (τ*p)).sub _) (mem_univ i)

theorem oldLabel_exact(t:(Fin (τ*p+1)))(i:↥(oldSet Q t.val)):
    oldFine Q t (oldLabel Q t i)=i.val:=congrArg Subtype.val ((oldLabel Q t).symm_apply_apply i)

theorem actual_primary_in_all_old(t:(Fin (τ*p+1))){i:Fin (Q.prep).q₀}(hi:i∈((Q.prep.e) ⁻¹' range ((Q.prep.M.actualTower hd).prim (τ*p)))):
    i∈oldSet Q t.val:=by
  obtain ⟨j,hj⟩:=hi
  let l:=(Q.prior).prim (phase j)
  have hCore:pseudoOriginalCore (τ:=τ) (Q.eold l)=K (phase j):=(Q.prior).prim_eq (phase j)
  obtain ⟨z,hz⟩:=((Q.prep).M.Kconn j).nonempty
  have hzK:z∈K (phase j):=(Q.prep).fineCore j ▸ hz
  have hzOld:z∈pseudoOriginalCore (τ:=τ) (Q.eold l):=hCore.symm ▸ hzK
  have hzFine:z∈closure ((Q.prep).e (Q.oldToFine l)).val:=by
    rw[←Q.oldToFine_eq l z hzOld]
    exact subset_closure (mem_connectedComponentIn (core_mem (Q.prep).refinement (Q.prep).chosen _ hzOld.2))
  have hzFine':z∈closure ((Q.prep).e i).val:=by
    rw[←hj]
    exact subset_closure ((Q.prep).M.core_primary (τ*p) j hz)
  have hSame:Q.oldToFine l=i:=by
    by_contra hne
    exact disjoint_left.1 ((Q.prep).Cs.disj _ _ hne) hzFine hzFine'
  change pseudoOriginalCore (τ:=τ) (Q.eold (Q.oldToFine.symm i))⊆core (criticalIter d c ∘ φ) (⋃ (i:Fin p), K i) t.val
  rw[←hSame,Equiv.symm_apply_apply,hCore]
  obtain ⟨E,hE⟩:=actual_part_into_top Qc 0 t.val (Nat.zero_le _)
  have hB:(Qc.P 0).E ((Q.prior).base.symm (phase j))=K (phase j):=by
    rw[(Q.prior).base_eq,Equiv.apply_symm_apply]
  rw[←hB,←hE]
  exact (Qc.P t.val).sub _

theorem actual_leaf_inj(l:(Q.prep.W.data.Leaf)):InjOn ((Q.prep.W.data.g) l) (Ioo (0:ℝ) 1):=by
  let x:=(Q.prep.W).coord l
  have hx:x.val.2∈Ioo 0 (D.X x.val.1):=by
    obtain ⟨k,hk⟩:=mem_iUnion.1 x.property
    obtain ⟨hkJ,hxk⟩:=mem_iUnion.1 hk
    have he:x.val.1=k:=by simpa using hxk.1
    rw[he]
    exact hxk.2.1
  intro s hs t ht he
  rw[(Q.prep.W).leaf_eq l] at he
  change D.q x.val.1 ((x.val.2:ℂ)+(s:ℂ)*I)=D.q x.val.1 ((x.val.2:ℂ)+(t:ℂ)*I) at he
  have h:=D.rect.inj x.val.1 (GeneralMultibrot.CanonicalQuadCore.bx_pt hx hs)
    (GeneralMultibrot.CanonicalQuadCore.bx_pt hx ht) he
  simpa using congrArg Complex.im h

variable {D₀:ℕ}(hDeg:d^τ≤D₀)
variable {C' r:ℕ}{η am:ℝ}(Ret:Set (Q.prep.W.data.Leaf))(hRet:Retained (PseudoPrepared.base hd C H D B b hneq Q.prep hDeg) C' r η am Ret)
include hRet in
theorem actual_retained_terminal(l:(Q.prep.W.data.Leaf))(hl:l∈Ret):
    ∃i:Fin (Q.prep).q₀,i∈((Q.prep.e) ⁻¹' range ((Q.prep.M.actualTower hd).prim (τ*p)))∧((Q.prep.W).cert l).W.tgt (lastIdx ((Q.prep.W).cert l))=some i:=by
  obtain ⟨i,hi⟩:=hRet.ends l hl
  let v:=(Q.prep).e.symm (((Q.prep).M.actualTower hd).prim (τ*p) i)
  refine ⟨v,⟨i,((Q.prep).e.apply_symm_apply _).symm⟩,?_⟩
  change targetOf (Q.prep).Hs (Q.prep).Ls (Q.prep).e (actualSeg (Q.prep).Hs (Q.prep).Ls (Q.prep).Es (Q.prep).e
    (primaryIndex (τ:=τ) hd (Q.prep).e (Q.prep.W).data.start) (Q.prep.W.data.g) (Q.prep.W).data.W l (((Q.prep.W).data.W l).n-1))=
    some (((Q.prep).M.actualTower hd).prim (τ*p) i) at hi
  rw[actualSeg_target Q.prep.Hs Q.prep.Ls Q.prep.Es Q.prep.e
    (primaryIndex (τ:=τ) hd Q.prep.e Q.prep.W.data.start) Q.prep.W.data.g Q.prep.W.data.W l
    ((Q.prep.W.data.W l).n-1) (by have:=(Q.prep.W.data.W l).pos;omega)] at hi
  have hCert:(((Q.prep.W).cert l).W.tgt (lastIdx ((Q.prep.W).cert l))).map (Q.prep).e=some ((Q.prep).e v):=by
    rw[(Q.prep).e.apply_symm_apply]
    have he := congrArg (fun w => w.tgt ⟨w.n-1, Nat.sub_lt w.pos Nat.one_pos⟩) (Q.prep.W.same l)
    exact (congrArg (Option.map Q.prep.e) he).trans hi
  cases hv:((Q.prep.W).cert l).W.tgt (lastIdx ((Q.prep.W).cert l)) with
  | none=>simp[hv] at hCert
  | some j=>
    have he:(Q.prep).e j=(Q.prep).e v:=by simpa only[hv,Option.map_some,Option.some.injEq] using hCert
    exact congrArg some ((Q.prep).e.injective he)

structure Levels where
  level:∀t≤(τ*p),LevelGeometry (P:=Pc) (Q:=Qc) U κ t
  crossing:∀t(ht:t≤(τ*p)),CrossingLevel MH U κ t (level t ht)
  literalW:∀t(ht:t≤(τ*p)),(crossing t ht).W=oldContour Q ⟨t,Nat.lt_succ_of_le ht⟩
  literalAtlas:∀t(ht:t≤(τ*p)),(level t ht).atlas=(Q.prior).atlas ⟨t,Nat.lt_succ_of_le ht⟩
  literalE:∀t(ht:t≤(τ*p)),(level t ht).E=centerDisk (Pc:=Pc) (Qc:=Qc) MH t ((Q.prior).buffer ⟨t,Nat.lt_succ_of_le ht⟩)
  literalB:∀t(ht:t≤(τ*p)),(crossing t ht).B=centerRadius (Pc:=Pc) (Qc:=Qc) MH t ((Q.prior).buffer ⟨t,Nat.lt_succ_of_le ht⟩)

section levels
variable (hPre:(criticalIter d c ∘ φ)⁻¹'U⊆U)(hU:TauCeti.IsJordanDomain U)
variable (S:AdmissibleSource d p c)(hp:0<p)
variable {q:ℂ→ℂ}{Z:Set ℂ}(hZ:IsClosed Z)(hZE:Z⊆S.E)
variable (hq:ContDiff ℝ 1 q)(hφ:∀z,φ z=z+q z)(hOff:∀z∉Z,φ z=z)
variable {ε:ℝ}(hε:0≤ε)(hε2:ε<1/2)(hSmall:∀z,‖fderiv ℝ q z‖≤ε)
variable (L:ℕ)(hL:τ≤L)(hκ:((1+ε)^2/(1-2*ε))^L≤κ)
include hPre hU hp hZ hZE hq hφ hOff hε hε2 hSmall hL hκ in
theorem actual_chosen_levels:Nonempty (Levels Q):=by
  let A(t:(Fin (τ*p+1))):=actualLevel Q S hp hZ hZE hq hφ hOff hε hε2 hSmall L hL hκ t
  choose J hW hB using fun t:(Fin (τ*p+1))=>actualCrossingLevel Q hPre hU S hp hZ hZE hq hφ hOff hε hε2 hSmall L hL hκ t
  exact ⟨⟨fun t ht=>A ⟨t,Nat.lt_succ_of_le ht⟩,fun t ht=>J ⟨t,Nat.lt_succ_of_le ht⟩,
    fun t ht=>hW _,fun t ht=>rfl,fun t ht=>rfl,fun t ht=>hB _⟩⟩
end levels
variable (CL:Levels Q)
variable (v:∀l:(Q.prep.W.data.Leaf),l∈Ret→Fin (Q.prep).q₀)
variable (hV:∀l hl,v l hl∈((Q.prep.e) ⁻¹' range ((Q.prep.M.actualTower hd).prim (τ*p))))
variable (hEnd:∀l hl,((Q.prep.W).cert l).W.tgt (lastIdx ((Q.prep.W).cert l))=some (v l hl))
variable (hPre:(criticalIter d c ∘ φ)⁻¹'U⊆U)
theorem actual_start_old(l:(Q.prep.W.data.Leaf))(t:ℕ)(ht:t≤(τ*p)):
    ((Q.prep.W).cert l).W.src ⟨0,((Q.prep.W).cert l).W.pos⟩∈oldSet Q t:=by
  rw[((Q.prep.W).cert l).W.first]
  exact actual_primary_in_all_old Q ⟨t,Nat.lt_succ_of_le ht⟩
    ⟨(Q.prep.W).data.start l,((Q.prep).e.apply_symm_apply _).symm⟩
include hV in
theorem actual_finish_old(l:(Q.prep.W.data.Leaf))(hl:l∈Ret)(t:ℕ)(ht:t≤(τ*p)):v l hl∈oldSet Q t:=
  actual_primary_in_all_old Q ⟨t,Nat.lt_succ_of_le ht⟩ (hV l hl)

def blockLen(t:ℕ)(l:(Q.prep.W.data.Leaf)):ℕ:=
  if hl:l∈Ret then count (older ((Q.prep.W).cert l) (v l hl) (oldSet Q t)) else 0
variable (t:ℕ)(ht:t≤(τ*p))(l:(Q.prep.W.data.Leaf))(hl:l∈Ret)
def blockFirst(j:Fin (count (older (Q.prep.W.cert l) (v l hl) (oldSet Q t)))):Fin (Q.prep.W.cert l).W.n:=
  first (older (Q.prep.W.cert l) (v l hl) (oldSet Q t)) (Q.prep.W.cert l).W.pos
    (older_zero (Q.prep.W.cert l) (v l hl) (oldSet Q t) (actual_start_old Q l t ht))
    (older_last (Q.prep.W.cert l) (v l hl) (oldSet Q t) (actual_finish_old Q Ret v hV l hl t ht)) j
def blockLast(j:Fin (count (older (Q.prep.W.cert l) (v l hl) (oldSet Q t)))):Fin (Q.prep.W.cert l).W.n:=
  last (older (Q.prep.W.cert l) (v l hl) (oldSet Q t)) (Q.prep.W.cert l).W.pos
    (older_zero (Q.prep.W.cert l) (v l hl) (oldSet Q t) (actual_start_old Q l t ht))
    (older_last (Q.prep.W.cert l) (v l hl) (oldSet Q t) (actual_finish_old Q Ret v hV l hl t ht)) j

include hEnd hV hPre in
theorem actual_raw_crossing_at(j:Fin (count (older (Q.prep.W.cert l) (v l hl) (oldSet Q t)))):
    ∃X:AnyCrossing MH U κ t (CL.level t ht) (CL.crossing t ht) ((Q.prep.W.data.g) l) ((criticalIter d c ∘ φ)^[τ*p]⁻¹'U),
      X.time.l=(Q.prep.W.cert l).W.left ((blockFirst Q Ret v hV t ht l hl) j)∧X.time.r=(Q.prep.W.cert l).W.right ((blockLast Q Ret v hV t ht l hl) j)∧
      closure ((Q.prep).e ((Q.prep.W.cert l).W.src ((blockFirst Q Ret v hV t ht l hl) j))).val=closure ((CL.crossing t ht).W X.i)∧
      closure ((Q.prep).e (vertex (Q.prep.W.cert l) (v l hl) ((blockLast Q Ret v hV t ht l hl) j).succ)).val=closure ((CL.crossing t ht).W X.j):=by
  let T:(Fin (τ*p+1)):=⟨t,Nat.lt_succ_of_le ht⟩
  have hLab(i:↥(oldSet Q t)):closure ((Q.prep).e i.val).val=closure ((CL.crossing t ht).W (oldLabel Q T i)):=by
    rw[CL.literalW]
    change closure ((Q.prep).e i.val).val=closure ((Q.prep).e (oldFine Q T (oldLabel Q T i))).val
    rw[oldLabel_exact]
  exact actual_certified_coarse_crossing MH U κ t (CL.level t ht) (CL.crossing t ht) (Q.prep.W.cert l) (v l hl)
    (oldSet Q t) (Q.prep.W).hA (Q.prep).Cs.sub (fun _ _ hne=>(Q.prep).Cs.disj _ _ hne)
    (actual_preimage_nesting hPre ht) ((Q.prep.W).data.smooth l).continuousOn (actual_leaf_inj Q l)
    (actual_start_old Q l t ht) (actual_finish_old Q Ret v hV l hl t ht) (hEnd l hl) (oldLabel Q T) hLab j

include hV in
theorem actual_block_order(j k:Fin (count (older (Q.prep.W.cert l) (v l hl) (oldSet Q t))))(hjk:j<k):
    (Q.prep.W.cert l).W.right ((blockLast Q Ret v hV t ht l hl) j)≤(Q.prep.W.cert l).W.left ((blockFirst Q Ret v hV t ht l hl) k):=by
  let Vp:=pos (older (Q.prep.W.cert l) (v l hl) (oldSet Q t)) (Q.prep.W.cert l).W.pos (older_zero (Q.prep.W.cert l) (v l hl) (oldSet Q t) (actual_start_old Q l t ht)) (older_last (Q.prep.W.cert l) (v l hl) (oldSet Q t) (actual_finish_old Q Ret v hV l hl t ht))
  have hPos:Vp j.succ≤Vp k.castSucc:=Vp.monotone (by change j.val+1≤k.val;omega)
  have hLt:((blockLast Q Ret v hV t ht l hl) j)<((blockFirst Q Ret v hV t ht l hl) k):=by
    have h₁:=congrArg Fin.val (last_succ_eq (older (Q.prep.W.cert l) (v l hl) (oldSet Q t)) (Q.prep.W.cert l).W.pos (older_zero (Q.prep.W.cert l) (v l hl) (oldSet Q t) (actual_start_old Q l t ht))
      (older_last (Q.prep.W.cert l) (v l hl) (oldSet Q t) (actual_finish_old Q Ret v hV l hl t ht)) j)
    have h₂:=congrArg Fin.val (first_eq (older (Q.prep.W.cert l) (v l hl) (oldSet Q t)) (Q.prep.W.cert l).W.pos (older_zero (Q.prep.W.cert l) (v l hl) (oldSet Q t) (actual_start_old Q l t ht))
      (older_last (Q.prep.W.cert l) (v l hl) (oldSet Q t) (actual_finish_old Q Ret v hV l hl t ht)) k)
    change (Vp j.succ).val≤(Vp k.castSucc).val at hPos
    change ((blockLast Q Ret v hV t ht l hl) j).val+1=(Vp j.succ).val at h₁
    change ((blockFirst Q Ret v hV t ht l hl) k).val=(Vp k.castSucc).val at h₂
    omega
  exact (Q.prep.W.cert l).W.order _ _ hLt

include hV hEnd hPre in
def allActualCrossings:AllCrossings MH U κ ((criticalIter d c ∘ φ)^[τ*p]⁻¹'U) (τ*p) Ret (blockLen Q Ret v) (Q.prep.W.data.g) where
  level:=CL.level
  crossLevel:=CL.crossing
  cross t ht l hl n hn:=
    (actual_raw_crossing_at Q Ret CL v hV hEnd hPre t ht l hl ⟨n,by simpa [blockLen,hl] using hn⟩).choose
  ordered t ht l hl n k hn hk hnk:=by
    let i:Fin (count (older ((Q.prep.W).cert l) (v l hl) (oldSet Q t))):=⟨n,by simpa [blockLen,hl] using hn⟩
    let j:Fin (count (older ((Q.prep.W).cert l) (v l hl) (oldSet Q t))):=⟨k,by simpa [blockLen,hl] using hk⟩
    have hI:=(actual_raw_crossing_at Q Ret CL v hV hEnd hPre t ht l hl i).choose_spec
    have hJ:=(actual_raw_crossing_at Q Ret CL v hV hEnd hPre t ht l hl j).choose_spec
    rw[hI.2.1,hJ.1]
    exact actual_block_order Q Ret v hV t ht l hl i j hnk

include hV hEnd hPre in
def preparedRawFamily:=actualRetainedRawFamily MH U κ ((criticalIter d c ∘ φ)^[τ*p]⁻¹'U) (τ*p) Ret (blockLen Q Ret v) (Q.prep.W.data.g)
  (allActualCrossings Q Ret CL v hV hEnd hPre)

end GeneralMultibrot.ActualPrimitivePseudoPriorAllCrossings

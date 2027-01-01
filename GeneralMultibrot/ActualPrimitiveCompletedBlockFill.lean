/- Source-only: one exact finite list of completed literal crossings
is sufficient for the physical whole/cut and pruning. The inputs are
the actual physical raw Conc, marked contour collars and endpoint
labels, not the sought center class or Kahn cut/whole. -/
module
public import GeneralMultibrot.ActualPrimitiveCanonicalCoarseFillInput
public import GeneralMultibrot.ActualPrimitiveCompletedCrossingPairs
public import GeneralMultibrot.ActualPrimitiveFiniteWholePhysicalFillStep
public import GeneralMultibrot.ActualPrimitivePrunedLiteralSlice
@[expose] public section
noncomputable section
open Set Metric Function Topology unitInterval
open scoped Classical
open GeneralMultibrot.PrimitiveKahnSource GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveCompactKahnClass
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveCoherentMarkTower
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery (J I₀)
open GeneralMultibrot.ActualPrimitiveRegisteredProject
open GeneralMultibrot.ActualPrimitiveRetainedCrossingFamily
open GeneralMultibrot.ActualPrimitiveAllCrossingsFamily
open GeneralMultibrot.ActualPrimitiveCompletedCrossingPairs
open GeneralMultibrot.ActualPrimitiveCanonicalCoarseFillInput
open GeneralMultibrot.ActualPrimitiveMarkedTowerEndInput
open GeneralMultibrot.ActualPrimitiveOldLevelRetention
open GeneralMultibrot.ActualPrimitivePhysicalConcDetour
open GeneralMultibrot.ActualPrimitiveFilledConcGeometry
open GeneralMultibrot.ActualPrimitiveOrderedMappedRaw
open GeneralMultibrot.ActualPrimitiveFiniteLevelDetour
open GeneralMultibrot.ActualPrimitiveFiniteWholePhysicalFillStep
open GeneralMultibrot.ActualPrimitivePrunedLiteralSlice
open GeneralMultibrot.ActualPrimitiveBridgeFixedEnds
namespace GeneralMultibrot.ActualPrimitiveCompletedBlockFill
set_option quotPrecheck false
variable {d N:ℕ}{F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (T:Tower d F G Kᶜ Lᶜ)(M:MarkedParts F G K L P Q)
variable (hMatch:∀t z,z∈lev F K t→M.h t z=GeneralMultibrot.ActualPrimitiveCoherentRootStep.extend (T.H t) z)
variable (V Utop:Set ℂ)(κ:ℝ){Λ:Type}(Ret:Set Λ)(len:ℕ→Λ→ℕ)(leaf:Λ→ℝ→ℂ)
variable (A:AllCrossings M V κ Utop N Ret len leaf)
variable (n m:ℕ)(hnt:n+m≤N)(ℓ:Λ)(hℓ:ℓ∈Ret)(i:Fin (len n ℓ))
variable {s:ℕ}(hs:0<s)(ix:Fin s→Fin (len (n+m) ℓ))
def chosenE(k:ℕ):Fin (P.P k).n→ℂ≃ₜℂ:=
  if h:k≤N then (A.level k h).E else fun _=>Homeomorph.refl _
def chosenB(k:ℕ):Fin (P.P k).n→ℝ:=
  if h:k≤N then (A.crossLevel k h).B else fun _=>2
theorem chosenE_eq(k:ℕ)(hk:k≤N):chosenE M V Utop κ Ret len leaf A k=(A.level k hk).E:=by
  rw[chosenE,dif_pos hk]
theorem chosenB_eq(k:ℕ)(hk:k≤N):chosenB M V Utop κ Ret len leaf A k=(A.crossLevel k hk).B:=by
  rw[chosenB,dif_pos hk]
theorem chosenE_core(k:ℕ)(hk:k≤N)(j:Fin (P.P k).n):
    (P.P k).E j=disk ((chosenE M V Utop κ Ret len leaf A) k) j:=by
  rw[chosenE_eq M V Utop κ Ret len leaf A k hk]
  exact ((A.crossLevel k hk).disk_eq j).symm
theorem chosenB_pos(k:ℕ)(hk:k≤N)(j:Fin (P.P k).n):1<(chosenB M V Utop κ Ret len leaf A) k j:=by
  rw[chosenB_eq M V Utop κ Ret len leaf A k hk];exact (A.crossLevel k hk).B_pos j
theorem chosenB_sep(k:ℕ)(hk:k≤N):Pairwise (Disjoint on broad ((chosenE M V Utop κ Ret len leaf A) k) ((chosenB M V Utop κ Ret len leaf A) k)):=by
  rw[chosenE_eq M V Utop κ Ret len leaf A k hk,chosenB_eq M V Utop κ Ret len leaf A k hk]
  exact (A.crossLevel k hk).B_sep

variable (hCount:∀k≤(n+m),2≤(P.P k).n)
variable (hL:∀z∈closure (((A.crossLevel n (show n≤N from (Nat.le_add_right n m).trans hnt))).W (A.cross n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt).i)\(Q.P n).E (A.cross n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt).i,
  z∈lev G L (n+m)∧M.k (n+m) z∈broad ((A.level (n+m) hnt)).E ((A.crossLevel (n+m) hnt)).B ((M.e (n+m)).symm (olderAt Q n m (A.cross n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt).i)))
variable (hR:∀z∈closure (((A.crossLevel n (show n≤N from (Nat.le_add_right n m).trans hnt))).W (A.cross n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt).j)\(Q.P n).E (A.cross n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt).j,
  z∈lev G L (n+m)∧M.k (n+m) z∈broad ((A.level (n+m) hnt)).E ((A.crossLevel (n+m) hnt)).B ((M.e (n+m)).symm (olderAt Q n m (A.cross n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt).j)))
variable (hStart:((fun j:Fin s=>A.cross (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) (⟨0,hs⟩ : Fin s)).i=olderAt Q n m (A.cross n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt).i)
variable (hFinish:((fun j:Fin s=>A.cross (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) (⟨s-1,by omega⟩ : Fin s)).j=olderAt Q n m (A.cross n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt).j)
variable {ξ:Type}[Finite ξ](C:ξ→ℂ≃ₜℂ)
variable (hDis:Pairwise (Disjoint on fun j=>GeneralMultibrot.ActualPrimitiveConcBoundaryDetour.filled (C j)))
variable (hOld:Closed C⊆lev G L n)(hNew:Boundary C⊆lev G L (n+m))
variable (hMap:M.k (n+m) ''Boundary C⊆newBroad ((A.level (n+m) hnt)).E ((A.crossLevel (n+m) hnt)).B (range (olderAt P n m)))
variable (cRaw:C(I₀,ℂ))
variable (hConc:Conc (Closed C) (List.ofFn fun j:Fin s=>((fun j:Fin s=>A.cross (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) j).γ) cRaw)
variable (hFixed:Fixed (lev G L n) ((A.cross n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt)).γ cRaw)
variable (hEnd:∀j:Fin s,(((fun j:Fin s=>A.cross (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) j).γ 0∈Closed C→((fun j:Fin s=>A.cross (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) j).γ 0∈Boundary C)∧
  (((fun j:Fin s=>A.cross (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) j).γ 1∈Closed C→((fun j:Fin s=>A.cross (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) j).γ 1∈Boundary C))
variable (hMaps:∀j:Fin s,∀u,((fun j:Fin s=>A.cross (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) j).γ u∈lev G L (n+m))

def pairList:List RawPair:=List.ofFn fun j:Fin s=>⟨((fun j:Fin s=>A.cross (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) j).γ,((fun j:Fin s=>completeAt M V κ Utop N Ret len leaf A (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) j).a⟩
theorem pairList_mem(q:RawPair)(hq:q∈(pairList M V Utop κ Ret len leaf A n m hnt ℓ hℓ ix)):
    ∃j:Fin s,q=⟨((fun j:Fin s=>A.cross (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) j).γ,((fun j:Fin s=>completeAt M V κ Utop N Ret len leaf A (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) j).a⟩:=by
  obtain ⟨j,he⟩:q∈range (fun j:Fin s=>(((fun j:Fin s=>A.cross (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) j).γ,((fun j:Fin s=>completeAt M V κ Utop N Ret len leaf A (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) j).a)):= (List.mem_ofFn' _ _).1 hq
  exact ⟨j,he.symm⟩
theorem pairList_head:(pairList M V Utop κ Ret len leaf A n m hnt ℓ hℓ ix).head?=some (((fun j:Fin s=>A.cross (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) (⟨0,hs⟩ : Fin s)).γ,((fun j:Fin s=>completeAt M V κ Utop N Ret len leaf A (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) (⟨0,hs⟩ : Fin s)).a):=by
  unfold pairList
  cases s with
  | zero=>omega
  | succ s=>rw[List.ofFn_succ];rfl
theorem pairList_last:(pairList M V Utop κ Ret len leaf A n m hnt ℓ hℓ ix).getLast?=some (((fun j:Fin s=>A.cross (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) (⟨s-1,by omega⟩ : Fin s)).γ,((fun j:Fin s=>completeAt M V κ Utop N Ret len leaf A (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) (⟨s-1,by omega⟩ : Fin s)).a):=by
  unfold pairList
  cases s with
  | zero=>omega
  | succ s=>
    rw[List.ofFn_succ']
    have he:(⟨s+1-1,by omega⟩:Fin (s+1))=Fin.last s:=Fin.ext (by simp)
    rw[he]
    simp

include hMatch hCount hL hR hStart hFinish hDis hOld hNew hMap hConc hFixed hEnd hMaps in
theorem actual_completed_block_fill:
    ∃c:C(I₀,ℂ),Conc (newCore ((A.level (n+m) hnt)).E (range (olderAt P n m))) (List.ofFn fun j:Fin s=>((fun j:Fin s=>completeAt M V κ Utop N Ret len leaf A (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) j).a) c∧
      Hom (fineCore ((A.level n (show n≤N from (Nat.le_add_right n m).trans hnt))).E) c ((completeAt M V κ Utop N Ret len leaf A n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt)).a:=by
  have hEE:∀k≤(n+m),∀j,(P.P k).E j=disk ((chosenE M V Utop κ Ret len leaf A) k) j:=fun k hk=>chosenE_core M V Utop κ Ret len leaf A k (hk.trans hnt)
  have hBB:∀k≤(n+m),∀j,1<(chosenB M V Utop κ Ret len leaf A) k j:=fun k hk=>chosenB_pos M V Utop κ Ret len leaf A k (hk.trans hnt)
  have hDD:∀k≤(n+m),Pairwise (Disjoint on broad ((chosenE M V Utop κ Ret len leaf A) k) ((chosenB M V Utop κ Ret len leaf A) k)):=fun k hk=>chosenB_sep M V Utop κ Ret len leaf A k (hk.trans hnt)
  have e0:(chosenE M V Utop κ Ret len leaf A) n=((A.level n (show n≤N from (Nat.le_add_right n m).trans hnt))).E:=chosenE_eq M V Utop κ Ret len leaf A n (show n≤N from (Nat.le_add_right n m).trans hnt)
  have e1:(chosenE M V Utop κ Ret len leaf A) (n+m)=((A.level (n+m) hnt)).E:=chosenE_eq M V Utop κ Ret len leaf A (n+m) hnt
  have b1:(chosenB M V Utop κ Ret len leaf A) (n+m)=((A.crossLevel (n+m) hnt)).B:=chosenB_eq M V Utop κ Ret len leaf A (n+m) hnt
  let α:=alpha M V κ n (A.level n (show n≤N from (Nat.le_add_right n m).trans hnt)) (A.crossLevel n (show n≤N from (Nat.le_add_right n m).trans hnt)) (chooseShell M V κ Utop N Ret len leaf A n (show n≤N from (Nat.le_add_right n m).trans hnt)) (leaf ℓ) Utop (A.cross n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt) (completeAt M V κ Utop N Ret len leaf A n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt)
  have hα:=actual_canonical_coarse_proper M V κ n (A.level n (show n≤N from (Nat.le_add_right n m).trans hnt)) (A.crossLevel n (show n≤N from (Nat.le_add_right n m).trans hnt)) (chooseShell M V κ Utop N Ret len leaf A n (show n≤N from (Nat.le_add_right n m).trans hnt)) (leaf ℓ) Utop (A.cross n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt) (completeAt M V κ Utop N Ret len leaf A n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt) (fun j=>(((A.crossLevel n (show n≤N from (Nat.le_add_right n m).trans hnt))).disk_eq j).symm)
  let a₀ := (completeAt M V κ Utop N Ret len leaf A n
    (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt).a
  have hClassAux (E : Fin (P.P n).n → ℂ ≃ₜ ℂ)
      (hE : ∀ j, (P.P n).E j = disk E j)
      (hProper : Proper (⋃ j, disk E j) a₀)
      (he : E = (A.level n (show n≤N from (Nat.le_add_right n m).trans hnt)).E) :
      PHom (GeneralMultibrot.ActualPrimitiveDetouredTowerClass.inverseMap M n E hE ∘ α)
        (actualGap E a₀ hProper) := by
    subst E
    exact actual_canonical_coarse_class M V κ n (A.level n (show n≤N from (Nat.le_add_right n m).trans hnt)) (A.crossLevel n (show n≤N from (Nat.le_add_right n m).trans hnt)) (chooseShell M V κ Utop N Ret len leaf A n (show n≤N from (Nat.le_add_right n m).trans hnt)) (leaf ℓ) Utop (A.cross n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt) (completeAt M V κ Utop N Ret len leaf A n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt) (fun j=>(((A.crossLevel n (show n≤N from (Nat.le_add_right n m).trans hnt))).disk_eq j).symm)
  have hClass := hClassAux _ (hEE n (by omega)) (by
    rw [e0]
    exact (completeAt M V κ Utop N Ret len leaf A n
      (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt).raw.proper) e0
  have hTailL(z:J)(hz:(z:ℝ)≤1/3): (α z:ℂ)∈lev G L (n+m)∧
      M.k (n+m) (α z)∈broad ((chosenE M V Utop κ Ret len leaf A) (n+m)) ((chosenB M V Utop κ Ret len leaf A) (n+m)) ((M.e (n+m)).symm (olderAt Q n m (A.cross n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt).i)):=by
    rw[e1,b1];exact hL _ (((completeAt M V κ Utop N Ret len leaf A n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt)).tailL z hz)
  have hTailR(z:J)(hz:2/3≤(z:ℝ)): (α z:ℂ)∈lev G L (n+m)∧
      M.k (n+m) (α z)∈broad ((chosenE M V Utop κ Ret len leaf A) (n+m)) ((chosenB M V Utop κ Ret len leaf A) (n+m)) ((M.e (n+m)).symm (olderAt Q n m (A.cross n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt).j)):=by
    rw[e1,b1];exact hR _ (((completeAt M V κ Utop N Ret len leaf A n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt)).tailR z hz)
  have hM:∀q∈(pairList M V Utop κ Ret len leaf A n m hnt ℓ hℓ ix),∀u,q.1 u∈lev G L (n+m):=by
    intro q hq u;obtain ⟨j,rfl⟩:=pairList_mem M V Utop κ Ret len leaf A n m hnt ℓ hℓ ix q hq
    exact hMaps j u
  have hN:∀q∈(pairList M V Utop κ Ret len leaf A n m hnt ℓ hℓ ix),(q.1 0∈Closed C→q.1 0∈Boundary C)∧(q.1 1∈Closed C→q.1 1∈Boundary C):=by
    intro q hq;obtain ⟨j,rfl⟩:=pairList_mem M V Utop κ Ret len leaf A n m hnt ℓ hℓ ix q hq
    exact hEnd j
  have hEq:∀q∈(pairList M V Utop κ Ret len leaf A n m hnt ℓ hℓ ix),∀u:I₀,q.2 (GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery.clos
      (GeneralMultibrot.ActualPrimitiveAttachedClassRecovery.middleAt u))=M.k (n+m) (q.1 u):=by
    intro q hq u;obtain ⟨j,rfl⟩:=pairList_mem M V Utop κ Ret len leaf A n m hnt ℓ hℓ ix q hq
    simpa only[Nat.zero_add] using ((fun j:Fin s=>completeAt M V κ Utop N Ret len leaf A (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) j).middle u
  have hPr:∀q∈(pairList M V Utop κ Ret len leaf A n m hnt ℓ hℓ ix),Proper (fineCore ((chosenE M V Utop κ Ret len leaf A) (n+m))) q.2:=by
    intro q hq;obtain ⟨j,rfl⟩:=pairList_mem M V Utop κ Ret len leaf A n m hnt ℓ hℓ ix q hq
    rw[e1];exact ((fun j:Fin s=>completeAt M V κ Utop N Ret len leaf A (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) j).raw.proper
  have hEnds:∀q∈(pairList M V Utop κ Ret len leaf A n m hnt ℓ hℓ ix),(∀u:I₀,(u:ℝ)≤1/3→q.2 u∈allBroad ((chosenE M V Utop κ Ret len leaf A) (n+m)) ((chosenB M V Utop κ Ret len leaf A) (n+m)))∧
      (∀u:I₀,2/3≤(u:ℝ)→q.2 u∈allBroad ((chosenE M V Utop κ Ret len leaf A) (n+m)) ((chosenB M V Utop κ Ret len leaf A) (n+m))):=by
    intro q hq;obtain ⟨j,rfl⟩:=pairList_mem M V Utop κ Ret len leaf A n m hnt ℓ hℓ ix q hq
    rw[e1,b1];exact pair_ends M V κ (n+m) (A.level (n+m) hnt) (A.crossLevel (n+m) hnt) (chooseShell M V κ Utop N Ret len leaf A (n+m) hnt) (leaf ℓ) Utop ((fun j:Fin s=>A.cross (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) j) ((fun j:Fin s=>completeAt M V κ Utop N Ret len leaf A (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) j)
  have hC:Conc (Closed C) ((pairList M V Utop κ Ret len leaf A n m hnt ℓ hℓ ix).map Prod.fst) cRaw:=by
    rw[pairList,←List.ofFn_comp'];exact hConc
  have hHead:=pairList_head M V Utop κ Ret len leaf A n m hnt ℓ hℓ hs ix
  have hLast:=pairList_last M V Utop κ Ret len leaf A n m hnt ℓ hℓ i hs ix
  have hs0:((fun j:Fin s=>completeAt M V κ Utop N Ret len leaf A (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) (⟨0,hs⟩ : Fin s)).a 0∈disk ((chosenE M V Utop κ Ret len leaf A) (n+m)) (oldLabel M (n+m) (olderAt Q n m (A.cross n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt).i)):=by
    rw[e1,←hStart];exact pair_start M V κ (n+m) (A.level (n+m) hnt) (A.crossLevel (n+m) hnt) (chooseShell M V κ Utop N Ret len leaf A (n+m) hnt) (leaf ℓ) Utop ((fun j:Fin s=>A.cross (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) (⟨0,hs⟩ : Fin s)) ((fun j:Fin s=>completeAt M V κ Utop N Ret len leaf A (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) (⟨0,hs⟩ : Fin s))
  have hs1:((fun j:Fin s=>completeAt M V κ Utop N Ret len leaf A (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) (⟨s-1,by omega⟩ : Fin s)).a 1∈disk ((chosenE M V Utop κ Ret len leaf A) (n+m)) (oldLabel M (n+m) (olderAt Q n m (A.cross n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt).j)):=by
    rw[e1,←hFinish];exact pair_finish M V κ (n+m) (A.level (n+m) hnt) (A.crossLevel (n+m) hnt) (chooseShell M V κ Utop N Ret len leaf A (n+m) hnt) (leaf ℓ) Utop ((fun j:Fin s=>A.cross (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) (⟨s-1,by omega⟩ : Fin s)) ((fun j:Fin s=>completeAt M V κ Utop N Ret len leaf A (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) (⟨s-1,by omega⟩ : Fin s))
  have hb0:∀u:I₀,(u:ℝ)≤1/3→((fun j:Fin s=>completeAt M V κ Utop N Ret len leaf A (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) (⟨0,hs⟩ : Fin s)).a u∈broad ((chosenE M V Utop κ Ret len leaf A) (n+m)) ((chosenB M V Utop κ Ret len leaf A) (n+m)) (oldLabel M (n+m) (olderAt Q n m (A.cross n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt).i)):=by
    rw[e1,b1,←hStart];exact ((fun j:Fin s=>completeAt M V κ Utop N Ret len leaf A (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) (⟨0,hs⟩ : Fin s)).stubL
  have hb1:∀u:I₀,2/3≤(u:ℝ)→((fun j:Fin s=>completeAt M V κ Utop N Ret len leaf A (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) (⟨s-1,by omega⟩ : Fin s)).a u∈broad ((chosenE M V Utop κ Ret len leaf A) (n+m)) ((chosenB M V Utop κ Ret len leaf A) (n+m)) (oldLabel M (n+m) (olderAt Q n m (A.cross n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt).j)):=by
    rw[e1,b1,←hFinish];exact ((fun j:Fin s=>completeAt M V κ Utop N Ret len leaf A (n+m) hnt ℓ hℓ (ix j).val (ix j).isLt) (⟨s-1,by omega⟩ : Fin s)).stubR
  have hp:Proper (⋃j,disk ((chosenE M V Utop κ Ret len leaf A) n) j) ((completeAt M V κ Utop N Ret len leaf A n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt)).a:=by rw[e0];exact ((completeAt M V κ Utop N Ret len leaf A n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt)).raw.proper
  have hp0:‖((chosenE M V Utop κ Ret len leaf A) n (oldLabel M n (A.cross n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt).i)).symm (((completeAt M V κ Utop N Ret len leaf A n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt)).a 0)‖=1:=by
    rw[e0];exact pair_start_norm M V κ n (A.level n (show n≤N from (Nat.le_add_right n m).trans hnt)) (A.crossLevel n (show n≤N from (Nat.le_add_right n m).trans hnt)) (chooseShell M V κ Utop N Ret len leaf A n (show n≤N from (Nat.le_add_right n m).trans hnt)) (leaf ℓ) Utop (A.cross n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt) (completeAt M V κ Utop N Ret len leaf A n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt)
  have hp1:‖((chosenE M V Utop κ Ret len leaf A) n (oldLabel M n (A.cross n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt).j)).symm (((completeAt M V κ Utop N Ret len leaf A n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt)).a 1)‖=1:=by
    rw[e0];exact pair_finish_norm M V κ n (A.level n (show n≤N from (Nat.le_add_right n m).trans hnt)) (A.crossLevel n (show n≤N from (Nat.le_add_right n m).trans hnt)) (chooseShell M V κ Utop N Ret len leaf A n (show n≤N from (Nat.le_add_right n m).trans hnt)) (leaf ℓ) Utop (A.cross n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt) (completeAt M V κ Utop N Ret len leaf A n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt)
  have hMap':M.k (n+m) ''Boundary C⊆newBroad ((chosenE M V Utop κ Ret len leaf A) (n+m)) ((chosenB M V Utop κ Ret len leaf A) (n+m)) (range (olderAt P n m)):=by rw[e1,b1];exact hMap
  obtain ⟨c,hc,hh⟩:=actual_whole_physical_fill_step T M hMatch n m (fun k hk=>hCount (n+k) (by omega))
    (chosenE M V Utop κ Ret len leaf A) hEE (chosenB M V Utop κ Ret len leaf A) hBB hDD (A.cross n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt).i (A.cross n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt).j ((completeAt M V κ Utop N Ret len leaf A n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt)).a hp hp0 hp1 α hα hClass ((A.cross n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt)).γ
    (actual_canonical_coarse_middle M V κ n (A.level n (show n≤N from (Nat.le_add_right n m).trans hnt)) (A.crossLevel n (show n≤N from (Nat.le_add_right n m).trans hnt)) (chooseShell M V κ Utop N Ret len leaf A n (show n≤N from (Nat.le_add_right n m).trans hnt)) (leaf ℓ) Utop (A.cross n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt) (completeAt M V κ Utop N Ret len leaf A n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt))
    (fun z hz=>hz.elim (fun h=>(hTailL z h).1) (fun h=>(hTailR z h).1))
    (actual_canonical_coarse_near_left M V κ n (A.level n (show n≤N from (Nat.le_add_right n m).trans hnt)) (A.crossLevel n (show n≤N from (Nat.le_add_right n m).trans hnt)) (chooseShell M V κ Utop N Ret len leaf A n (show n≤N from (Nat.le_add_right n m).trans hnt)) (leaf ℓ) Utop (A.cross n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt) (completeAt M V κ Utop N Ret len leaf A n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt))
    (actual_canonical_coarse_near_right M V κ n (A.level n (show n≤N from (Nat.le_add_right n m).trans hnt)) (A.crossLevel n (show n≤N from (Nat.le_add_right n m).trans hnt)) (chooseShell M V κ Utop N Ret len leaf A n (show n≤N from (Nat.le_add_right n m).trans hnt)) (leaf ℓ) Utop (A.cross n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt) (completeAt M V κ Utop N Ret len leaf A n (show n≤N from (Nat.le_add_right n m).trans hnt) ℓ hℓ i.val i.isLt))
    (fun z hz=>(hTailL z hz).2) (fun z hz=>(hTailR z hz).2)
    C hDis hOld hNew hMap' (pairList M V Utop κ Ret len leaf A n m hnt ℓ hℓ ix) cRaw hC hFixed hN hM hEq hPr hEnds hHead hLast hs0 hs1 hb0 hb1
  rw[e1,pairList,←List.ofFn_comp'] at hc
  rw[e0] at hh
  exact ⟨c,hc,hh⟩
end GeneralMultibrot.ActualPrimitiveCompletedBlockFill

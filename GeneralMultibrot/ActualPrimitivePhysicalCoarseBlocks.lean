/- Genuine ordered coarsening of the same certified physical retained
leaf. A chosen union of older fine disks is not re-hit between the
actual end contacts of one block of retained edges. The raw skipped
intervals come from the literal CertifiedWalk, not a chosen surrogate
path. This provides the exact physical interval on which the coarser
class's metric must be tested. -/
module
public import GeneralMultibrot.ActualPrimitiveRetainedPrefixRegular
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.RouteOrder GeneralMultibrot.RouteArcCount
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.ActualPrimitivePhysicalGapPaths
open GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk GeneralMultibrot.ActualPrimitiveCertifiedPhysicalWalk
open GeneralMultibrot.ActualPrimitiveRetainedPrefixRegular
namespace GeneralMultibrot.ActualPrimitivePhysicalCoarseBlocks
set_option Elab.async false
set_option maxHeartbeats 3800000
local notation "U01"=>unitInterval
variable {q:ℕ}{U:Set ℂ}{K:Fin q→Set ℂ}{A:Arch ℂ (Option (Fin q))}
variable (hA:∀e,A.isle e=endBoundary U K e)
variable {Prim:Set (Fin q)}{g:ℝ→ℂ}{e:Fin q}
variable (C:CertifiedWalk A (U:=U) (K:=K) Prim g e)
variable (Old:Set (Fin q))

def coarseDomain(U:Set ℂ)(K:Fin q→Set ℂ)(Old:Set (Fin q)):Set ℂ:=
  U\⋃i∈Old,K i

lemma fine_subset_coarse:physicalDomain U K⊆coarseDomain U K Old:=by
  rintro z ⟨hzU,hzK⟩
  refine ⟨hzU,?_⟩
  rintro h
  obtain ⟨i,hi⟩:=mem_iUnion.1 h
  obtain ⟨_,hiK⟩:=mem_iUnion.1 hi
  exact hzK (mem_iUnion.2 ⟨i,hiK⟩)

lemma young_inside_coarse (hSub:∀i,K i⊆U)(hDis:Pairwise (Disjoint on K))
    {i:Fin q}(hi:i∉Old):K i⊆coarseDomain U K Old:=by
  intro z hz
  refine ⟨hSub i hz,?_⟩
  rintro hh
  obtain ⟨l,hl⟩:=mem_iUnion.1 hh
  obtain ⟨hlO,hlK⟩:=mem_iUnion.1 hl
  have hNe:i≠l:=fun he=>hi (he.symm▸hlO)
  exact disjoint_left.1 (hDis hNe) hz hlK

/-- Every raw label strictly after the start of one retained edge and
before or at the start of the final edge in its chosen block is a true
intermediate retained source label. The skipped raw labels cannot create
an extra older visit. -/
theorem raw_intermediate_young (j k:Fin C.W.n)
    (hYoung:∀l:Fin C.W.n,j<l→l≤k→C.W.src l∉Old)
    (v:ℕ)(hLo:(C.ix j:ℕ)<v)(hHi:v≤(C.ix k:ℕ)):
    ∃i:Fin q,C.label v=some i∧i∉Old:=by
  induction v with
  | zero=>omega
  | succ v ih=>
    have hLo':(C.ix j:ℕ)≤v:=by omega
    have hHi':v<(C.ix k:ℕ):=by omega
    let a:Fin C.N:=⟨v,hHi'.trans (C.ix k).isLt⟩
    have hLast:k≤lastIdx C:=by change k.val≤C.W.n-1;have:=k.isLt;omega
    have hStop:(C.ix k:ℕ)≤(rawStop C:ℕ):=C.ixMono.monotone hLast
    by_cases hSel:a∈range C.ix
    · obtain ⟨l,hl⟩:=hSel
      have hLe:j≤l:=C.ixMono.le_iff_le.1 (by change (C.ix j:ℕ)≤(C.ix l:ℕ);rw [hl];exact hLo')
      have hLt:l<k:=C.ixMono.lt_iff_lt.1 (by rw [hl];exact hHi')
      let m:Fin C.W.n:=⟨l.val+1,by change l.val<k.val at hLt;have:=k.isLt;omega⟩
      have hm₁:j<m:=by change j.val<l.val+1;exact Nat.lt_succ_of_le hLe
      have hm₂:m≤k:=by change l.val+1≤k.val;exact Nat.succ_le_of_lt hLt
      have he:=C.tgt l
      rw [hl] at he
      exact ⟨C.W.src m,he.trans (C.W.chain l m rfl),hYoung m hm₁ hm₂⟩
    · have hStrict:(C.ix j:ℕ)<v:=by
        refine lt_of_le_of_ne hLo' ?_
        intro he
        exact hSel ⟨j,Fin.ext he⟩
      obtain ⟨i,hi,hY⟩:=ih hStrict hHi'.le
      have hs:=C.skipped a (hHi'.trans_le hStop) hSel
      exact ⟨i,hs.1.symm.trans hi,hY⟩

include hA in
/-- Same true physical leaf, one coarsened block. All interior times
avoid every older marked disk. They may pass through precisely the
newly filled holes. -/
theorem actual_coarse_block_inside (hSub:∀i,K i⊆U)(hDis:Pairwise (Disjoint on K))
    (j k:Fin C.W.n)(hjk:j≤k)
    (hYoung:∀l:Fin C.W.n,j<l→l≤k→C.W.src l∉Old)
    {x:ℝ}(hx:x∈Ioo (C.W.left j) (C.W.right k)):
    g x∈coarseDomain U K Old:=by
  let a:ℕ:=(C.ix j:ℕ)
  let b:ℕ:=(C.ix k:ℕ)
  have hab:a≤b:=C.ixMono.monotone hjk
  have hax:C.t a<x:=by rw [←C.left j];exact hx.1
  have hxb:x<C.t (b+1):=by rw [←C.right k];exact hx.2
  obtain ⟨i,hi,hI⟩:=consecutive_height_cover C.t C.ordered (C.ix k).isLt
    ⟨(C.ordered.monotoneOn (show 0≤C.N by omega) (C.ix j).isLt.le (Nat.zero_le a)).trans hax.le,hxb.le⟩
  have hai:a ≤ i:=by
    by_contra! hn
    have hE:C.t (i+1)≤C.t a:=C.ordered.monotoneOn (by change i+1≤C.N;have: b<C.N:=(C.ix k).isLt;omega)
      (C.ix j).isLt.le (by omega)
    exact not_lt_of_ge (hI.2.trans hE) hax
  have hN:i<C.N:=hi.trans_lt (C.ix k).isLt
  have hContact(v:ℕ)(hv:a<v)(hvb:v≤b):g (C.t v)∈coarseDomain U K Old:=by
    obtain ⟨l,hl,hY⟩:=raw_intermediate_young C Old j k hYoung v hv hvb
    have hAt:=C.contact v (hvb.trans (C.ix k).isLt.le)
    rw [hl,hA] at hAt
    exact young_inside_coarse Old hSub hDis hY hAt
  rcases eq_or_lt_of_le hI.1 with h0|h0
  · have har:a < i:=lt_of_le_of_ne hai (fun he=>not_lt_of_ge (by rw [he];exact h0.symm.le) hax)
    rw [←h0];exact hContact i har hi
  · rcases eq_or_lt_of_le hI.2 with h1|h1
    · have hib:i+1≤b:=by
        by_contra! hh
        have he:i=b:=by omega
        rw [he] at h1
        exact not_lt_of_ge h1.ge hxb
      rw [h1];exact hContact (i+1) (Nat.lt_succ_of_le hai) hib
    · let r:Fin C.N:=⟨i,hN⟩
      have hlt:C.t i<C.t (i+1):=C.ordered hN.le hN (by omega)
      by_cases hSel:r∈range C.ix
      · obtain ⟨l,hl⟩:=hSel
        have hLeft:=C.left l
        have hRight:=C.right l
        rw [hl] at hLeft hRight
        have hMem:x∈Ioo (C.W.left l) (C.W.right l):=by rw [hLeft,hRight];exact ⟨h0,h1⟩
        exact fine_subset_coarse Old (actual_completed_gap_open_interval (C.W.bounds l).2.1
          (C.W.seg l).γ (C.W.seg l).eq (C.W.seg l).inner hMem)
      · have hi':i<b:=lt_of_le_of_ne hi (fun he=>hSel ⟨k,Fin.ext he.symm⟩)
        have hai':a < i:=lt_of_le_of_ne hai (fun he=>hSel ⟨j,Fin.ext he⟩)
        have hStop:b≤(rawStop C:ℕ):=C.ixMono.monotone (show k≤lastIdx C from by change k.val≤C.W.n-1;have:=k.isLt;omega)
        obtain ⟨_,hSkip⟩:=C.skipped r (hi'.trans_le hStop) hSel
        rcases hSkip with hIn|⟨γ,hEq,hInner,_,_,_,_⟩
        · obtain ⟨l,hl,hY⟩:=raw_intermediate_young C Old j k hYoung i hai' hi
          have hAt:=hIn ⟨h0.le,h1.le⟩
          rw [hl,hA] at hAt
          exact young_inside_coarse Old hSub hDis hY hAt
        · exact fine_subset_coarse Old (actual_completed_gap_open_interval hlt γ hEq hInner ⟨h0,h1⟩)

include hA in
/-- An actual coarsened complete horizontal path, with its original
physical height interval and properness (not merely the samples).
Nontriviality is not presumed: a later class test can discard it if it
is a trivial loop in this older surface. -/
theorem actual_coarse_block_path (hSub:∀i,K i⊆U)(hDis:Pairwise (Disjoint on K))
    (hg:ContinuousOn g (Ioo (0:ℝ) 1))
    (j k:Fin C.W.n)(hjk:j≤k)
    (hYoung:∀l:Fin C.W.n,j<l→l≤k→C.W.src l∉Old)
    (hj:C.W.src j∈Old){i:Fin q}(hi:i∈Old)(hk:C.W.tgt k=some i):
    ∃γ:C(U01,ℂ), (∀t:U01,γ t=g (C.W.left j+(t:ℝ)*(C.W.right k-C.W.left j)))∧
      γ 0∈K (C.W.src j)∧γ 1∈K i∧
      ∃hγ:∀t:U01,t≠0→t≠1→γ t∈coarseDomain U K Old,
        IsProperMap (gapPath γ hγ):=by
  have hlr:C.W.left j<C.W.right k:=by
    rcases lt_or_eq_of_le hjk with h|rfl
    · exact (C.W.bounds j).2.1.trans_le ((C.W.order j k h).trans (C.W.bounds k).2.1.le)
    · exact (C.W.bounds j).2.1
  let v:U01→ℝ:=fun t=>C.W.left j+(t:ℝ)*(C.W.right k-C.W.left j)
  have hv:Continuous v:=by dsimp [v];fun_prop
  have hvB(t:U01):v t∈Icc (C.W.left j) (C.W.right k):=by
    dsimp [v];constructor <;> nlinarith [mul_nonneg t.2.1 (sub_nonneg.2 hlr.le),mul_nonneg (sub_nonneg.2 t.2.2) (sub_nonneg.2 hlr.le)]
  have hvI(t:U01):v t∈Ioo (0:ℝ) 1:=⟨(C.W.bounds j).1.trans_le (hvB t).1,(hvB t).2.trans_lt (C.W.bounds k).2.2⟩
  let γ:C(U01,ℂ):=⟨g∘v,hg.comp_continuous hv hvI⟩
  have hEq:∀t:U01,γ t=g (C.W.left j+(t:ℝ)*(C.W.right k-C.W.left j)):=fun _=>rfl
  have h0:γ 0∈K (C.W.src j):=by
    rw [hEq,show (0:U01).val=0 from rfl,zero_mul,add_zero]
    have hh:((C.W.seg j).γ) 0=g (C.W.left j):=by rw [(C.W.seg j).eq];simp
    rw [←hh];exact (C.W.seg j).start
  have h1:γ 1∈K i:=by
    rw [hEq,show (1:U01).val=1 from rfl,one_mul,add_sub_cancel]
    have hh:((C.W.seg k).γ) 1=g (C.W.right k):=by rw [(C.W.seg k).eq];simp
    rw [←hh]
    have hEnd:((C.W.seg k).γ) 1∈endBoundary U K (some i):=hk▸(C.W.seg k).finish
    exact hEnd
  have hγ(t:U01)(ht0:t≠0)(ht1:t≠1):γ t∈coarseDomain U K Old:=by
    apply actual_coarse_block_inside hA C Old hSub hDis j k hjk hYoung
    have ht0':0<(t:ℝ):=lt_of_le_of_ne t.2.1 (fun h=>ht0 (Subtype.ext h.symm))
    have ht1':(t:ℝ)<1:=lt_of_le_of_ne t.2.2 (fun h=>ht1 (Subtype.ext h))
    constructor <;> dsimp only [γ,ContinuousMap.coe_mk,Function.comp_apply,v] <;>
      nlinarith [mul_pos ht0' (sub_pos.2 hlr),mul_pos (sub_pos.2 ht1') (sub_pos.2 hlr)]
  have h0':γ 0∉coarseDomain U K Old:=fun hh=>hh.2 (mem_iUnion.2 ⟨_,mem_iUnion.2 ⟨hj,h0⟩⟩)
  have h1':γ 1∉coarseDomain U K Old:=fun hh=>hh.2 (mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨hi,h1⟩⟩)
  exact ⟨γ,hEq,h0,h1,hγ,actual_complete_gap_proper γ hγ h0' h1'⟩

end GeneralMultibrot.ActualPrimitivePhysicalCoarseBlocks

#check GeneralMultibrot.ActualPrimitivePhysicalCoarseBlocks.actual_coarse_block_path
#print axioms GeneralMultibrot.ActualPrimitivePhysicalCoarseBlocks.actual_coarse_block_path

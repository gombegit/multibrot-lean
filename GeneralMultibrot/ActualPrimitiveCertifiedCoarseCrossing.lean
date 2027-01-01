/- Source-only literal physical coarser crossing from the actual
CertifiedWalk. The original raw times and same positive top contours
are not recomputed using a different compact representative. Every
coarse block, including peripheral ones, is produced before pruning. -/
module
public import GeneralMultibrot.ActualPrimitiveAllRawBlocks
public import GeneralMultibrot.ActualPrimitiveAllCrossingsFamily
public import GeneralMultibrot.ActualPrimitiveLiteralPositiveContours
public import GeneralMultibrot.ActualPrimitiveCompactEndpointFrontier
@[expose] public section
noncomputable section
open Set Function Topology Metric
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveRegisteredProject GeneralMultibrot.ActualPrimitiveRegisteredMetric
open GeneralMultibrot.ActualPrimitiveRetainedMetricFamily
open GeneralMultibrot.ActualPrimitiveRetainedCrossingFamily (CrossingLevel)
open GeneralMultibrot.ActualPrimitiveAllCrossingsFamily
open GeneralMultibrot.ActualPrimitiveRawSameCompact
open GeneralMultibrot.ActualPrimitivePhysicalCoarseBlocks
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.ActualPrimitiveRetainedPrefixRegular
open GeneralMultibrot.ActualPrimitiveCertifiedPhysicalWalk
open GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk
open GeneralMultibrot.ActualPrimitiveOlderBlockIndices
open GeneralMultibrot.ActualPrimitiveAllRawBlocks
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery (I₀ J)
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
namespace GeneralMultibrot.ActualPrimitiveCertifiedCoarseCrossing
set_option maxHeartbeats 6500000
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (M:MarkedParts F G K L P Q)(V:Set ℂ)(κ:ℝ)(t:ℕ)
variable (C:LevelGeometry (P:=P) (Q:=Q) V κ t)(D:CrossingLevel M V κ t C)
variable {q:ℕ}{Utop:Set ℂ}{KT:Fin q→Set ℂ}
variable {Ar:GeneralMultibrot.RouteOrder.Arch ℂ (Option (Fin q))}
variable {Prim:Set (Fin q)}{g:ℝ→ℂ}{e:Fin q}
variable (Wk:CertifiedWalk Ar (U:=Utop) (K:=KT) Prim g e)
variable (v:Fin q)(Old:Set (Fin q))
variable (hA:∀j,Ar.isle j=endBoundary Utop KT j)
variable (hSub:∀i,KT i⊆Utop)(hDis:Pairwise (Disjoint on KT))
variable (hU:Utop⊆(G^[t])⁻¹'V)(hg:ContinuousOn g (Ioo (0:ℝ) 1))
variable (hInj:InjOn g (Ioo (0:ℝ) 1))
variable (h0:Wk.W.src ⟨0,Wk.W.pos⟩∈Old)(hV:v∈Old)
variable (hEnd:Wk.W.tgt (lastIdx Wk)=some v)
variable (lab:↥Old≃Fin (Q.P t).n)
variable (hLab:∀i:↥Old,KT i.val=closure (D.W (lab i)))
local notation "Vr"=>older Wk v Old
local notation "lidx"=>first Vr Wk.W.pos (older_zero Wk v Old h0) (older_last Wk v Old hV)
local notation "ridx"=>last Vr Wk.W.pos (older_zero Wk v Old h0) (older_last Wk v Old hV)
include hLab in
theorem actual_coarse_union:
    (⋃j∈Old,KT j)=⋃i,closure (D.W i):=by
  ext z
  constructor
  · intro hz;obtain ⟨j,hj⟩:=mem_iUnion.1 hz;obtain ⟨hj,hz⟩:=mem_iUnion.1 hj
    exact mem_iUnion.2 ⟨lab ⟨j,hj⟩,hLab ⟨j,hj⟩ ▸ hz⟩
  · intro hz;obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    let j:=lab.symm i
    refine mem_iUnion.2 ⟨j.val,mem_iUnion.2 ⟨j.property,?_⟩⟩
    rw[hLab,lab.apply_symm_apply];exact hi
theorem actual_positive_frontier_eq(i:Fin (Q.P t).n):
    frontier (closure (D.W i))=frontier (D.W i):=by
  let E := (D.trim.C.D i).β
  have h1 : closure (D.W i)=E '' closedBall 0 1 := (D.trim.C.D i).closed_disk
  have h2 : D.W i=E '' ball 0 1 := (D.trim.C.D i).disk
  calc
    frontier (closure (D.W i)) = frontier (E '' closedBall 0 1) := congrArg frontier h1
    _ = E '' frontier (closedBall 0 1) := (E.image_frontier _).symm
    _ = E '' frontier (ball 0 1) := by rw [frontier_closedBall _ one_ne_zero,frontier_ball _ one_ne_zero]
    _ = frontier (E '' ball 0 1) := E.image_frontier _
    _ = frontier (D.W i) := congrArg frontier h2.symm
include hA hSub hDis hU hg hInj hEnd hLab in
theorem actual_certified_coarse_crossing(j:Fin (count Vr)):
    ∃X:AnyCrossing M V κ t C D g Utop,
      X.time.l=Wk.W.left (lidx j)∧X.time.r=Wk.W.right (ridx j)∧
      KT (Wk.W.src (lidx j))=closure (D.W X.i)∧
      KT (vertex Wk v (ridx j).succ)=closure (D.W X.j):=by
  let a:=lidx j
  let b:=ridx j
  have hab:a≤b:=first_last Vr Wk.W.pos (older_zero Wk v Old h0) (older_last Wk v Old hV) j
  have hY:∀l:Fin Wk.W.n,a<l→l≤b→Wk.W.src l∉Old:=by
    intro l hLa hLb hL
    have hNo:=internal_young Vr Wk.W.pos (older_zero Wk v Old h0) (older_last Wk v Old hV) j l hLa hLb
    apply hNo
    change vertex Wk v l.castSucc∈Old
    rwa [vertex_castSucc]
  have hS:Wk.W.src a∈Old:=by
    have hh:=first_old Vr Wk.W.pos (older_zero Wk v Old h0) (older_last Wk v Old hV) j
    change vertex Wk v a.castSucc∈Old at hh
    rwa [vertex_castSucc] at hh
  have hF:vertex Wk v b.succ∈Old:=last_old Vr Wk.W.pos (older_zero Wk v Old h0) (older_last Wk v Old hV) j
  have hT:Wk.W.tgt b=some (vertex Wk v b.succ):=vertex_succ Wk v hEnd b
  obtain ⟨γ,hEq,hS₀,hF₁,hInt,hPr⟩:=actual_coarse_block_path hA Wk Old hSub hDis hg a b hab hY hS hF hT
  let i:=lab ⟨Wk.W.src a,hS⟩
  let k:=lab ⟨vertex Wk v b.succ,hF⟩
  have hEi:KT (Wk.W.src a)=closure (D.W i):=hLab ⟨Wk.W.src a,hS⟩
  have hEk:KT (vertex Wk v b.succ)=closure (D.W k):=hLab ⟨vertex Wk v b.succ,hF⟩
  have hD:Disjoint (coarseDomain Utop KT Old) (⋃j∈Old,KT j):=
    disjoint_left.2 (fun _ hz h=>hz.2 h)
  have hDa:Disjoint (coarseDomain Utop KT Old) (KT (Wk.W.src a)):=
    hD.mono_right (show KT (Wk.W.src a) ⊆ ⋃j∈Old, KT j from fun z hz=>mem_iUnion.2 ⟨Wk.W.src a,mem_iUnion.2 ⟨hS,hz⟩⟩)
  have hDb:Disjoint (coarseDomain Utop KT Old) (KT (vertex Wk v b.succ)):=
    hD.mono_right (show KT (vertex Wk v b.succ) ⊆ ⋃j∈Old, KT j from fun z hz=>mem_iUnion.2 ⟨vertex Wk v b.succ,mem_iUnion.2 ⟨hF,hz⟩⟩)
  have hC₀:γ 0∈frontier (D.W i):=by
    rw[←actual_positive_frontier_eq M V κ t C D i,←hEi]
    exact completed_start_frontier (hEi.symm ▸ isClosed_closure) hDa hS₀ hInt
  have hC₁:γ 1∈frontier (D.W k):=by
    rw[←actual_positive_frontier_eq M V κ t C D k,←hEk]
    exact completed_finish_frontier (hEk.symm ▸ isClosed_closure) hDb hF₁ hInt
  have hRange:range γ⊆Utop:=by
    rintro z ⟨u,rfl⟩
    by_cases h:u=0
    · rw[h];exact hSub _ hS₀
    by_cases h':u=1
    · rw[h'];exact hSub _ hF₁
    exact (hInt u h h').1
  have hMiddle:∀u:I₀,u≠0→u≠1→∀j,γ u∉closure (D.W j):=by
    intro u hu hv j hj'
    apply (hInt u hu hv).2
    rw[actual_coarse_union M V κ t C D Old lab hLab]
    exact mem_iUnion.2 ⟨j,hj'⟩
  have hThin:Proper D.trim.F.thinᶜ γ:=by
    rw[D.trim.thin_eq]
    exact ⟨fun hz=>hz.2 (mem_iUnion.2 ⟨i,hEi ▸ hS₀⟩),fun hz=>hz.2 (mem_iUnion.2 ⟨k,hEk ▸ hF₁⟩),fun u hu hv hn=>hn
      ⟨hU (hRange (mem_range_self u)),by intro h;obtain ⟨j,hj⟩:=mem_iUnion.1 h;exact hMiddle u hu hv j hj⟩⟩
  have hBounds:0<Wk.W.left a∧Wk.W.left a<Wk.W.right b∧Wk.W.right b<1:=by
    refine ⟨(Wk.W.bounds a).1,?_,(Wk.W.bounds b).2.2⟩
    rcases hab.lt_or_eq with h|h
    · exact (Wk.W.bounds a).2.1.trans_le ((Wk.W.order a b h).trans (Wk.W.bounds b).2.1.le)
    · rw[h];exact (Wk.W.bounds b).2.1
  have hTimes(u:I₀):Wk.W.left a+(u:ℝ)*(Wk.W.right b-Wk.W.left a)∈Ioo (0:ℝ) 1:=by
    constructor
    · exact hBounds.1.trans_le (le_add_of_nonneg_right (mul_nonneg u.property.1 (sub_pos.2 hBounds.2.1).le))
    · have h:=mul_le_mul_of_nonneg_right u.property.2 (sub_pos.2 hBounds.2.1).le
      linarith
  have hI:Injective γ:=by
    intro x y he
    rw[hEq,hEq] at he
    have h:=hInj (hTimes x) (hTimes y) he
    apply Subtype.ext
    exact mul_right_cancel₀ (sub_ne_zero.2 hBounds.2.1.ne') (add_left_cancel h)
  let Time:TimeCell γ g Utop:=⟨Wk.W.left a,Wk.W.right b,hBounds.1,hBounds.2.1,hBounds.2.2,hEq,hRange⟩
  exact ⟨⟨i,k,γ,hC₀,hC₁,hRange.trans hU,hMiddle,hI,hThin,Time⟩,rfl,rfl,hEi,hEk⟩
end GeneralMultibrot.ActualPrimitiveCertifiedCoarseCrossing

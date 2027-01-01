/- Construct the literal total retained RawFamily from actual ordered
positive-contour crossings. At every original level one fixed genuine
trim frame and its actual prior-center-buffer shells are chosen once.
Each retained compact path, raw canonical attachment, time interval,
nontrivial proper class, exact middle and endpoint stubs are produced
together. Values outside retained valid indices are irrelevant here;
the eventual PhysicalSegments wrapper may copy one retained family
there (or treat empty retained mass separately). -/
module
public import GeneralMultibrot.ActualPrimitiveRetainedCrossingFamily
public import GeneralMultibrot.ActualPrimitiveAnyCrossingFactory
public import GeneralMultibrot.ActualPrimitiveRawFamilyFromCrossings
public import GeneralMultibrot.ActualPrimitiveConcPruneTrivial
@[expose] public section
noncomputable section
open Set Function Topology Metric Filter
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveRegisteredProject GeneralMultibrot.ActualPrimitiveRegisteredMetric
open GeneralMultibrot.ActualPrimitiveJointRetainedRegistry GeneralMultibrot.ActualPrimitiveRetainedMetricFamily
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (disk broad ext)
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery (J I₀)
open GeneralMultibrot.ActualPrimitivePhysicalTrimFrame
open GeneralMultibrot.ActualPrimitiveArbitraryRawAttachment (gapThin)
open GeneralMultibrot.ActualPrimitiveMetricLevelFromTrim GeneralMultibrot.ActualPrimitiveLiteralTrimMetric
open GeneralMultibrot.ActualPrimitiveRawCellFromCrossingFull
open GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (middleAt)
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveRetainedCrossingFamily (CrossingLevel Shells actual_crossing_shells literalLevel)
open GeneralMultibrot.ActualPrimitiveAnyRawCell GeneralMultibrot.ActualPrimitiveAnyCrossingFactory
open GeneralMultibrot.ActualPrimitiveConcPruneTrivial
open scoped Classical
namespace GeneralMultibrot.ActualPrimitiveAllCrossingsFamily
set_option maxHeartbeats 6500000
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (M:MarkedParts F G K L P Q)(V:Set ℂ)(κ:ℝ)
variable (t:ℕ)(C:LevelGeometry (P:=P) (Q:=Q) V κ t)
variable (D:CrossingLevel M V κ t C)(Sh:Shells M V κ t C D)
variable (g:ℝ→ℂ)(Utop:Set ℂ)
structure AnyCrossing where
  i:Fin (Q.P t).n
  j:Fin (Q.P t).n
  γ:C(I₀,ℂ)
  start:γ 0∈frontier (D.W i)
  finish:γ 1∈frontier (D.W j)
  range:range γ⊆((G^[t])⁻¹'V)
  middle:∀u:I₀,u≠0→u≠1→∀k,γ u∉closure (D.W k)
  inj:Injective γ
  proper:Proper D.trim.F.thinᶜ γ
  time:TimeCell γ g Utop
variable (X:AnyCrossing M V κ t C D g Utop)
structure CompletedAnyCrossing where
  a:C(I₀,ℂ)
  raw:AnyRawCell M V κ t C (literalLevel M V κ t C D Sh) a g Utop
  raw_eq:raw.raw.raw=X.γ
  time_l:raw.time.l=X.time.l
  time_r:raw.time.r=X.time.r
  left:raw.i=(M.e t).symm X.i
  right:raw.j=(M.e t).symm X.j
  inj:Injective a
  trivial_iff:PTriv (gapThin D.trim X.γ X.proper)↔Trivial (⋃i,disk C.E i) a
  raw_trivial_iff:PTriv raw.raw.path↔PTriv (gapThin D.trim X.γ X.proper)
  middle:∀u:I₀,a (clos (middleAt u))=M.k (0+t) (X.γ u)
  stubL:∀u:I₀,(u:ℝ)≤1/3→a u∈broad C.E D.B ((M.e t).symm X.i)
  stubR:∀u:I₀,2/3≤(u:ℝ)→a u∈broad C.E D.B ((M.e t).symm X.j)
  tailL:∀z:J,(z:ℝ)≤1/3→(raw.raw.canonical.path z:ℂ)∈closure (D.W X.i)\(Q.P t).E X.i
  tailR:∀z:J,2/3≤(z:ℝ)→(raw.raw.canonical.path z:ℂ)∈closure (D.W X.j)\(Q.P t).E X.j
theorem actual_completed_any_crossing:Nonempty (CompletedAnyCrossing M V κ t C D Sh g Utop X):=by
  obtain ⟨a,q,he,hl,hr,hi,hj,hInj,hTriv,hRawTriv,hMid,hL,hR,hTL,hTR⟩:=
    actual_any_crossing M V κ t C D.W D.trim D.O D.outer D.B D.B_pos D.B_sep Sh.r Sh.pos Sh.shell Sh.maps
      D.disk_eq D.jordan D.low D.buffer X.i X.j X.γ X.start X.finish X.range X.middle X.inj X.proper g Utop X.time
  exact ⟨⟨a,q,he,hl,hr,hi,hj,hInj,hTriv,hRawTriv,hMid,hL,hR,hTL,hTR⟩⟩
section family
variable {Λ:Type}(N:ℕ)(Ret:Set Λ)(len:ℕ→Λ→ℕ)(leaf:Λ→ℝ→ℂ)
structure AllCrossings where
  level:∀t≤N,LevelGeometry (P:=P) (Q:=Q) V κ t
  crossLevel:∀t(ht:t≤N),CrossingLevel M V κ t (level t ht)
  cross:∀t(ht:t≤N) l(hl:l∈Ret) n(hn:n<len t l),AnyCrossing M V κ t (level t ht) (crossLevel t ht) (leaf l) Utop
  ordered:∀t(ht:t≤N) l(hl:l∈Ret) n n'(hn:n<len t l)(hn':n'<len t l),n<n'→
    (cross t ht l hl n hn).time.r≤(cross t ht l hl n' hn').time.l
variable (A:AllCrossings M V κ Utop N Ret len leaf)
def chooseShell (t:ℕ)(ht:t≤N):Shells M V κ t (A.level t ht) (A.crossLevel t ht):=
  (actual_crossing_shells M V κ t (A.level t ht) (A.crossLevel t ht)).some
def completeAt(t:ℕ)(ht:t≤N)(l:Λ)(hl:l∈Ret)(n:ℕ)(hn:n<len t l):
    CompletedAnyCrossing M V κ t (A.level t ht) (A.crossLevel t ht) (chooseShell M V κ Utop N Ret len leaf A t ht) (leaf l) Utop (A.cross t ht l hl n hn):=
  (actual_completed_any_crossing M V κ t (A.level t ht) (A.crossLevel t ht) (chooseShell M V κ Utop N Ret len leaf A t ht) (leaf l) Utop (A.cross t ht l hl n hn)).some
def actualSeg(t:ℕ)(l:Λ)(n:ℕ):C(I₀,ℂ):=by
  classical
  exact if h:t≤N∧l∈Ret∧n<len t l then (completeAt M V κ Utop N Ret len leaf A t h.1 l h.2.1 n h.2.2).a else ContinuousMap.const _ 0

/-- Only the genuine nontrivial physical crossings are retained.
The filter order is exactly that of the original finite list. -/
def keptSet(t:ℕ)(ht:t≤N)(l:Λ)(hl:l∈Ret):Finset (Fin (len t l)):=
  Finset.univ.filter (fun n=>¬PTriv (gapThin (A.crossLevel t ht).trim (A.cross t ht l hl n.val n.isLt).γ (A.cross t ht l hl n.val n.isLt).proper))
def retainedLen(t:ℕ)(l:Λ):ℕ:=if h:t≤N∧l∈Ret then (keptSet M V κ Utop N Ret len leaf A t h.1 l h.2).card else 0
def retainedIdx(t:ℕ)(ht:t≤N)(l:Λ)(hl:l∈Ret):Fin (retainedLen M V κ Utop N Ret len leaf A t l)↪o Fin (len t l):=
  (keptSet M V κ Utop N Ret len leaf A t ht l hl).orderEmbOfFin (by simp[retainedLen,ht,hl])
theorem actual_retained_nontrivial(t:ℕ)(ht:t≤N)(l:Λ)(hl:l∈Ret)(n:Fin (retainedLen M V κ Utop N Ret len leaf A t l)):
    let j:=retainedIdx M V κ Utop N Ret len leaf A t ht l hl n
    ¬PTriv ((completeAt M V κ Utop N Ret len leaf A t ht l hl j.val j.isLt).raw.raw.path):=by
  dsimp
  let j:=retainedIdx M V κ Utop N Ret len leaf A t ht l hl n
  have hj:j∈keptSet M V κ Utop N Ret len leaf A t ht l hl:=Finset.orderEmbOfFin_mem _ _ _
  have hn:¬PTriv (gapThin (A.crossLevel t ht).trim (A.cross t ht l hl j.val j.isLt).γ (A.cross t ht l hl j.val j.isLt).proper):=(Finset.mem_filter.1 hj).2
  exact fun h=>hn ((completeAt M V κ Utop N Ret len leaf A t ht l hl j.val j.isLt).raw_trivial_iff.1 h)
def retainedSeg(t:ℕ)(l:Λ)(n:ℕ):C(I₀,ℂ):=
  if h:t≤N∧l∈Ret∧n<retainedLen M V κ Utop N Ret len leaf A t l then
    let j:=retainedIdx M V κ Utop N Ret len leaf A t h.1 l h.2.1 ⟨n,h.2.2⟩
    (completeAt M V κ Utop N Ret len leaf A t h.1 l h.2.1 j.val j.isLt).a
  else ContinuousMap.const _ 0
theorem retainedSeg_eq(t:ℕ)(ht:t≤N)(l:Λ)(hl:l∈Ret)(n:ℕ)(hn:n<retainedLen M V κ Utop N Ret len leaf A t l):
    retainedSeg M V κ Utop N Ret len leaf A t l n =
      (completeAt M V κ Utop N Ret len leaf A t ht l hl
        (retainedIdx M V κ Utop N Ret len leaf A t ht l hl ⟨n,hn⟩).val
        (retainedIdx M V κ Utop N Ret len leaf A t ht l hl ⟨n,hn⟩).isLt).a:=by
  unfold retainedSeg;rw[dif_pos ⟨ht,hl,hn⟩]
/-- Exact reused RawCell: no independent center representative,
time interval, canonical attachment or density is chosen on pruning. -/
def actualRetainedRawFamily:RawFamily M V κ Utop N Ret
    (retainedLen M V κ Utop N Ret len leaf A) (retainedSeg M V κ Utop N Ret len leaf A) leaf where
  level:=A.level
  metricLevel t ht:=literalLevel M V κ t (A.level t ht) (A.crossLevel t ht) (chooseShell M V κ Utop N Ret len leaf A t ht)
  cell t ht l hl n hn:=by
    let j:=retainedIdx M V κ Utop N Ret len leaf A t ht l hl ⟨n,hn⟩
    let q:=completeAt M V κ Utop N Ret len leaf A t ht l hl j.val j.isLt
    exact GeneralMultibrot.ActualPrimitiveRawFamilyFromCrossings.transportCell
      (retainedSeg_eq M V κ Utop N Ret len leaf A t ht l hl n hn).symm
      (toRawCell M V κ t (A.level t ht) _ q.a (leaf l) Utop q.raw
        (actual_retained_nontrivial M V κ Utop N Ret len leaf A t ht l hl ⟨n,hn⟩))
  ordered t ht l hl n n' hn hn' hlt:=by
    let j:=retainedIdx M V κ Utop N Ret len leaf A t ht l hl ⟨n,hn⟩
    let j':=retainedIdx M V κ Utop N Ret len leaf A t ht l hl ⟨n',hn'⟩
    have hj:j<j':=(retainedIdx M V κ Utop N Ret len leaf A t ht l hl).strictMono hlt
    change (GeneralMultibrot.ActualPrimitiveRawFamilyFromCrossings.transportCell _ _).time.r≤
      (GeneralMultibrot.ActualPrimitiveRawFamilyFromCrossings.transportCell _ _).time.l
    rw[GeneralMultibrot.ActualPrimitiveRawFamilyFromCrossings.transportTime_r,GeneralMultibrot.ActualPrimitiveRawFamilyFromCrossings.transportTime_l]
    change (completeAt M V κ Utop N Ret len leaf A t ht l hl j.val j.isLt).raw.time.r≤
      (completeAt M V κ Utop N Ret len leaf A t ht l hl j'.val j'.isLt).raw.time.l
    rw[(completeAt M V κ Utop N Ret len leaf A t ht l hl j.val j.isLt).time_r,
      (completeAt M V κ Utop N Ret len leaf A t ht l hl j'.val j'.isLt).time_l]
    exact A.ordered t ht l hl j.val j'.val j.isLt j'.isLt hj
/-- The original finite list filtered by Kahn Trivial agrees with
the literal physical keep filter. In particular the indices are NOT
reordered by their geometric class or length. -/
theorem actual_kept_compact_list (t:ℕ)(ht:t≤N)(l:Λ)(hl:l∈Ret):
    (List.finRange (retainedLen M V κ Utop N Ret len leaf A t l)).map
      (fun n=>retainedSeg M V κ Utop N Ret len leaf A t l n.val)=
      ((List.finRange (len t l)).map (fun n=>(completeAt M V κ Utop N Ret len leaf A t ht l hl n.val n.isLt).a)).filter
        (fun a=>decide (¬Trivial (⋃i,disk (A.level t ht).E i) a)):=by
  let S:=keptSet M V κ Utop N Ret len leaf A t ht l hl
  let ix:=retainedIdx M V κ Utop N Ret len leaf A t ht l hl
  let a:=fun n:Fin (len t l)=>(completeAt M V κ Utop N Ret len leaf A t ht l hl n.val n.isLt).a
  have he:(List.finRange (retainedLen M V κ Utop N Ret len leaf A t l)).map (fun n=>retainedSeg M V κ Utop N Ret len leaf A t l n.val)=
      ((List.finRange (retainedLen M V κ Utop N Ret len leaf A t l)).map ix).map a:=by
    rw[List.map_map]
    apply List.map_congr_left;intro n hn
    exact retainedSeg_eq M V κ Utop N Ret len leaf A t ht l hl n.val n.isLt
  rw[he]
  have hs:(List.finRange (retainedLen M V κ Utop N Ret len leaf A t l)).map ix=S.sort:=Finset.listMap_orderEmbOfFin_finRange _ _
  rw[hs,List.filter_map]
  congr 1
  apply List.Pairwise.eq_of_mem_iff (r:=(·<·))
  · exact List.sortedLT_iff_pairwise.1 S.sortedLT_sort
  · exact (List.pairwise_lt_finRange _).filter _
  · intro n
    rw[Finset.mem_sort,List.mem_filter]
    have hT:¬PTriv (gapThin (A.crossLevel t ht).trim (A.cross t ht l hl n.val n.isLt).γ (A.cross t ht l hl n.val n.isLt).proper) ↔
        ¬Trivial (⋃i,disk (A.level t ht).E i) (a n):=not_congr (completeAt M V κ Utop N Ret len leaf A t ht l hl n.val n.isLt).trivial_iff
    exact by simpa[S,keptSet,a,hT]
end family
end GeneralMultibrot.ActualPrimitiveAllCrossingsFamily

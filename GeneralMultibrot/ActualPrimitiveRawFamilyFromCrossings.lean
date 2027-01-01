/- Literal all-retained RawFamily assembled from completed physical
crossings, preserving the same compact paths, proper nontriviality,
raw source curves, exact center middle, broad stubs and original time
intervals. This is an actual producer of RawFamily, not a new premise
about its width, class, metric or projected support. -/
module
public import GeneralMultibrot.ActualPrimitiveRetainedCrossingFamily
@[expose] public section
noncomputable section
open Set Function Topology Metric
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveRegisteredProject GeneralMultibrot.ActualPrimitiveRegisteredMetric
open GeneralMultibrot.ActualPrimitiveJointRetainedRegistry GeneralMultibrot.ActualPrimitiveRetainedMetricFamily
open GeneralMultibrot.ActualPrimitiveRetainedCrossingFamily
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (disk broad)
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery (J I₀)
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (middleAt)
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
namespace GeneralMultibrot.ActualPrimitiveRawFamilyFromCrossings
set_option maxHeartbeats 4000000
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable {M:MarkedParts F G K L P Q}{V:Set ℂ}{κ:ℝ}{t:ℕ}
variable {C:LevelGeometry (P:=P) (Q:=Q) V κ t}{D:MetricLevel M V κ t C}
variable {g:ℝ→ℂ}{Utop:Set ℂ}{a b:C(I₀,ℂ)}
def transportCell (he:a=b)(u:RawCell M V κ t C D a g Utop):RawCell M V κ t C D b g Utop:=he ▸ u
@[simp] theorem transportRaw_eq (he:a=b)(u:RawCell M V κ t C D a g Utop):(transportCell he u).raw.raw=u.raw.raw:=by subst b;rfl
@[simp] theorem transportTime_l (he:a=b)(u:RawCell M V κ t C D a g Utop):(transportCell he u).time.l=u.time.l:=by subst b;rfl
@[simp] theorem transportTime_r (he:a=b)(u:RawCell M V κ t C D a g Utop):(transportCell he u).time.r=u.time.r:=by subst b;rfl
@[simp] theorem transportLabel_left (he:a=b)(u:RawCell M V κ t C D a g Utop):(transportCell he u).i=u.i:=by subst b;rfl
@[simp] theorem transportLabel_right (he:a=b)(u:RawCell M V κ t C D a g Utop):(transportCell he u).j=u.j:=by subst b;rfl
@[simp] theorem transportCanonical_val (he:a=b)(u:RawCell M V κ t C D a g Utop)(z:J):
    ((transportCell he u).raw.canonical.path z:ℂ)=u.raw.canonical.path z:=by subst b;rfl

variable {Λ:Type}{N:ℕ}{Ret:Set Λ}{len:ℕ→Λ→ℕ}{leaf:Λ→ℝ→ℂ}
variable (A:Crossings M V κ Utop N Ret len leaf)
def rawFamily:RawFamily M V κ Utop N Ret len (actualSeg M V κ Utop N Ret len leaf A) leaf where
  level:=A.level
  metricLevel t ht:=literalLevel M V κ t (A.level t ht) (A.crossLevel t ht) (chooseShell M V κ Utop N Ret len leaf A t ht)
  cell t ht l hl n hn:=transportCell (A.seg_eq t ht l hl n hn).symm (completeAt M V κ Utop N Ret len leaf A t ht l hl n hn).raw
  ordered t ht l hl n n' hn hn' hlt:=by
    change (transportCell _ (completeAt M V κ Utop N Ret len leaf A t ht l hl n hn).raw).time.r≤
      (transportCell _ (completeAt M V κ Utop N Ret len leaf A t ht l hl n' hn').raw).time.l
    rw [transportTime_r,transportTime_l,(completeAt M V κ Utop N Ret len leaf A t ht l hl n hn).time_r,
      (completeAt M V κ Utop N Ret len leaf A t ht l hl n' hn').time_l]
    exact A.ordered t ht l hl n n' hn hn' hlt
variable (t:ℕ)(ht:t≤N)(l:Λ)(hl:l∈Ret)(n:ℕ)(hn:n<len t l)
theorem actual_raw_family_exact:
    ((rawFamily A).cell t ht l hl n hn).raw.raw=(A.cross t ht l hl n hn).γ∧
    ((rawFamily A).cell t ht l hl n hn).time.l=(A.cross t ht l hl n hn).time.l∧
    ((rawFamily A).cell t ht l hl n hn).time.r=(A.cross t ht l hl n hn).time.r∧
    ((rawFamily A).cell t ht l hl n hn).i=(M.e t).symm (A.cross t ht l hl n hn).i∧
    ((rawFamily A).cell t ht l hl n hn).j=(M.e t).symm (A.cross t ht l hl n hn).j:=by
  let X:=completeAt M V κ Utop N Ret len leaf A t ht l hl n hn
  let he:= (A.seg_eq t ht l hl n hn).symm
  change (transportCell he X.raw).raw.raw=_∧(transportCell he X.raw).time.l=_∧(transportCell he X.raw).time.r=_∧
    (transportCell he X.raw).i=_∧(transportCell he X.raw).j=_
  exact ⟨(transportRaw_eq he X.raw).trans X.raw_eq,(transportTime_l he X.raw).trans X.time_l,
    (transportTime_r he X.raw).trans X.time_r,(transportLabel_left he X.raw).trans X.left,(transportLabel_right he X.raw).trans X.right⟩
theorem actual_raw_family_compact_geometry:
    Injective (actualSeg M V κ Utop N Ret len leaf A t l n)∧
    ¬Trivial (⋃i,disk (A.level t ht).E i) (actualSeg M V κ Utop N Ret len leaf A t l n)∧
    (∀u:I₀,actualSeg M V κ Utop N Ret len leaf A t l n (clos (middleAt u))=M.k (0+t) ((A.cross t ht l hl n hn).γ u))∧
    (∀u:I₀,(u:ℝ)≤1/3→actualSeg M V κ Utop N Ret len leaf A t l n u∈broad (A.level t ht).E (A.crossLevel t ht).B ((M.e t).symm (A.cross t ht l hl n hn).i))∧
    (∀u:I₀,2/3≤(u:ℝ)→actualSeg M V κ Utop N Ret len leaf A t l n u∈broad (A.level t ht).E (A.crossLevel t ht).B ((M.e t).symm (A.cross t ht l hl n hn).j)):=by
  rw [A.seg_eq t ht l hl n hn]
  let X:=completeAt M V κ Utop N Ret len leaf A t ht l hl n hn
  exact ⟨X.inj,X.nontrivial,X.middle,X.stubL,X.stubR⟩
theorem actual_raw_family_canonical_tails:
    (∀z:J,(z:ℝ)≤1/3→(((rawFamily A).cell t ht l hl n hn).raw.canonical.path z:ℂ)∈closure ((A.crossLevel t ht).W (A.cross t ht l hl n hn).i)\(Q.P t).E (A.cross t ht l hl n hn).i)∧
    (∀z:J,2/3≤(z:ℝ)→(((rawFamily A).cell t ht l hl n hn).raw.canonical.path z:ℂ)∈closure ((A.crossLevel t ht).W (A.cross t ht l hl n hn).j)\(Q.P t).E (A.cross t ht l hl n hn).j):=by
  let X:=completeAt M V κ Utop N Ret len leaf A t ht l hl n hn
  let he:=(A.seg_eq t ht l hl n hn).symm
  constructor
  · intro z hz
    change ((transportCell he X.raw).raw.canonical.path z:ℂ)∈_
    rw [transportCanonical_val];exact X.tailL z hz
  · intro z hz
    change ((transportCell he X.raw).raw.canonical.path z:ℂ)∈_
    rw [transportCanonical_val];exact X.tailR z hz
end GeneralMultibrot.ActualPrimitiveRawFamilyFromCrossings
#print axioms GeneralMultibrot.ActualPrimitiveRawFamilyFromCrossings.actual_raw_family_exact
#print axioms GeneralMultibrot.ActualPrimitiveRawFamilyFromCrossings.actual_raw_family_compact_geometry
#print axioms GeneralMultibrot.ActualPrimitiveRawFamilyFromCrossings.actual_raw_family_canonical_tails

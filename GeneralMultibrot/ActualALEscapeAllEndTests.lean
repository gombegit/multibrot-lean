/- All literal selected arc tests at all original holes are
chosen BEFORE any smoothing. One single positive cutoff works
for every finite subset of oriented positive classes. This
supplies the exact degree-weighted omitted source metric. -/
module
public import GeneralMultibrot.ActualPrimitiveSelectedEndTests
public import GeneralMultibrot.ActualALSewnOmittedGapMetric
public import GeneralMultibrot.ActualALSewnThinFiberBound
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric MeasureTheory
open scoped Classical ENNReal BigOperators
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.CanonicalPeriodicGapArea
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.ActualPrimitiveSelectedEndTests GeneralMultibrot.ActualPrimitiveFiniteFarCutoff GeneralMultibrot.PrimitiveActualEndMetric
open GeneralMultibrot.ActualPrimitiveEndMetricPhysicalCoordinate GeneralMultibrot.ActualPrimitiveMarkedGapLength
open GeneralMultibrot.ActualPrimitiveSourceLowSeeds GeneralMultibrot.CanonicalActualALCoverPinning
namespace GeneralMultibrot.ActualALEscapeAllEndTests
set_option maxHeartbeats 3500000
variable {p:ℕ}[NeZero p]{w Wout:ℝ}(A:Arcs p 1 w Wout 53)
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (b:A.Arc→Arc P h)
abbrev Tag:=Σ i:ZMod p,{F:Finset A.Arc // ∀α∈F,A.asrc α=i}
def K (j:Tag A):ℝ:=h (some (phase j.1))
def B (j:Tag A):ℝ:=A.lw j.1-(∑α∈j.2.val,A.X α)+2*j.2.val.card+1

structure Test(j:Tag A) where
  l:j.2.val→ℝ
  r:j.2.val→ℝ
  ε:ℝ
  pos:0<ε
  small:ε≤1/8
  energyNonneg:0≤B A j
  budget:8*ε*(B A j+1)≤1
  int:∀u:j.2.val,l u<r u∧Icc (l u) (r u)⊆(b u.val).J
  per:∀x:ℝ,∀n:ℤ,infDist (x+(1/K (h:=h) A j)*(n:ℝ)) ((·/K (h:=h) A j) '' Cm (fun u=> -r u) (fun u=> -l u))≤1↔
    infDist x ((·/K (h:=h) A j) '' Cm (fun u=> -r u) (fun u=> -l u))≤1
  area:(∫⁻z,(density (1/K (h:=h) A j) {x|infDist x ((·/K (h:=h) A j) '' Cm (fun u=> -r u) (fun u=> -l u))≤1} z)^2)≤ENNReal.ofReal (B A j)

variable {U:Set ℂ}{C:Fin p→Set ℂ}
variable (H:Sys (physicalDomain U C) (physicalF U C) P h)(L:LowSystem H)
variable (Hol:PhysicalHoles U C)(Ex:EndExhaustion (U:=U) (K:=C) P h)

include Hol Ex in theorem actual_all_end_tests
    (hneq:∀α β,α≠β→¬(b α).Eqv (b β))
    (hWt:∀α,A.X α=(b α).wid-2)(hB:∀α,(b α).e=some (phase (A.asrc α)))
    (hLw:∀i,A.lw i=1/h (some (phase i))):
    ∃T:∀j:Tag A,Test A b j,∃δ:ℝ,0<δ∧(∀i,δ<h i/2∧δ≤L.k i)∧
      (∀j,δ≤(T j).ε*K (h:=h) A j)∧
      (∀j (i:j.2.val),∀z∈S (h (b i.val).e),z.re∈Icc ((T j).l i) ((T j).r i)→
        h (b i.val).e-δ<z.im→(b i.val).T z∈S (L.k (b i.val).f))∧
      ∃Lsmall:LowSystem H,(∀i,Lsmall.k i<δ)∧
        ∀i j z v,z∈S (h i)→v∈S (Lsmall.k j)→P i z=P j v→z.im<δ∨h i-δ<z.im:=by
  have hPick(j:Tag A):Nonempty (Test A b j):=by
    obtain ⟨l,r,ε,hε,hs,hL,hBud,hInt,hPer,hEn⟩:=
      actual_selected_oriented_end_metric H A b hneq hWt hB hLw j.1 j.2.val j.2.property
    exact ⟨⟨l,r,ε,hε,hs,hL,hBud,hInt,hPer,hEn⟩⟩
  let T:∀j:Tag A,Test A b j:=fun j=>Classical.choice (hPick j)
  letI:Fintype (Tag A):=Fintype.ofFinite _
  obtain ⟨δ,hδ,hδL,hδE,hFar,Lsmall,hSm,hAvoid⟩:=actual_finite_uniform_end_cutoffs Hol H L Ex
    (fun j:Tag A=>some (phase j.1)) (fun j=>(T j).ε) (fun j=>(T j).pos)
    (fun j (i:j.2.val)=>b i.val) (fun j=>(T j).l) (fun j=>(T j).r)
    (fun j i=>by rw[hB,j.2.property _ i.property]) (fun j i=>((T j).int i).2)
  exact ⟨T,δ,hδ,hδL,hδE,hFar,Lsmall,hSm,hAvoid⟩

/-- The exact source metric for one genuine marked inverse
compact hole has cost governed by its own physical peripheral
degree; any larger proven local sheet bound is harmless. -/
theorem actual_end_test_source_metric (j:Tag A)(T:Test A b j)
    {X K₀:Set ℂ}{P₀ F:ℂ→ℂ}{h₀:ℝ}
    (A₀:AF X (𝓝ˢ K₀) P₀ h₀)(hX:IsOpen X)
    (C₀:MarkedCoverIso P₀ (P (some (phase j.1))) F h₀ (K (h:=h) A j))
    {D:ℕ}(hDeg:C₀.e.toNat≤D)(hk:0<K (h:=h) A j):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2)≤ENNReal.ofReal ((D:ℝ)*(B A j+1))∧
      TargetLiftMetricControl P₀ C₀.R (K (h:=h) A j) T.ε
        ((·/K (h:=h) A j) '' Cm (fun u=> -T.r u) (fun u=> -T.l u)) ρ:=by
  have he:0<C₀.e.toNat:=by have h:=C₀.ep;omega
  have hCast:(C₀.e.toNat:ℤ)=C₀.e:=Int.toNat_of_nonneg C₀.ep.le
  have hTP:∀z∈S h₀,C₀.T (z+1)=C₀.T z+(C₀.e.toNat:ℂ):=by
    intro z hz
    rw[C₀.per _ hz,←hCast]
    push_cast
    rfl
  obtain ⟨ρ,hρ,hArea,hMetric⟩:=actual_end_metric_for_target_lifts A₀ hX hk he
    C₀.Td C₀.Rd C₀.Tm C₀.Rm C₀.RT C₀.TR hTP T.per T.energyNonneg T.pos.le T.small T.budget T.area
  refine ⟨ρ,hρ,hArea.trans (ENNReal.ofReal_le_ofReal ?_),hMetric⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hDeg) (by linarith [T.energyNonneg])

end GeneralMultibrot.ActualALEscapeAllEndTests

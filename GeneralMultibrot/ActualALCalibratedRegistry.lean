/- Preserve the literal side labels of a sewn canonical diagram
when selecting the actual normalized model's true complete mark
registry. The target lists are transported by genuine strictly
monotone degree-one real boundary maps. No cyclic reindexing or
unrecorded change in either deck offset is made. -/
module
public import GeneralMultibrot.ActualALTopologicalClassDictionary
public import GeneralMultibrot.ActualALGapRegistrySelection
@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualALTopologicalEndTransport GeneralMultibrot.ActualALTopologicalClassDictionary
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.ActualALGapRegistrySelection
noncomputable section
namespace GeneralMultibrot.ActualALCalibratedRegistry
set_option maxHeartbeats 1300000

theorem actual_transported_complete_mark_list {ι:Type*}{P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}
    (E:∀i,TopologicalEndTransport (P i) (Q i) J (h i) (k i))
    (num:ι→ℕ)(r:ι→ℕ→ℝ)(A B:ι→Set ℝ)
    (hAB:∀i x,(E i).b x∈B i↔x∈A i)
    (hlt:∀i j,j<num i→ r i j<r i (j+1))(hper:∀i,r i (num i)=r i 0+1)
    (hMarks:∀i x,x∈A i↔∃j:Fin (num i),∃n:ℤ,x=r i j+n):
    let r':ι→ℕ→ℝ:=fun i j=>(E i).b (r i j)
    (∀i j,j<num i → r' i j < r' i (j+1))∧
    (∀i,r' i (num i) = r' i 0+1)∧
    (∀i x,x∈B i↔∃j:Fin (num i),∃n:ℤ,x = r' i j+n)∧
    ∀b:ℕ,∀i,(∀j:Fin b,(E i).b (paddedLo num r i j)=paddedLo num r' i j)∧
      ∀j:Fin b,(E i).b (paddedHi num r i j)=paddedHi num r' i j:=by
  intro r'
  refine ⟨fun i j hj=>(E i).bm (hlt i j hj),?_,?_,?_⟩
  · intro i
    change (E i).b (r i (num i))=(E i).b (r i 0)+1
    rw[hper,(E i).bp]
  · intro i x
    obtain ⟨y,rfl⟩:=(E i).bs x
    rw[hAB,hMarks]
    constructor
    · rintro ⟨j,n,rfl⟩
      exact ⟨j,n,topological_end_real_int_period (E i) _ _⟩
    · rintro ⟨j,n,he⟩
      exact ⟨j,n,(E i).bm.injective (he.trans (topological_end_real_int_period (E i) _ _).symm)⟩
  · intro b i
    constructor <;> intro j <;> by_cases hj:j.val<num i <;> simp [paddedLo,paddedHi,r',hj]

/-- Genuine one-step marked covers, topology and all true physical
mark correspondences remain unchanged. Only the complete real
list representatives are replaced by the independently calibrated
complete real lists. -/
def calibratedRegistry {d:ℕ}{hd:2≤d}{c:ℂ}
    {ι κ:Type*}{Y Y':Set ℂ}{K M:ι→Set ℂ}{K' M':κ→Set ℂ}
    {θ:ι→ℂ→ℂ}{θ':κ→ℂ→ℂ}{P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    {R:∀i,ReflectedOrdinaryEnd (θ i) (P i) (h i)}{R':∀j,ReflectedOrdinaryEnd (θ' j) (Q j) (k j)}
    {F:ℂ→ℂ}(G:Registry hd c (Y:=Y) (Y':=Y') (K:=K) (M:=M) (K':=K') (M':=M') P Q h k R R' F)
    (num:ι→ℕ)(r:ι→ℕ→ℝ)(num':κ→ℕ)(r':κ→ℕ→ℝ)
    (hLt:∀i j,j<num i→ r i j<r i (j+1))(hPer:∀i,r i (num i)=r i 0+1)
    (hLt':∀i j,j < num' i → r' i j < r' i (j+1))(hPer':∀i,r' i (num' i) = r' i 0+1)
    (hMarks:∀i x,x∈actualRealRayMarks hd c (M i) (R i)↔∃j:Fin (num i),∃n:ℤ,x=r i j+n)
    (hMarks':∀i x,x∈actualRealRayMarks hd c (M' i) (R' i)↔∃j:Fin (num' i),∃n:ℤ,x = r' i j+n):
    Registry hd c (Y:=Y) (Y':=Y') (K:=K) (M:=M) (K':=K') (M':=M') P Q h k R R' F:=
  { G with
    num := num
    r := r
    targetNum := num'
    targetR := r'
    lt := hLt
    per := hPer
    targetLt := hLt'
    targetPer := hPer'
    allMarks := hMarks
    allTargetMarks := hMarks' }

end GeneralMultibrot.ActualALCalibratedRegistry

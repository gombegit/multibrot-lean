/- All one-step actual physical fine islands in the satellite
model. The critical predecessor contributes one whole connected
full inverse; every regular periodic predecessor contributes its
d genuine distinct rotations. The periodic trace of each selected
fine island is exactly the original periodic predecessor (for
identity rotation or critical) or empty. No labels are counted
as components without physical verification. -/
module
public import GeneralMultibrot.ActualALRegularIslandAvoidance
public import GeneralMultibrot.ActualALFiniteExtraRotations

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualALRegularBushGeometry
open GeneralMultibrot.ActualALRegularIslandAvoidance GeneralMultibrot.ActualPeriodicFanIncidence
open GeneralMultibrot.ActualALInverseBushExhaustion
noncomputable section
namespace GeneralMultibrot.ActualALOneStepPhysicalHoles
set_option maxHeartbeats 1800000

/-- Full roots of unity, including the identity, and actual
noncritical predecessor labels. -/
def RegIndex (d:ℕ)(ι:Type*) (i₀:ι):= {i:ι//i≠i₀} × {ζ:ℂ//ζ^d=1}
def FineIndex (d:ℕ)(ι:Type*)(i₀:ι):=Option (RegIndex d ι i₀)

def fineHole {d:ℕ}{c:ℂ}{ι:Type*}(B:ι→Set ℂ)(σ:ι≃ι)(i₀:ι):
    FineIndex d ι i₀→Set ℂ
  | none=>(criticalIter d c)⁻¹'B (σ i₀)
  | some j=>rotate j.2.val (B j.1.val)

def fineTarget {d:ℕ}{ι:Type*}(σ:ι≃ι)(i₀:ι):FineIndex d ι i₀→ι
  | none=>σ i₀
  | some j=>σ j.1.val

theorem actual_all_one_step_fine_holes {d:ℕ}(hd:2≤d){c:ℂ}{ι:Type*}
    (B:ι→Set ℂ)(σ:ι≃ι)(i₀:ι)
    (hBcompact:∀i,IsCompact (B i))(hBconn:∀i,IsPreconnected (B i))
    (hBfull:∀i,IsPreconnected (B i)ᶜ)(hBnon:∀i,(B i).Nontrivial)
    (hBd:Pairwise (Disjoint on B))(hMap:∀i,MapsTo (criticalIter d c) (B i) (B (σ i)))
    (hReg:∀i≠i₀,(0:ℂ)∉B i∧c∉B (σ i)∧BijOn (criticalIter d c) (B i) (B (σ i)))
    (hCrit:IsCompact ((criticalIter d c)⁻¹'B (σ i₀))∧IsPreconnected ((criticalIter d c)⁻¹'B (σ i₀))∧
      IsPreconnected (((criticalIter d c)⁻¹'B (σ i₀))ᶜ)∧((criticalIter d c)⁻¹'B (σ i₀)).Nontrivial):
    let A:=fineHole (c:=c) B σ i₀
    let target:=fineTarget (d:=d) σ i₀
    let C:=⋃i,B i
    (∀j,IsCompact (A j)∧IsPreconnected (A j)∧IsPreconnected (A j)ᶜ∧(A j).Nontrivial)∧
    Pairwise (Disjoint on A)∧
    (criticalIter d c)⁻¹'C=⋃j,A j∧
    (∀j,MapsTo (criticalIter d c) (A j) (B (target j)))∧
    A none∩C=B i₀∧
    (∀j:RegIndex d ι i₀,(j.2.val=1→A (some j)∩C=B j.1.val)∧(j.2.val≠1→Disjoint (A (some j)) C))∧
    (∀j z,z∈A j→connectedComponentIn ((criticalIter d c)⁻¹'B (target j)) z=A j):=by
  intro A target C
  have hR(i:ι)(hi:i≠i₀):=actual_regular_bush_inverse_islands hd (hBcompact (σ i)) (hBconn (σ i))
    (hBfull (σ i)) (hBnon (σ i)) (hReg i hi).2.1 (hBcompact i) (hBconn i)
    (hBfull i) (hBnon i) (hReg i hi).1 (hReg i hi).2.2
  have hT(j:FineIndex d ι i₀):MapsTo (criticalIter d c) (A j) (B (target j)):=by
    cases j with
    | none=>exact fun z hz=>hz
    | some j=>exact ((hR j.1.val j.1.2).2.1 j.2.val j.2.2).2.2.2.2.1.mapsTo
  have hGeom(j:FineIndex d ι i₀):IsCompact (A j)∧IsPreconnected (A j)∧IsPreconnected (A j)ᶜ∧(A j).Nontrivial:=by
    cases j with
    | none=>exact hCrit
    | some j=>have h:=((hR j.1.val j.1.2).2.1 j.2.val j.2.2);exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  have hDis:Pairwise (Disjoint on A):=by
    intro i j hne
    by_cases he:target i=target j
    · cases i with
      | none=>
        cases j with
        | none=>exact False.elim (hne rfl)
        | some j=>exact False.elim (j.1.2 (σ.injective he).symm)
      | some i=>
        cases j with
        | none=>exact False.elim (i.1.2 (σ.injective he))
        | some j=>
          have h₁:i.1=j.1:=Subtype.ext (σ.injective he)
          have h₂:i.2.val≠j.2.val:=by
            intro hEq;exact hne (congrArg some (Prod.ext h₁ (Subtype.ext hEq)))
          have hh:= (hR i.1.val i.1.2).2.2 i.2.val j.2.val i.2.2 j.2.2 h₂
          change Disjoint (rotate i.2.val (B i.1.val)) (rotate j.2.val (B j.1.val))
          rwa[←h₁]
    · exact disjoint_left.2 (fun z hz hw=>disjoint_left.1 (hBd he) (hT i hz) (hT j hw))
  have hUnion:(criticalIter d c)⁻¹'C=⋃j,A j:=by
    ext z;constructor
    · intro hz
      obtain ⟨i,hi⟩:=mem_iUnion.1 (show criticalIter d c z∈C from hz)
      by_cases he:σ.symm i=i₀
      · exact mem_iUnion.2 ⟨none,by change criticalIter d c z∈B (σ i₀);rw[←he,σ.apply_symm_apply];exact hi⟩
      · have hIn:z∈(criticalIter d c)⁻¹'B (σ (σ.symm i)):=by change criticalIter d c z∈B (σ (σ.symm i));rwa[σ.apply_symm_apply]
        rw[(hR _ he).1] at hIn
        obtain ⟨ζ,hζ,hz'⟩:=mem_iUnion₂.1 hIn
        exact mem_iUnion.2 ⟨some (⟨σ.symm i,he⟩,⟨ζ,hζ⟩),hz'⟩
    · intro hz;obtain ⟨i,hi⟩:=mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨target i,hT i hi⟩
  have hCritical:A none∩C=B i₀:=by
    refine subset_antisymm ?_ ?_
    · intro z hz
      exact actual_periodic_bush_inverse_trace_only B σ hBd hMap i₀ ⟨hz.2,hz.1⟩
    · exact fun z hz=>⟨hMap i₀ hz,mem_iUnion.2 ⟨i₀,hz⟩⟩
  have hOne(i:ι):rotate (1:ℂ) (B i)=B i:=by ext z;simp[rotate]
  refine ⟨hGeom,hDis,hUnion,hT,hCritical,?_,?_⟩
  · intro j;constructor
    · intro he;change rotate j.2.val (B j.1.val)∩C=B j.1.val
      rw[he,hOne]
      exact inter_eq_left.2 (subset_iUnion B j.1.val)
    · intro hne
      rw[disjoint_left]
      intro z hz hC
      have hPer:=actual_periodic_bush_inverse_trace_only B σ hBd hMap j.1.val ⟨hC,hT (some j) hz⟩
      exact disjoint_left.1 ((hR j.1.val j.1.2).2.2 j.2.val 1 j.2.2 (one_pow _) hne) hz ((hOne _).symm ▸ hPer)
  · intro j z hz
    cases j with
    | none=>exact subset_antisymm (connectedComponentIn_subset _ _) (hCrit.2.1.subset_connectedComponentIn hz subset_rfl)
    | some j=>exact ((hR j.1.val j.1.2).2.1 j.2.val j.2.2).2.2.2.2.2 z hz

end GeneralMultibrot.ActualALOneStepPhysicalHoles

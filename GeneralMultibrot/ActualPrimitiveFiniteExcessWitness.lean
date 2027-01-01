/- A weighted excess is witnessed by at most M+1 distinct actual
roots. This permits choosing common tiny positive collars AFTER
extracting finitely many corrected limiting charts; no common
uniform collar for all possible eligible branches is asserted. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedLabelMultiplicity
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open scoped BigOperators
open GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
open GeneralMultibrot.ActualPrimitiveFixedLabelMultiplicity
namespace GeneralMultibrot.ActualPrimitiveFiniteExcessWitness
set_option autoImplicit false

theorem actual_finite_excess_witness {C:Finset ℂ}{m:ℂ→ℕ}{M:ℕ}
    (hPos:∀c∈C,0<m c)(hEx:M<∑c∈C,m c):
    ∃N≤M+1,∃w:Fin N→ℂ,Function.Injective w∧(∀i,w i∈C)∧M<∑i,m (w i):=by
  classical
  have hSmall:∃D⊆C,D.card≤M+1∧M<∑c∈D,m c:=by
    by_cases hCard:C.card≤M+1
    · exact ⟨C,Finset.Subset.rfl,hCard,hEx⟩
    · obtain ⟨D,hDC,hDCard⟩:=Finset.exists_subset_card_eq (show M+1≤C.card by omega)
      have hDPos:∀c∈D,1≤m c:=fun c hc=>hPos c (hDC hc)
      have hSum:D.card≤∑c∈D,m c:=by
        calc D.card=∑c∈D,(1:ℕ):=by simp
             _≤∑c∈D,m c:=Finset.sum_le_sum hDPos
      exact ⟨D,hDC,hDCard.le,by omega⟩
  obtain ⟨D,hDC,hDcard,hDsum⟩:=hSmall
  let e:Fin D.card≃D:=(D.equivFinOfCardEq rfl).symm
  let w:Fin D.card→ℂ:=fun i=>(e i).1
  refine ⟨D.card,hDcard,w,(Subtype.val_injective.comp e.injective),fun i=>hDC (e i).2,?_⟩
  have hEq:(∑i,m (w i))=∑c∈D,m c:=by
    rw[←Finset.sum_attach D]
    exact Fintype.sum_equiv e (fun i=>m (w i)) (fun x:D=>m x.1) (fun _=>rfl)
  exact hEq.symm ▸ hDsum

/-- A literal sequence of offending weighted fibers gives one
fixed finite number of selected distinct roots on a subsequence.
Every selected root is an actual fiber member. -/
theorem actual_excess_sequence_witness
    {Y:Type*}[TopologicalSpace Y][T2Space Y]{G:Set (Y × ℂ)}{m:Y→ℂ→ℕ}
    {u:ℕ→Y}{z:ℂ}{s:ℝ}{M:ℕ}
    (hFin:∀j,(Fiber G (u j)).Finite)
    (hPos:∀j c,c∈Fiber G (u j)→0<m (u j) c)
    (hEx:∀j,M<∑ᶠ c∈(Fiber G (u j)∩ball z s),m (u j) c):
    ∃φ:ℕ→ℕ,StrictMono φ∧∃N≤M+1,∃w:ℕ→Fin N→ℂ,
      (∀j,Function.Injective (w j))∧
      (∀j i,w j i∈Fiber G (u (φ j))∧w j i∈ball z s)∧
      ∀j,M<∑i,m (u (φ j)) (w j i):=by
  classical
  have hEach(j:ℕ):∃N∈Iic (M+1),∃w:Fin N→ℂ,Function.Injective w∧
      (∀i,w i∈Fiber G (u j)∧w i∈ball z s)∧M<∑i,m (u j) (w i):=by
    let C:Finset ℂ:=((hFin j).subset (show Fiber G (u j)∩ball z s⊆Fiber G (u j) from inter_subset_left)).toFinset
    have hCE:(↑C:Set ℂ)=Fiber G (u j)∩ball z s:=by simp[C]
    have hEx':M<∑c∈C,m (u j) c:=by
      have he:=hEx j
      rw[←hCE,finsum_mem_eq_finite_toFinset_sum _ (Finset.finite_toSet C)] at he
      simpa using he
    obtain ⟨N,hN,w,hw,hMem,hWt⟩:=actual_finite_excess_witness
      (fun c hc=>hPos j c (show c∈Fiber G (u j)∩ball z s from hCE ▸ (show c∈(↑C:Set ℂ) from hc)).1) hEx'
    exact ⟨N,hN,w,hw,fun i=>show w i∈Fiber G (u j)∩ball z s from hCE ▸ (show w i∈(↑C:Set ℂ) from hMem i),hWt⟩
  have hf:∃ᶠ j in atTop,∃N∈Iic (M+1),∃w:Fin N→ℂ,Function.Injective w∧
      (∀i,w i∈Fiber G (u j)∧w i∈ball z s)∧M<∑i,m (u j) (w i):=
    (Eventually.of_forall hEach).frequently
  obtain ⟨N,hN,hFreq⟩:=
    (Set.finite_Iic (M+1)).frequently_exists.1 hf
  obtain ⟨φ,hφ,hEach'⟩:=extraction_of_frequently_atTop hFreq
  choose w hw hMem hWt using hEach'
  exact ⟨φ,hφ,N,hN,w,hw,hMem,hWt⟩
end GeneralMultibrot.ActualPrimitiveFiniteExcessWitness

/- Extract actual corrected incoming branches one at a time along
cofinal subsequences. All already chosen literal chart records
reindex without changing their corrected core, centralizer or
positive room. A common old scalar cap is chosen only after this. -/
module
public import GeneralMultibrot.ActualPrimitiveIncomingBranchFromActualFrames
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveFiniteIncomingRecenterBranches
namespace GeneralMultibrot.ActualPrimitiveFiniteIncomingBranchExtraction
set_option autoImplicit false
set_option maxHeartbeats 5000000

def reindex_incoming_branch {d:ℕ}{hd:2≤d}{y:ℂ}{labels:ℕ→ℂ}
    {H:ℂ≃ₜℂ}{X:Set ℂ}{q:ℕ→Tan d X}
    (T:IncomingBranch d hd y labels H X q)
    (φ:ℕ→ℕ)(hφ:StrictMono φ):
    IncomingBranch d hd y (labels∘φ) H X (q∘φ):={
  C:=T.C,H₁:=T.H₁,core:=T.core,align:=T.align,
  B:=T.B∘φ,J:=T.J∘φ,βB:=T.βB∘φ,βJ:=T.βJ∘φ,
  K:=T.K,L:=T.L,t:=T.t,ξ:=T.ξ,Kpos:=T.Kpos,Lpos:=T.Lpos,tpos:=T.tpos,ξpos:=T.ξpos,
  Bqc:=fun j=>T.Bqc (φ j),BK:=fun j=>T.BK (φ j),Jqc:=fun j=>T.Jqc (φ j),JK:=fun j=>T.JK (φ j),
  BId:=fun j=>T.BId (φ j),Bhy:=fun j=>T.Bhy (φ j),Jhy:=fun j=>T.Jhy (φ j),J0:=fun j=>T.J0 (φ j),
  Kphys:=T.Kphys∘φ,Jcore:=fun j=>T.Jcore (φ j),
  formula:=fun j=>T.formula (φ j),R₁:=T.R₁,
  Jraw:=fun z=>(T.Jraw z).at (hφ.tendsto_atTop.comp tendsto_fst) tendsto_snd,
  JrawI:=fun z=>(T.JrawI z).at (hφ.tendsto_atTop.comp tendsto_fst) tendsto_snd,
  R₁ext:=T.R₁ext,R₁core:=T.R₁core,comm:=fun j=>T.comm (φ j),conj:=fun j=>T.conj (φ j)}

theorem actual_finite_incoming_branch_extraction
    {I:Type*}[Finite I]{d:ℕ}(hd:2≤d){y:ℂ}{labels:ℕ→ℂ}
    {H:ℂ≃ₜℂ}{X:Set ℂ}{q:I→ℕ→Tan d X}
    (hOne:∀i:I,∀σ:ℕ→ℕ,StrictMono σ→
      ∃τ:ℕ→ℕ,StrictMono τ∧Nonempty
        (IncomingBranch d hd y (labels∘σ∘τ) H X (q i∘σ∘τ))):
    ∃φ:ℕ→ℕ,StrictMono φ∧∀i:I,Nonempty
      (IncomingBranch d hd y (labels∘φ) H X (q i∘φ)):=by
  classical
  letI:Fintype I:=Fintype.ofFinite I
  have aux:∀s:Finset I,∀σ:ℕ→ℕ,StrictMono σ→
      ∃τ:ℕ→ℕ,StrictMono τ∧∀i∈s,Nonempty
        (IncomingBranch d hd y (labels∘σ∘τ) H X (q i∘σ∘τ)):=by
    intro s
    induction s using Finset.induction_on with
    | empty=>
      intro σ hσ
      exact ⟨id,strictMono_id,fun i hi=>False.elim (Finset.notMem_empty i hi)⟩
    | @insert i s hi ih=>
      intro σ hσ
      obtain ⟨τ,hτ,⟨T⟩⟩:=hOne i σ hσ
      obtain ⟨ρ,hρ,hAll⟩:=ih (σ∘τ) (hσ.comp hτ)
      refine ⟨τ∘ρ,hτ.comp hρ,?_⟩
      intro z hz
      rcases Finset.mem_insert.1 hz with hzi|hzs
      · subst z
        exact ⟨reindex_incoming_branch T ρ hρ⟩
      · exact hAll z hzs
  obtain ⟨φ,hφ,hAll⟩:=aux Finset.univ id strictMono_id
  exact ⟨φ,hφ,fun i=>hAll i (Finset.mem_univ i)⟩
end GeneralMultibrot.ActualPrimitiveFiniteIncomingBranchExtraction

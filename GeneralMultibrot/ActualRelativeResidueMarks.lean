/-
Private general-degree Multibrot. Exact critical-child residue index
and full local return ray-pair marking in an arbitrary physical old
phase. This avoids confusing the relative satellite period q, old
absolute period P, and remaining global characteristic return.
-/
module
public import GeneralMultibrot.ActualCompleteRawStrip
public import GeneralMultibrot.ActualRawStripMarkedLift

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualRawStripMarkedLift
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
noncomputable section
namespace GeneralMultibrot.ActualRelativeResidueMarks
set_option maxHeartbeats 900000

/-- Relative child ℓ in an actual old residue i has remaining global
return consisting of the old residual tail plus exactly q−ℓ−1 old
periods. In particular the critical child ℓ=q−1 has the SAME
remaining absolute tail P−i as the old residue itself. -/
theorem relative_residue_length {P q ℓ i:ℕ} (hP:0<P) (hℓ:ℓ<q) (hi:i<P) :
    ℓ*P+i<q*P∧q*P-(ℓ*P+i)=(q-ℓ-1)*P+(P-i) := by
  have hMul:(ℓ+1)*P≤q*P:=Nat.mul_le_mul_right P (by omega)
  have hStep:(ℓ+1)*P=ℓ*P+P:=by simp [Nat.add_mul]
  have hQ:q=ℓ+1+(q-ℓ-1):=by omega
  have hEq:q*P=(ℓ+1)*P+(q-ℓ-1)*P:=by conv_lhs=>rw [hQ,Nat.add_mul]
  omega

theorem critical_child_relative_residue {P q i:ℕ} (hP:0<P) (hq:2≤q) (hi:i<P) :
    (q-1)*P+i<q*P∧q*P-((q-1)*P+i)=P-i := by
  obtain ⟨h,hEq⟩:=relative_residue_length hP (show q-1<q by omega) hi
  exact ⟨h,by simpa [show q-(q-1)-1=0 by omega] using hEq⟩

/-- Every one of the d actual raw boundary vertices of the true
critical child at physical residue (q−1)P+i maps by the FULL parent
P-return to the shifted divider, and both its actual marked external
rays map to the correctly shifted absolute characteristic pair.
The orientation is unordered, as required by corresponding physical
and normalized complementary sides. -/
theorem critical_child_mark_to_relative_parent_return {d P q i:ℕ} (hd:2≤d)
    (hP:0<P) (hq:2≤q) (hi:i<P) {c a:ℂ} {A B H:ℝ} {C W:Set ℂ}
    (M:MarkedStrip hd c (q*P-((q-1)*P+i)) a A B H C W)
    {b:ℂ} (hb:(criticalIter d c)^[i] a=b)
    {α β:ℝ} (hα:phaseAngle α=(phaseAngle A)^(d^i)) (hβ:phaseAngle β=(phaseAngle B)^(d^i)) :
    (∀ r,(criticalIter d c)^[P] (M.x r)=b)∧
    ∀ r,((phaseAngle (M.L r))^(d^P)=phaseAngle α∧(phaseAngle (M.R r))^(d^P)=phaseAngle β)∨
      ((phaseAngle (M.L r))^(d^P)=phaseAngle β∧(phaseAngle (M.R r))^(d^P)=phaseAngle α) := by
  have hLen: q*P-((q-1)*P+i)=P-i:=(critical_child_relative_residue hP hq hi).2
  refine ⟨?_,?_⟩
  · intro r
    have e:M.x r∈range M.x:=mem_range_self _
    rw [M.filled_fiber] at e
    have hf:(criticalIter d c)^[q*P-((q-1)*P+i)] (M.x r)=a:=e.2
    have hf':(criticalIter d c)^[P-i] (M.x r)=a:=
      (congrArg (fun j:ℕ=>(criticalIter d c)^[j] (M.x r)) hLen.symm).trans hf
    exact intermediate_strip_relative_vertex hi.le hf' hb
  · intro r
    have hL (u:ℂ):u^(d^(P-i))=u^(d^(q*P-((q-1)*P+i))):=
      congrArg (fun j:ℕ=>u^(d^j)) hLen.symm
    have h:((phaseAngle (M.L r))^(d^(P-i))=phaseAngle A∧(phaseAngle (M.R r))^(d^(P-i))=phaseAngle B)∨
      ((phaseAngle (M.L r))^(d^(P-i))=phaseAngle B∧(phaseAngle (M.R r))^(d^(P-i))=phaseAngle A):=by
      rcases M.pair_power r with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact Or.inl ⟨(hL _).trans h1,(hL _).trans h2⟩
      · exact Or.inr ⟨(hL _).trans h1,(hL _).trans h2⟩
    have hFull:=intermediate_strip_relative_phase_lifts hi.le h
    rw [←hα,←hβ] at hFull
    exact hFull

end GeneralMultibrot.ActualRelativeResidueMarks

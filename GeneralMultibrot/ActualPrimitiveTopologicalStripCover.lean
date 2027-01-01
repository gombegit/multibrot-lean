/- Reconstructed true topological universal-strip equivalence
including both uniform lower ideal ends. -/
module
public import GeneralMultibrot.ActualPrimitiveTopologicalReverseLow
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalDeckStrip (UniversalEnd)
open GeneralMultibrot.ActualPrimitiveTopologicalPeripheralLift
open GeneralMultibrot.ActualPrimitiveTopologicalReverseLow
namespace GeneralMultibrot.ActualPrimitiveTopologicalStripCover
theorem actual_topological_cover_strips {Y Y':Set ℂ}{N N':Filter ℂ}
    {P Q F θ ξ:ℂ→ℂ}{h k:ℝ}
    (A:UniversalEnd Y N θ P h)(B:UniversalEnd Y' N' ξ Q k)
    (hY:IsOpen Y)(hY':IsOpen Y')(Fc:ContinuousOn F Y)(Fm:MapsTo F Y Y')
    (hCov:IsCoveringMap Fm.restrict)
    (hEnd:∀O∈N',∃δ>0,∀z∈S h,z.im<δ→F (P z)∈O):
    ∃e:ℤ,∃T R:ℂ→ℂ,e≠0∧ContinuousOn T (S h)∧ContinuousOn R (S k)∧
      MapsTo T (S h) (S k)∧MapsTo R (S k) (S h)∧
      (∀z∈S h,Q (T z)=F (P z))∧(∀z∈S k,F (P (R z))=Q z)∧
      (∀z∈S h,R (T z)=z)∧(∀z∈S k,T (R z)=z)∧
      (∀z∈S h,T (z+1)=T z+e)∧
      (∀η>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<η)∧
      ∀η>0,∃δ>0,∀z∈S k,z.im<δ→(R z).im<η:=by
  obtain ⟨T,R,e,he,Tc,Rc,Tm,Rm,Te,Re,hRT,hTR,Tp,Tlow⟩:=
    actual_topological_cover_forward_low A.af B hY hY' Fc Fm hCov hEnd
  exact ⟨e,T,R,he,Tc,Rc,Tm,Rm,Te,Re,hRT,hTR,Tp,Tlow,
    actual_topological_reverse_low A.af.h_pos B.af.h_pos Tc Rc Tm Rm hRT hTR Tp Tlow⟩
end GeneralMultibrot.ActualPrimitiveTopologicalStripCover

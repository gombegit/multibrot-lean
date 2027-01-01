/- A trivial or one-mark-hop actual fine gap with both endpoints
periodic cannot realize an intrinsic essential coarse class.
The same physical fine island forces the same periodic old host,
and the genuine completed lower-lower path forces the old upper
height to be zero before its translated old mark intervals are
compared. -/
module
public import GeneralMultibrot.ActualALCompleteNoContact
public import GeneralMultibrot.ActualALPeriodicEndpointSlide
public import GeneralMultibrot.CanonicalActualConsecutivePaddedMarks

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualALPeriodicEndpointSlide GeneralMultibrot.ActualALCompleteNoContact
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.CanonicalActualConsecutivePaddedMarks
noncomputable section
namespace GeneralMultibrot.ActualALNoContactHopExclusion
set_option maxHeartbeats 2600000

theorem actual_AL_no_contact_hop_excludes_essential {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {Y Z A M' Kall:Set ℂ}{P Q Q' T U:ℂ→ℂ}{h k l e f:ℝ}{ξ:ℂ→ℂ}
    (E:Endpoint hd c Y Z A M' P Q h k ξ)
    (L:Lift Q Q' k l T U)
    {J K J' K':Set ℝ}(α:ProperIdealPath k 0 e J K)(α':ProperIdealPath l 0 f J' K')
    (hReverse:∀v∈Ioo (0:I) 1,T (α.path v)=α'.path (unitInterval.symm v))
    {a b a' b':ℝ}
    (hC:a∈actualRealRayMarks hd c E.M E.RC∧b∈actualRealRayMarks hd c E.M E.RC∧Disjoint (actualRealRayMarks hd c E.M E.RC) (Ioo a b))
    (hC':e=0→a'∈actualRealRayMarks hd c E.M E.RC∧b'∈actualRealRayMarks hd c E.M E.RC∧Disjoint (actualRealRayMarks hd c E.M E.RC) (Ioo a' b'))
    (hα0:(α.path 0).re∈Ioo a b)(hα'0:(α'.path 0).re∈Ioo a' b')
    (hKind:e=0→T=id)
    (hEssential:e=0→¬((a=a'∧b=b')∨b=a'∨b'=a))
    {p q:ℂ}(γ:Path p q)(hq:q∈E.K)
    (hPhys:∀v∈Ioo (0:I) 1,Q (α.path v)=γ v)
    {a₀ b₀ a₁ b₁:ℝ}{J₀ J₁:Set ℝ}(β:ProperIdealPath h 0 0 J₀ J₁)
    (hβ0:(β.path 0).re∈Ioo a₀ b₀)(hβ1:(β.path 1).re∈Ioo a₁ b₁)
    (hF₀:a₀∈actualRealRayMarks hd c M' E.RF∧b₀∈actualRealRayMarks hd c M' E.RF∧Disjoint (actualRealRayMarks hd c M' E.RF) (Ioo a₀ b₀))
    (hF₁:a₁∈actualRealRayMarks hd c M' E.RF∧b₁∈actualRealRayMarks hd c M' E.RF∧Disjoint (actualRealRayMarks hd c M' E.RF) (Ioo a₁ b₁))
    (hEither:(a₀=a₁∧b₀=b₁)∨b₀=a₁∨b₁=a₀)
    (hFine:∀v∈Ioo (0:I) 1,P (β.path v)=γ v):False:=by
  have he:=actual_AL_no_contact_from_completed_path_old_trivial E.Kcompact E.Knonempty E.Ksub E.AO E.Oopen E.Osc E.Obounded
    E.YK E.ZA E.ZY E.OY E.EC E.C E.F E.RC β α γ hq hFine hPhys
  have hEq:Set.EqOn α.path (fun v=>α'.path (unitInterval.symm v)) (Ioo (0:I) 1):=by
    intro v hv
    simpa[hKind he] using hReverse v hv
  have hClosed:IsClosed {t:I|α.path t=α'.path (unitInterval.symm t)}:=
    isClosed_eq α.path.continuous (α'.path.continuous.comp unitInterval.continuous_symm)
  have hInc:closure (Ioo (0:I) 1)⊆{t:I|α.path t=α'.path (unitInterval.symm t)}:=closure_minimal hEq hClosed
  have h1:α.path 1=α'.path 0:=by
    have hh:=hInc (show (1:I)∈closure (Ioo (0:I) 1) from by rw[closure_Ioo (by norm_num:(0:I)≠1)];simp)
    simpa using hh
  let α₀:ProperIdealPath k 0 e (Ioo a b) (Ioo a' b'):=
    ⟨α.path,α.interior,⟨hα0,α.start.2⟩,⟨h1.symm ▸ hα'0,α.finish.2⟩⟩
  let β₀:ProperIdealPath h 0 0 (Ioo a₀ b₀) (Ioo a₁ b₁):=
    ⟨β.path,β.interior,⟨hβ0,β.start.2⟩,⟨hβ1,β.finish.2⟩⟩
  have hResult:=actual_AL_completed_no_contact_nonessential hd hc E.Kcompact E.Knonempty E.Acompact E.Kfilled E.Afilled E.Ksub
    E.Oopen E.Osc E.Obounded E.AO E.YK E.ZA E.ZY E.OY E.OZ E.EC E.EF E.C E.F E.RC E.RF
    E.MK E.MM E.finiteRays E.nonemptyRays E.occupied hF₀ hF₁ hC (hC' he) β₀ α₀ γ hq hFine hPhys hEither
  exact hEssential he hResult.2

end GeneralMultibrot.ActualALNoContactHopExclusion

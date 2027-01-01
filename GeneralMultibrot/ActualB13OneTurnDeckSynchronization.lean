/- Once actual logarithmic lifts of paired physical exterior
rays have been ordered in the same ONE turn, their equal model
unit phases force the SAME integer correction at every mark.
The integer is fixed by the one shared genuine reference ray. -/
module
public import GeneralMultibrot.ActualCoLandingPeriod
@[expose] public section
open Set
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
namespace GeneralMultibrot.ActualNormalizedFilledEnd

theorem actual_one_turn_shared_deck {ι:Type*}(a b:ι→ℝ)(i₀:ι)
    (hA:∀i,a i∈Ico (a i₀) (a i₀+1))
    (hB:∀i,b i∈Ico (b i₀) (b i₀+1))
    (hEq:∀i,phaseAngle (a i)=phaseAngle (b i)):
    ∃k:ℤ,∀i,a i=b i+k:=by
  obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 (hEq i₀)
  refine ⟨k,?_⟩
  intro i
  obtain ⟨l,hl⟩:=phaseAngle_eq_iff.1 (hEq i)
  have h1:(-1:ℝ)<(l:ℝ)-(k:ℝ):=by linarith[(hA i).1,(hB i).2]
  have h2:(l:ℝ)-(k:ℝ)<1:=by linarith[(hA i).2,(hB i).1]
  have h1':(-1:ℤ)<l-k:=by exact_mod_cast h1
  have h2':l-k<1:=by exact_mod_cast h2
  have he:l=k:=by omega
  simpa only[he] using hl

end GeneralMultibrot.ActualNormalizedFilledEnd

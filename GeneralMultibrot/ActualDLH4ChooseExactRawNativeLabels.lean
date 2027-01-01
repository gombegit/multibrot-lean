/- Select all native numeric labels from the literal raw
canonical proper middles before positive split. Their real
values are uniquely fixed by the actual strip transports;
no leafwise deck normalization is permitted. -/
module
public import GeneralMultibrot.ActualDLH4LiteralTwoDepthNativeDecision
public import GeneralMultibrot.ActualDLH4OrdinaryBand
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualDLLaggedPhysicalRecord
open GeneralMultibrot.CanonicalActualALCoverPinning
namespace GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
set_option autoImplicit false

theorem actual_H4_choose_exact_raw_native_labels
    {ι κ J:Type*}{YS YT:Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    {HT:Sys YT N' Q k}{a:Arc P h}{b:Arc Q k}{F:ℂ→ℂ}
    (C:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    (M:MarkedFlower HT b)(x:J→ℝ)(hx:∀j,x j∈Ioo 0 (M.R.W-2))
    {v:J→ℝ→ℂ}{s:J→ℝ}
    (Mid:∀j,LiteralLaggedMiddle (N:=N) (YS:=YS) (v:=v j) C M (s j))
    {Es Eg Et Ep:ℝ→ℝ}(hEs:Surjective Es)(hEt:Surjective Et):
    ∃u X η:J→ℝ,∀j,M.lower (u j)=x j+1∧Es (X j)=Eg (u j)∧
      Et (η j)=Ep ((Mid j).β.path 0).re:=by
  classical
  have hU:∀j:J,∃u:ℝ,M.lower u=x j+1:=by
    intro j
    obtain ⟨u,hu,_⟩:=GeneralMultibrot.ActualDLRealAttachment.actual_marked_lower_at_rect_position M
      (show x j+1∈Ioo 0 M.R.W from ⟨by linarith [(hx j).1],by linarith [(hx j).2]⟩)
    exact ⟨u,hu⟩
  choose u hu using hU
  choose X hX using fun j:J=>hEs (Eg (u j))
  choose η hη using fun j:J=>hEt (Ep ((Mid j).β.path 0).re)
  exact ⟨u,X,η,fun j=>⟨hu j,hX j,hη j⟩⟩

end GeneralMultibrot.ActualDLDoubleSewnPriorRegistry

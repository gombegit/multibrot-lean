/- The exact raw proper path and affine endpoints are retained
when packaging a LiteralLaggedMiddle. Thus the already pinned
literal target rectangle is the actual source of the projected
near contact, even at an initial split equal to zero. -/
module
public import GeneralMultibrot.ActualB13LiteralMiddleFromFixedGapPrefixExact
public import GeneralMultibrot.ActualB13H4SelectedRawFamilyInclusionPin
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualALCoverPinning GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualDLLaggedPhysicalRecord GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.CanonicalJointOpenLift (linePt)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option autoImplicit false

theorem actual_H4_exact_raw_middle_pin_to_transport
    {ι κ:Type*}{YS YT:Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}{a:Arc P h}{b:Arc Q k}
    {F:ℂ→ℂ}(C:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    {HT:Sys YT N' Q k}(M:MarkedFlower HT b)
    {v:ℝ→ℂ}{st:I×I}
    (π:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    (Mid:LiteralLaggedMiddle (N:=N) (YS:=YS) (a:=a) (v:=v) C M (st.1:ℝ))
    (hπ:Mid.β=π)(ht:Mid.t=(st.2:ℝ))
    {x:ℝ}{Jg U:ℂ→ℂ}
    (hPin:∀r∈Ioo (0:I) 1,Jg (π.path r)=
      M.R.Φ (linePt x (((st.1:ℝ)+(r:ℝ)*((st.2:ℝ)-(st.1:ℝ))) )+1)):
    (∀r∈Ioo (0:ℝ) 1,U (Jg ((actualProperPath Mid.β).extend r))=
      U (M.R.Φ (linePt x ((st.1:ℝ)+r*(Mid.t-(st.1:ℝ)))+1)))∧
    (st.1=0→∀r∈Ioo (0:ℝ) 1,U (Jg ((actualProperPath Mid.β).extend r))=
      U (M.R.Φ (linePt x (r*Mid.t)+1))) :=by
  have hAll:∀r∈Ioo (0:ℝ) 1,U (Jg ((actualProperPath Mid.β).extend r))=
      U (M.R.Φ (linePt x ((st.1:ℝ)+r*(Mid.t-(st.1:ℝ)))+1)):=by
    intro r hr
    rw[hπ,Path.extend_apply _ ⟨hr.1.le,hr.2.le⟩,ht]
    exact congrArg U (hPin ⟨r,hr.1.le,hr.2.le⟩ hr)
  refine ⟨hAll,?_⟩
  intro hz r hr
  simpa only [hz, show ((0:I):ℝ) = 0 from rfl, zero_add, sub_zero] using hAll r hr

end GeneralMultibrot.ActualNormalizedFilledEnd

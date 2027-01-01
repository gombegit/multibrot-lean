/- Raw H4 start-contact exclusion implies the actual positive
prefix parameter. This is the exact physical assembly step
before any second-sewn prefix is materialized. Source only. -/
module
public import GeneralMultibrot.ActualDLRawLongZeroExclusion
public import GeneralMultibrot.ActualDLRawSpiralZeroExclusion
public import GeneralMultibrot.ActualALSelectedRawPhysicalPrefix
@[expose] public section
noncomputable section
open Set Function Topology Complex unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualALMeasuredSelection
namespace GeneralMultibrot.ActualDLRealAttachment
set_option autoImplicit false

/-- The actual raw selected first contact outside the original
base cannot occur at the actual initial time. The filled cap Q
identifies the true embedded starting compact point. -/
theorem actual_H4_raw_positive_split_of_off_base
    {Y K B:Set ℂ}(A:FilledEnd Y K)(hB:B⊆K)
    (v:C(I,ℂ)){p:ℂ}(hp:p∈B)(h0:v 0=A.H p)(st:I×I)
    (hoff:A.Q (v st.1)∉B):
    0<(st.1:ℝ):=by
  by_contra! hn
  have h:st.1=(0:I):=Subtype.ext (le_antisymm hn st.1.property.1)
  rw [h,h0,show A.Q (A.H p)=p from A.QH (A.KV (hB hp))] at hoff
  exact hoff hp

/-- Raw zero exclusion from the genuine spiral order
contradiction likewise yields a positive split; no altered
gap or relabeled original vertical is needed. -/
theorem actual_H4_raw_positive_split_of_zero_impossible
    (st:I×I)(hZero:st.1=0→False):0<(st.1:ℝ):=by
  by_contra! hn
  exact hZero (Subtype.ext (le_antisymm hn st.1.property.1))

end GeneralMultibrot.ActualDLRealAttachment

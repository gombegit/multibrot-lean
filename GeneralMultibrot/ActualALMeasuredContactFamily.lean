/- Recovery reconstruction: actual original marked partial leaves
with the literal measurable rational escape windows provide the
full finite contact registry and the exact trimmed raw contact
family. Only true good-interval and finite contour intersections
(from actual maximal lifting and Sard) are supplied. -/
module
public import GeneralMultibrot.ActualALWindowCutChoice
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.RouteOrder
open GeneralMultibrot.ActualALContactStrata GeneralMultibrot.ActualALWindowCutChoice
open GeneralMultibrot.ActualALCompactContactRegistry GeneralMultibrot.ActualALRawContactRead
open GeneralMultibrot.ActualALEscapeWindowRegistry
namespace GeneralMultibrot.ActualALMeasuredContactFamily
set_option maxHeartbeats 3600000
variable {m n:ℕ}{X:Fin m→ℝ}{q:Fin m→ℂ→ℂ}{f:ℂ→ℂ}{D:Set ℂ}
variable (L:∀i,MarkedInitialLift (X i) (q i) f D)
variable (A:Arch ℂ (Option (Fin n)))(Prim:Finset (Fin n))
variable {Λ:Type}[MeasurableSpace Λ]
variable (idx:Λ→Fin m)(x:Λ→ℝ)(hidx:Measurable idx)(hx:Measurable x)
variable (u:ℕ→ℚ×ℚ)(k:Λ→ℕ)(hk:Measurable k)
variable (hL:∀ℓ,lo u k ℓ∈Ioo (0:ℝ) 1)(hR:∀ℓ,hi u k ℓ∈Ioo (0:ℝ) 1)
variable (hLR:∀ℓ,lo u k ℓ<hi u k ℓ)
variable (hGood:∀ℓ,∀s∈Icc (lo u k ℓ) (hi u k ℓ),linePt (x ℓ) s∈(L (idx ℓ)).Good)
variable (hF:∀ℓ,{s∈Icc (lo u k ℓ) (hi u k ℓ)|g L idx x ℓ s∈boundarySet A}.Finite)
variable (hStart:∀ℓ,∃i∈Prim,g L idx x ℓ (lo u k ℓ)∈A.isle (some i))
variable (hEnd:∀ℓ,g L idx x ℓ (hi u k ℓ)∈A.isle none)

def fullContacts:FullContacts A Prim (Λ:=Λ) where
  g:=g L idx x
  eval:=actual_g_meas L idx x hidx hx
  l:=lo u k
  r:=hi u k
  low:=hL
  high:=hR
  lt:=hLR
  cont:=fun ℓ=>(L (idx ℓ)).actual_partial_lift_open_holomorphic.2.2.1.continuousOn.comp
    (linePt_continuous (x ℓ)).continuousOn (hGood ℓ)
  N:=count L A idx x u k hF
  count:=actual_full_count_meas L A idx x hidx hx u k hk hGood hF
  t:=sorted L A idx x u k hF
  time:=actual_full_sorted_meas L A idx x hidx hx u k hk hGood hF
  sorted:=fun ℓ i j h1 h2=>actual_sorted_mono L A idx x u k hF ℓ h1 h2
  exact:=fun ℓ j hj=>actual_sorted_exact L A idx x u k hF ℓ hj
  all:=actual_sorted_all L A idx x u k hF
  start:=hStart
  finish:=hEnd

include hL hR hLR hGood hF hStart hEnd hidx hx hk in
theorem actual_measured_contact_family:
    ∃C:ContactData A (Λ:=Λ),C.g=g L idx x∧
      (∀ℓ,Icc (C.t 0 ℓ) (C.t (C.N ℓ) ℓ)⊆Icc (lo u k ℓ) (hi u k ℓ))∧
      (∀ℓ,∃i∈Prim,C.g ℓ (C.t 0 ℓ)∈A.isle (some i))∧
      (∀ℓ,C.g ℓ (C.t (C.N ℓ) ℓ)∈A.isle none)∧
      (∀ℓ y,y∈Ioo (C.t 0 ℓ) (C.t (C.N ℓ) ℓ)→∀i∈Prim,C.g ℓ y∉A.isle (some i))∧
      (∀ℓ y,y∈Icc (C.t 0 ℓ) (C.t (C.N ℓ) ℓ)→C.g ℓ y∈A.isle none→y=C.t (C.N ℓ) ℓ):=
  actual_measured_trim A Prim (fullContacts L A Prim idx x hidx hx u k hk hL hR hLR hGood hF hStart hEnd)
end GeneralMultibrot.ActualALMeasuredContactFamily

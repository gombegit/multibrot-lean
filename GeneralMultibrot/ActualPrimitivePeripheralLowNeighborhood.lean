/- Actual canonical low strip images selected inside prescribed
physical marked neighborhoods after the fixed plane compression. -/
module
public import GeneralMultibrot.ActualPrimitivePeripheralCompressedSystem
public import GeneralMultibrot.ActualPrimitivePeripheralLoopLift
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalQuadCore (S S_mono)
open GeneralMultibrot.ActualPrimitivePeripheralLoopLift
open GeneralMultibrot.ActualPrimitivePeripheralCompressedSystem
namespace GeneralMultibrot.ActualPrimitivePeripheralLowNeighborhood
set_option maxHeartbeats 1700000
local notation "B"=>ball (0:ℂ) 1
local notation "I₀"=>unitInterval

theorem C_open: IsOpenMap C:=isOpen_ball.isOpenMap_subtype_val.comp e.isOpenMap

variable {n:ℕ}(D:Fin n→Set ℂ)
variable {P:Option (Fin n)→ℂ→ℂ}{h:Option (Fin n)→ℝ}
variable (H:Sys (physicalDomain B (fun i=>C ''D i)) (physicalF B (fun i=>C ''D i)) P h)
variable (Ex:EndExhaustion (U:=B) (K:=fun i=>C ''D i) P h)

structure Low (i:Fin n)(O:Set ℂ) where
  δ:ℝ
  pos:0<δ
  le:δ≤h (some i)
  V:Set ℂ
  openV:IsOpen V
  coreV:D i⊆V
  onto:∀z∈V∩(⋃j,D j)ᶜ,C z∈P (some i) ''S δ
  inside:P (some i) ''S δ⊆C ''O
  lift:∀a:C(I₀,ℂ),(∀t,a t∈P (some i) ''S δ)→a 1=a 0→
    ∃α:C(I₀,ℂ),∃m:ℤ,(∀t,α t∈S δ)∧(∀t,P (some i) (α t)=a t)∧α 1=α 0+m

include H Ex in
theorem actual_end_low (hY:IsOpen (physicalDomain B (fun i=>C ''D i)))(i:Fin n){O:Set ℂ}(hO:IsOpen O)(hDO:D i⊆O):
    Nonempty (Low D (P:=P) (h:=h) i O):=by
  obtain ⟨ε,hε,hεh,hLift⟩:=actual_low_loop_lift (H.af (some i)) hY
  have hN:C ''O ∈ physicalF B (fun i=>C ''D i) (some i):=by
    change C ''O∈𝓝ˢ (C ''D i)
    exact (C_open _ hO).mem_nhdsSet.mpr (image_mono hDO)
  obtain ⟨η,hη,hInside⟩:=(H.af (some i)).low _ hN
  let δ:=min ε η
  have hδ:0<δ:=lt_min hε hη
  have hδh:δ≤h (some i):=(min_le_left _ _).trans hεh
  obtain ⟨V,hV,hDV,hOnto⟩:=Ex.inner i δ hδ
  let W:=C ⁻¹' V
  refine ⟨⟨δ,hδ,hδh,W,hV.preimage C_cont,?_,?_,?_,hLift δ hδ (min_le_left _ _)⟩⟩
  · intro z hz;exact hDV (mem_image_of_mem C hz)
  · intro z hz;exact hOnto ⟨hz.1,(actual_compressed_exterior D z).mp hz.2⟩
  · rintro z ⟨w,hw,rfl⟩
    exact hInside w (S_mono hδh hw) (hw.2.trans_le (min_le_right _ _))

end GeneralMultibrot.ActualPrimitivePeripheralLowNeighborhood
#print axioms GeneralMultibrot.ActualPrimitivePeripheralLowNeighborhood.actual_end_low

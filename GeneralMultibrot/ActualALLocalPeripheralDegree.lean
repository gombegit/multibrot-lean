/- Recovery reconstruction: exact local peripheral deck degree is at
most the genuine physical regular fiber in an arbitrary open buffer
of the compact source core. -/
module
public import GeneralMultibrot.CanonicalActualALCoverPinning
public import GeneralMultibrot.CanonicalActualPeripheralFiberCount
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualALCoverPinning
namespace GeneralMultibrot.ActualALLocalPeripheralDegree
set_option maxHeartbeats 1700000

theorem actual_local_peripheral_degree {X X' C O:Set ℂ}{N:Filter ℂ}{P Q F:ℂ→ℂ}{h k:ℝ}{D:ℕ}
    (A:AF X (𝓝ˢ C) P h)(B:AF X' N Q k)
    (Cov:MarkedCoverIso P Q F h k)(hO:IsOpen O)(hCO:C⊆O)
    (hBudget:∀y∈X',{z:ℂ|z∈X∩O∧F z=y}.encard≤D):
    Cov.e.toNat≤D:=by
  obtain ⟨s,hs,hLow⟩:=A.low O (hO.mem_nhdsSet.2 hCO)
  have hR:∀z∈S k,F (P (Cov.R z))=Q z:=by
    intro z hz
    rw[←Cov.phys _ (Cov.Rm hz),Cov.TR _ hz]
  obtain ⟨τ,hτ,hτh,hτs,δ,hδ,hCount⟩:=
    actual_peripheral_deck_eq_physical_fiber Cov.ep A B Cov.Tm Cov.Rm Cov.RT Cov.TR Cov.phys hR Cov.per Cov.low Cov.rlow s hs
  let w:ℂ:=(min δ k/2:ℝ)*I
  have hm:0<min δ k:=lt_min hδ B.h_pos
  have hw:w∈S k:=by
    simp only[S,w,mem_setOf_eq,Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.ofReal_im,Complex.I_re,mul_one,mul_zero,add_zero]
    exact ⟨half_pos hm,(half_lt_self hm).trans_le (min_le_right _ _)⟩
  have hwδ:w.im<δ:=by simpa[w] using (half_lt_self hm).trans_le (min_le_left _ _)
  let Z:={v:ℂ|v∈P '' S τ∧F v=Q w}
  let E:={z:ℂ|z∈X∩O∧F z=Q w}
  have hE:Z⊆E:=by
    rintro _ ⟨⟨z,hz,rfl⟩,he⟩
    have hzH:z∈S h:=S_mono hτh.le hz
    exact ⟨⟨A.maps hzH,hLow z hzH (hz.2.trans hτs)⟩,he⟩
  have hBound:=hBudget _ (B.maps hw)
  have hZ:Z.ncard=Cov.e.toNat:=hCount w hw hwδ
  have hLe:Z.encard≤D:=(encard_le_encard hE).trans hBound
  have hn:Z.ncard≤D:=(Set.encard_le_coe_iff_finite_ncard_le.mp hLe).2
  exact hZ ▸ hn

end GeneralMultibrot.ActualALLocalPeripheralDegree

/- Exact model transport of the full selected inflated bush.
The physical whole-phase saturation gives K∩F⁻¹'B. On the
entire closed actual hybrid phase this is literally the model
FULL inverse of the child bouquet, because filled Julia is
completely invariant. Thus the model zero-bin noncut theorem
transfers to the actual selected physical bush. -/
module
public import GeneralMultibrot.ActualDLReferenceWholePhaseSaturation
@[expose] public section
open Set Function Topology
open GeneralMultibrot
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1500000

theorem actual_H4_full_model_bush_preimage {d s:ℕ}(hd:2 ≤ d){a:ℂ}
    {K B T B':Set ℂ}(H:ℂ≃ₜℂ)
    (hHK:H ''K=filledJuliaSet d a)(hBK:B⊆K)(hHB:H ''B=B')
    {F:ℂ → ℂ}(hF:∀z∈K,H (F z)=(criticalIter d a)^[s] (H z))
    (hT:T=K∩F⁻¹'B):
    H ''T=((criticalIter d a)^[s])⁻¹'B':=by
  have hB'K:B'⊆filledJuliaSet d a:=by rw [←hHB,←hHK];exact image_mono hBK
  apply subset_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    have hz':z∈K∩F⁻¹'B:=hT ▸ hz
    change (criticalIter d a)^[s] (H z)∈B'
    rw [←hF _ hz'.1,←hHB]
    exact mem_image_of_mem _ hz'.2
  · intro z hz
    have hPre:∀n:ℕ,((criticalIter d a)^[n])⁻¹'filledJuliaSet d a=filledJuliaSet d a:=by
      intro n;induction n with
      | zero=>simp
      | succ n ih=>rw [iterate_succ',preimage_comp,preimage_filledJuliaSet hd,ih]
    have hzK:z∈filledJuliaSet d a:=hPre s ▸ (show z∈((criticalIter d a)^[s])⁻¹'filledJuliaSet d a from hB'K hz)
    obtain ⟨w,hw,rfl⟩:=hHK.symm ▸ hzK
    have hFw:H (F w)∈B':=by rw [hF _ hw];exact hz
    obtain ⟨v,hv,he⟩:=hHB.symm ▸ hFw
    have hvF:F w∈B:=(H.injective he) ▸ hv
    have hwT:w∈T:=by rw [hT];exact ⟨hw,hvF⟩
    exact mem_image_of_mem _ hwT

/-- Actual full connected inverse bush agrees with the unique
model connected component. Genuine model noncut then implies
actual physical noncut by the FULL homeomorphic image, not
just a map on the two ray landing vertices. -/
theorem actual_H4_model_bush_noncut_transport {d s:ℕ}{a:ℂ}
    {T B':Set ℂ}(H:ℂ≃ₜℂ)(hTc:IsPreconnected T)
    (hImg:H ''T=((criticalIter d a)^[s])⁻¹'B')
    {z w:ℂ}(hz:((criticalIter d a)^[s]) z∈B')
    (hNC:IsPreconnected (connectedComponentIn (((criticalIter d a)^[s])⁻¹'B') z\{w})):
    IsPreconnected (T\{H.symm w}):=by
  have hM:IsPreconnected (((criticalIter d a)^[s])⁻¹'B'):=hImg ▸ hTc.image _ H.continuous.continuousOn
  have hEq:connectedComponentIn (((criticalIter d a)^[s])⁻¹'B') z=((criticalIter d a)^[s])⁻¹'B':=
    subset_antisymm (connectedComponentIn_subset _ _) (hM.subset_connectedComponentIn hz (subset_refl _))
  rw [hEq,←hImg] at hNC
  have h:=hNC.image H.symm H.symm.continuous.continuousOn
  convert h using 1
  rw [Set.image_sdiff H.symm.injective,←image_comp]
  simp

end GeneralMultibrot.ActualDLRealAttachment

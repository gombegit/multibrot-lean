/- The one calibrated full inverse defines every intermediate
physical band lift without independent branch choices. A genuine
interior limit at each raw endpoint and the true cap force that
intermediate lift into the common old-host normalization. -/
module
public import GeneralMultibrot.ActualPhysicalSheetHostPin
public import GeneralMultibrot.ActualPhysicalInverseIterates
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalHyperbolic GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2000000

theorem actual_raw_phase_sheet_chain {Y K Ω X:Set ℂ}(B:FilledEnd Y K)(hYK:Y⊆Kᶜ)
    {b:ℂ}(D:DiskCoordinates B.D b){p:ℂ→ℂ}(hp:Univ X p)(hX:X⊆ball (0:ℂ) 1)
    {g:ℂ→ℂ}(hΩ:IsOpen Ω)(hKΩ:K⊆Ω)
    (hgd:DifferentiableOn ℂ g Ω)(hgm:MapsTo g Ω (ball 0 1))
    (hge:∀z∈Ω,B.Q (D.φ (g z))=z)(hCap:∀a∈K,g a=D.ψ (B.H a))
    {F G:ℂ→ℂ}(hFc:Continuous F)
    (hGd:DifferentiableOn ℂ G (ball 0 1))(hGm:MapsTo G (ball 0 1) (ball 0 1))(hG0:G 0=0)
    (hBack:∀z∈ball (0:ℂ) 1,F (B.Q (D.φ (p (G z))))=B.Q (D.φ (p z)))
    {E:Type*}[TopologicalSpace E]{C:Set E}(hC:IsPreconnected C)
    {u w:E→ℂ}(huc:ContinuousOn u C)(hum:MapsTo u C (ball 0 1))
    (hwc:ContinuousOn w C){q:ℕ}
    (hFull:∀z∈C,B.Q (D.φ (p ((G^[q]) (u z))))=w z)
    {ι:Type*}{l:Filter ι}[l.NeBot]{γ:ι→E}{u₀ a:ℂ}
    (hγ:∀ᶠ t in l,γ t∈C)(hu₀:u₀∈ball (0:ℂ) 1)
    (hUL:Tendsto (u∘γ) l (𝓝 u₀))(hWL:Tendsto (w∘γ) l (𝓝 a)):
    ∀j≤q,MapsTo ((F^[j])∘w) C Ω→(F^[j]) a∈K→
      (∀z∈C,p ((G^[q-j]) (u z))=g ((F^[j]) (w z)))∧
      Tendsto (fun t=>(G^[q-j]) (u (γ t))) l (𝓝 ((G^[q-j]) u₀)):=by
  intro j hj hWj ha
  let R:=B.Q∘D.φ∘p
  let u_j: E→ℂ:=(G^[q-j])∘u
  let w_j: E→ℂ:=(F^[j])∘w
  obtain ⟨hGj,hGjm,_,_⟩:=actual_physical_inverse_iterate (R:=R) hGd hGm hG0 hBack (q-j)
  have hu_jc:ContinuousOn u_j C:=hGj.continuousOn.comp huc hum
  have hu_jm:MapsTo u_j C (ball 0 1):=hGjm.comp hum
  have hw_jc:ContinuousOn w_j C:=(hFc.iterate _).continuousOn.comp hwc (mapsTo_univ _ _)
  have hPhys:∀z∈C,B.Q (D.φ (p (u_j z)))=w_j z:=by
    intro z hz
    have H:=actual_physical_inverse_intermediate (R:=R) hGd hGm hG0 hBack hj (hum hz)
    change R ((G^[q-j]) (u z))=(F^[j]) (w z)
    rw[H]
    exact congrArg (F^[j]) (hFull _ hz)
  have hu_j0:(G^[q-j]) u₀∈ball (0:ℂ) 1:=hGjm hu₀
  have hu_jL:Tendsto (u_j∘γ) l (𝓝 ((G^[q-j]) u₀)):=
    (hGj.differentiableAt (isOpen_ball.mem_nhds hu₀)).continuousAt.tendsto.comp hUL
  have hw_jL:Tendsto (w_j∘γ) l (𝓝 ((F^[j]) a)):=(hFc.iterate _).continuousAt.tendsto.comp hWL
  exact ⟨actual_physical_sheet_host_pin B hYK D hp hX hΩ hKΩ hgd hgm hge hCap
    hC hu_jc hu_jm hw_jc hWj hPhys hγ hu_j0 ha hu_jL hw_jL,hu_jL⟩

end GeneralMultibrot.ActualNormalizedFilledEnd

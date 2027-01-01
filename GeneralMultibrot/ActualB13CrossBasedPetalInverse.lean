/- Actual normalized cross-phase inverse on the small chosen
petal rings. The physical relation supplies the normalized
projection by regularity, then one-hole comparison gives
injectivity on the actual selected lift image.
Reconstructed unverified physical adapter. -/
module
public import GeneralMultibrot.ActualB13BasedPetalInverseInjectivity
public import GeneralMultibrot.ActualB13LocalProjectedInverseGerm
public import GeneralMultibrot.ActualFineReturnPeripheralDegree
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualLocalInnerEndTransport GeneralMultibrot.ActualFineReturnPeripheralDegree
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000
local notation "𝔻" => ball (0:ℂ) 1

theorem actual_cross_based_petal_inverse_from_physical
    {Y₀ Q₀ K₀ Yᵢ Qᵢ Kᵢ:Set ℂ}{p₀ P₀ pᵢ Pᵢ:ℂ→ℂ}{h₀ hᵢ:ℝ}
    (M₀:BasedPetalMark Y₀ Q₀ K₀ p₀ P₀ h₀)
    (Mᵢ:BasedPetalMark Yᵢ Qᵢ Kᵢ pᵢ Pᵢ hᵢ)
    (hp₀:Univ Y₀ p₀)(hY₀:Y₀⊆𝔻)
    {F bᵢ Kmap σ:ℂ→ℂ}
    (hFd:DifferentiableOn ℂ F 𝔻)
    (hKd:DifferentiableOn ℂ Kmap 𝔻)(hKm:MapsTo Kmap 𝔻 𝔻)(hK0:Kmap 0=0)
    (hReg:∀z∈𝔻,deriv (bᵢ∘pᵢ) z≠0)
    (hPhys:∀z∈𝔻,F (p₀ (Kmap z))=bᵢ (pᵢ z))
    (hσd:DifferentiableOn ℂ σ Mᵢ.W)(hσi:InjOn σ Mᵢ.W)
    (hKᵢ:Kᵢ⊆Mᵢ.W)(hCap:MapsTo σ Kᵢ K₀)
    (hσm:MapsTo σ (Mᵢ.W\Kᵢ) (M₀.W\K₀))
    (hσPhys:∀z∈Mᵢ.W\Kᵢ,F (σ z)=bᵢ z)
    (hAnchor:σ (pᵢ 0)=p₀ 0):
    InjOn Kmap ((Mᵢ.L.T'∘Mᵢ.R.T) '' S Mᵢ.A.h):=by
  let U:=M₀.L.T'∘M₀.R.T
  let V:=Mᵢ.L.T'∘Mᵢ.R.T
  let R:=p₀∘Kmap
  obtain ⟨hVd,hVm,hVi,hVP,hV0,_⟩:=actual_based_petal_ring_lift_injective Mᵢ
  have hRd:DifferentiableOn ℂ R 𝔻:=hp₀.diff.comp hKd hKm
  have hRm:MapsTo R 𝔻 𝔻:=fun z hz=>hY₀ (hp₀.maps (hKm hz))
  let w:=σ∘Mᵢ.A.P
  have hwc:ContinuousOn w (S Mᵢ.A.h):=hσd.continuousOn.comp Mᵢ.A.chart.af.diff.continuousOn
    (fun z hz=>(Mᵢ.A.chart.af.maps hz).1)
  have hProj:∀z∈S Mᵢ.A.h,F (w z)=(bᵢ∘pᵢ) (V z):=by
    intro z hz
    change F (σ (Mᵢ.A.P z))=bᵢ (pᵢ (V z))
    rw[hσPhys _ (Mᵢ.A.chart.af.maps hz),hVP _ hz]
  have hPin:R (V Mᵢ.a)=w Mᵢ.a:=by
    change p₀ (Kmap (V Mᵢ.a))=σ (Mᵢ.A.P Mᵢ.a)
    rw[show V Mᵢ.a = 0 from hV0,hK0,Mᵢ.pa,hAnchor]
  have hNorm:=actual_local_projected_inverse_germ (convex_S Mᵢ.A.h).isPreconnected hFd hRd hRm
    hReg hPhys hVd.continuousOn hVm hwc hProj Mᵢ.ma hPin
  have hEnd:=actual_local_physical_cover_end_approach Mᵢ.openW sdiff_subset hKᵢ
    hσd.continuousOn hCap Mᵢ.A.chart.af
  have hLoc:∃τ>0,InjOn σ (Mᵢ.A.P ''S τ):=by
    refine ⟨Mᵢ.A.h/2,half_pos Mᵢ.A.chart.af.h_pos,hσi.mono ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (Mᵢ.A.chart.af.maps (CanonicalIdeal.half_sub Mᵢ.A.chart.af.h_pos hz)).1
  obtain ⟨E⟩:=actual_inner_end_transport_from_local_injectivity Mᵢ.A.chart M₀.A.chart
    (hσd.mono sdiff_subset) hσm hEnd hLoc
  exact actual_based_inverse_injective_on_one_petal M₀ Mᵢ hp₀ (hσi.mono sdiff_subset) E
    hKd hKm hK0 hAnchor (fun z hz=>by change R (V z)=w z;exact hNorm hz)

end GeneralMultibrot.ActualNormalizedFilledEnd

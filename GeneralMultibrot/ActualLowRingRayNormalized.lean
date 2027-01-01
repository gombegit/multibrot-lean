/- On the true lower end of the filled normalized ordinary ring,
physical ray projection is sufficient to recover its actual normalized
image. Other sheets of the global projection are excluded by the
verified local full host, rather than by a false global injectivity. -/
module
public import GeneralMultibrot.ActualCrossOuterRayGerm
public import GeneralMultibrot.ActualPhysicalSheetTurn
public import GeneralMultibrot.ActualOuterAccessPathCalibration
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.DynamicalRays GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2400000

theorem actual_low_ring_ray_is_normalized_ray {d:ℕ}(hd:2≤d){c a:ℂ}
    {Y K:Set ℂ}(B:FilledEnd Y K)(ha:a∈K){b:ℂ}(D:DiskCoordinates B.D b)
    (Q:RingCoordinates (ball (0:ℂ) 1) (D.ψ '' B.C))
    {θ:ℝ}(hθ:θ∈landingAngles d hd c a){γ:ℝ→ℂ}
    (hγ:∀ᶠ t in 𝓝[>]0,γ t∈S Q.h)
    (hLow:∀ε>0,∀ᶠ t in 𝓝[>]0,(γ t).im<ε)
    {σ:ℝ→ℝ}(hσ:Tendsto σ (𝓝[>]0) (𝓝[>]0))
    (hPhysical:∀ᶠ t in 𝓝[>]0,B.Q (D.φ (Q.P (γ t)))=physicalStrip hd c (σ t,θ)):
    ∀ᶠ t in 𝓝[>]0,Q.P (γ t)=D.ψ (B.H (landedPhysicalRay hd c a θ (σ t))):=by
  let O:=D.ψ '' (B.H '' B.V)
  have hO:IsOpen O:=TauCeti.isOpen_image_of_differentiableOn_of_injOn
    (B.H.isOpenMap _ B.Vjordan.isOpen) (D.ψd.mono B.HV) (D.ψb.injOn.mono B.HV)
  have hOC:D.ψ '' B.C⊆O:=image_mono (B.HC ▸ image_mono B.KV)
  have hOinj:InjOn (B.Q ∘ D.φ) O:=by
    rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩ _ ⟨_,⟨v,hv,rfl⟩,rfl⟩ he
    change B.Q (D.φ (D.ψ (B.H u)))=B.Q (D.φ (D.ψ (B.H v))) at he
    rw[D.left _ (B.HV (mem_image_of_mem _ hu)),D.left _ (B.HV (mem_image_of_mem _ hv))] at he
    have he':u=v:=(B.QH hu).symm.trans (he.trans (B.QH hv))
    rw[he']
  obtain ⟨ε,hε,hLowO⟩:=Q.chart.af.low O (hO.mem_nhdsSet.2 hOC)
  have hLand:Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>]0) (𝓝 a):=by
    simpa only[physicalStrip_eq_angle_ray,landingAngles,mem_ofPred_eq] using hθ
  have hRayV:∀ᶠ t in 𝓝[>]0,physicalStrip hd c (σ t,θ)∈B.V:=
    (hLand.comp hσ) (B.Vjordan.isOpen.mem_nhds (B.KV ha))
  have hProj:=hσ (actual_normalized_ray_projection_germ hd B ha D hθ)
  filter_upwards[hγ,hLow ε hε,hRayV,hProj,hPhysical,hσ self_mem_nhdsWithin] with t ht htLow htV htP hp htσ
  have hPos:0<σ t:=htσ
  have hκ:landedPhysicalRay hd c a θ (σ t)=physicalStrip hd c (σ t,θ):=by
    simp[landedPhysicalRay,hPos.ne']
  apply hOinj (hLowO _ ht htLow) ?_ ?_
  · exact mem_image_of_mem _ (mem_image_of_mem _ (hκ.symm ▸ htV))
  · exact hp.trans htP.symm


/-- Direct physical child-side round calibration. A true parent's low
marked path and positive nested link give the exact child normalized
ray; one literal integer then pins the SAME child's based access. -/
theorem actual_nested_physical_ray_access_calibration {d:ℕ}(hd:2≤d){c a:ℂ}
    {Y K:Set ℂ}(B:FilledEnd Y K)(ha:a∈K){b:ℂ}(D:DiskCoordinates B.D b)
    (Q:RingCoordinates (ball (0:ℂ) 1) (D.ψ '' B.C))
    {θ:ℝ}(hθ:θ∈landingAngles d hd c a)
    {h H C:ℝ}{p l ξ A:ℂ→ℂ}
    (L:OuterAccessLift p Q.P Q.h (D.ψ∘B.H∘landedPhysicalRay hd c a θ) l)
    (hξd:DifferentiableOn ℂ ξ (S h))(hξm:MapsTo ξ (S h) (S Q.h))
    (hξp:∀z∈S h,ξ (z+1)=ξ z+1)
    (hξLow:∀ε>0,∃η>0,∀z∈S h,z.im<η→(ξ z).im<ε)
    (hA:∀z∈S h,A z=l (ξ z))(EA:EmbeddedMarkedStrip h H A)
    {z₀:ℂ}(hz₀:z₀∈S h)(hMid:z₀.im=h/2)(hNear:dd 0 (A z₀)≤C)
    {γ:ℝ→ℂ}{δ:ℝ}(hδ:0<δ)(hγc:ContinuousOn γ (Ioo 0 δ))(hγm:MapsTo γ (Ioo 0 δ) (S h))
    (hγLow:∀ε>0,∀ᶠ t in 𝓝[>]0,(γ t).im<ε)
    {σ:ℝ→ℝ}(hσc:Continuous σ)(hσ:Tendsto σ (𝓝[>]0) (𝓝[>]0))
    (hPhysical:∀ᶠ t in 𝓝[>]0,B.Q (D.φ (Q.P (ξ (γ t))))=physicalStrip hd c (σ t,θ)):
    ∃n:ℤ,Nonempty (EmbeddedMarkedStrip h H (fun z=>A (z+n)))∧
      (∃w∈S h,w.im=h/2∧dd 0 (A (w+n))≤C)∧
      Tendsto (fun t=>A (γ t+n)) (𝓝[>]0) (𝓝 0)∧
      (∀z∈S h,p (A (z+n))=Q.P (ξ z)):=by
  have hγS:∀ᶠ t in 𝓝[>]0,γ t∈S h:=((show ∀ᶠ t:ℝ in 𝓝[>]0,t∈Ioo 0 δ from Ioo_mem_nhdsGT hδ)).mono (fun t ht=>hγm ht)
  have hLow:∀ε>0,∀ᶠ t in 𝓝[>]0,(ξ (γ t)).im<ε:=by
    intro ε hε
    obtain ⟨η,hη,hL⟩:=hξLow ε hε
    filter_upwards[hγS,hγLow η hη] with t ht hti
    exact hL _ ht hti
  have hP:=actual_low_ring_ray_is_normalized_ray hd B ha D Q hθ
    (hγS.mono (fun t ht=>hξm ht)) hLow hσ hPhysical
  exact actual_nested_outer_access_path_calibration Q L hξd hξm hξp hA EA hz₀ hMid hNear
    hδ hγc hγm hσc hσ hP

end GeneralMultibrot.ActualNormalizedFilledEnd

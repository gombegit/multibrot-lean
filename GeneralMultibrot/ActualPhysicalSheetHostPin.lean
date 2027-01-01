/- The original physical disk lift of an intermediate band is in
the common host section, even when the raw endpoint is an internal
preimage of the dividing anchor. Its actual interior limit belongs
to the unique filled cap. Local analytic inverse uniqueness then
propagates this equality to the whole connected band. -/
module
public import GeneralMultibrot.ActualPhysicalBandNormalizedHost
public import GeneralMultibrot.ActualCrossOuterPhysicalPull
public import GeneralMultibrot.ActualFilledReturnCommutation
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalHyperbolic GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualFilledReturnCommutation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2600000

theorem actual_physical_sheet_host_pin {Y K Ω X:Set ℂ}(B:FilledEnd Y K)(hYK:Y⊆Kᶜ)
    {b:ℂ}(D:DiskCoordinates B.D b){p:ℂ→ℂ}(hp:Univ X p)(hX:X⊆ball (0:ℂ) 1)
    {g:ℂ→ℂ}(hΩ:IsOpen Ω)(hKΩ:K⊆Ω)
    (hgd:DifferentiableOn ℂ g Ω)(hgm:MapsTo g Ω (ball 0 1))
    (hge:∀z∈Ω,B.Q (D.φ (g z))=z)(hCap:∀a∈K,g a=D.ψ (B.H a))
    {E:Type*}[TopologicalSpace E]{C:Set E}(hC:IsPreconnected C)
    {u:E→ℂ}{w:E→ℂ}(huc:ContinuousOn u C)(hum:MapsTo u C (ball 0 1))
    (hwc:ContinuousOn w C)(hwm:MapsTo w C Ω)
    (hPhysical:∀z∈C,B.Q (D.φ (p (u z)))=w z)
    {ι:Type*}{l:Filter ι}[l.NeBot]{γ:ι→E}{u₀ a:ℂ}
    (hγ:∀ᶠ t in l,γ t∈C)(hu₀:u₀∈ball (0:ℂ) 1)(ha:a∈K)
    (hUL:Tendsto (u∘γ) l (𝓝 u₀))(hWL:Tendsto (w∘γ) l (𝓝 a)):
    ∀z∈C,p (u z)=g (w z):=by
  have hpM:=hp.maps.mono_right hX
  let L:=D.φ∘p∘u
  let M:=D.φ∘g∘w
  have hLc:ContinuousOn L C:=D.φd.continuousOn.comp (hp.diff.continuousOn.comp huc hum)
      (hpM.comp hum)
  have hLm:MapsTo L C B.D:=D.φb.mapsTo.comp (hpM.comp hum)
  have hMc:ContinuousOn M C:=D.φd.continuousOn.comp (hgd.continuousOn.comp hwc hwm)
      (hgm.comp hwm)
  have hMm:MapsTo M C B.D:=D.φb.mapsTo.comp (hgm.comp hwm)
  let z₀:=D.φ (p u₀)
  have hz₀:z₀∈B.D:=D.φb.mapsTo (hpM hu₀)
  have hLL:Tendsto (L∘γ) l (𝓝 z₀):=
    ((D.φd.differentiableAt (isOpen_ball.mem_nhds (hpM hu₀))).continuousAt.tendsto.comp
      ((hp.diff.differentiableAt (isOpen_ball.mem_nhds hu₀)).continuousAt.tendsto.comp hUL))
  have hQL:Tendsto (fun t=>B.Q (L (γ t))) l (𝓝 (B.Q z₀)):=
    (B.Qdiff.differentiableAt (B.Dopen.mem_nhds hz₀)).continuousAt.tendsto.comp hLL
  have hEqA:B.Q z₀=a:=tendsto_nhds_unique hQL (hWL.congr' (hγ.mono (fun _ ht=>(hPhysical _ ht).symm)))
  have hzCap:z₀∈B.C:=by
    by_contra h
    exact hYK (B.exterior ⟨hz₀,h⟩) (hEqA.symm ▸ ha)
  have hHa:B.H a∈B.C:=B.HC ▸ mem_image_of_mem _ ha
  have hQHa:B.Q (B.H a)=a:=B.QH (B.KV ha)
  have hZa:z₀=B.H a:=B.Qcap.injOn hzCap hHa (hEqA.trans hQHa.symm)
  have hMa:D.φ (g a)=z₀:=by
    rw[hCap _ ha,D.left _ (B.CD hHa),hZa]
  have hML:Tendsto (M∘γ) l (𝓝 z₀):=by
    rw[←hMa]
    exact (D.φd.differentiableAt (isOpen_ball.mem_nhds (hgm (hKΩ ha)))).continuousAt.tendsto.comp
      ((hgd.differentiableAt (hΩ.mem_nhds (hKΩ ha))).continuousAt.tendsto.comp hWL)
  have hStrict:HasStrictDerivAt B.Q (deriv B.Q z₀) z₀:=
    (B.Qdiff.analyticAt (B.Dopen.mem_nhds hz₀)).hasStrictDerivAt
  let Inv:=hStrict.hasStrictFDerivAt_equiv (B.Qregular _ hz₀)
  let W₀:=(Inv.toOpenPartialHomeomorph B.Q).source
  have hW:IsOpen W₀:=(Inv.toOpenPartialHomeomorph B.Q).open_source
  have hzW:z₀∈W₀:=Inv.mem_toOpenPartialHomeomorph_source
  have hInj:InjOn B.Q W₀:=(Inv.toOpenPartialHomeomorph B.Q).injOn
  obtain ⟨t,htC,htL,htM⟩:=(hγ.and ((hLL.eventually (hW.mem_nhds hzW)).and
      (hML.eventually (hW.mem_nhds hzW)))).exists
  have hRel:∀z∈C,B.Q (L z)=B.Q (M z):=by
    intro z hz
    change B.Q (D.φ (p (u z)))=B.Q (D.φ (g (w z)))
    rw[hPhysical _ hz,hge _ (hwm hz)]
  have hSeed:L (γ t)=M (γ t):=hInj htL htM (hRel _ htC)
  have hBoth:∀z∈C,L z=M z:=local_lift_eq hC hLc hMc
    (fun z hz=>by
      have hh:HasStrictDerivAt B.Q (deriv B.Q (L z)) (L z):=
        (B.Qdiff.analyticAt (B.Dopen.mem_nhds (hLm hz))).hasStrictDerivAt
      have H:=hh.hasStrictFDerivAt_equiv (B.Qregular _ (hLm hz))
      exact ⟨_,(H.toOpenPartialHomeomorph B.Q).open_source,H.mem_toOpenPartialHomeomorph_source,
        (H.toOpenPartialHomeomorph B.Q).injOn⟩)
    hRel htC hSeed
  intro z hz
  exact D.φb.injOn (hpM (hum hz)) (hgm (hwm hz)) (hBoth _ hz)

end GeneralMultibrot.ActualNormalizedFilledEnd

/-
True low local return germ expressed in independently chosen
larger ambient ring charts around the same source/target petals.
The local return need not exist on the entire global ring.
-/
module
public import GeneralMultibrot.ActualDLSameHoleAmbientTransport

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1400000

/-- Every genuine local ordinary return has the correctly marked
global physical germ on all low approaches to the transported mark. -/
theorem actual_local_return_global_germ {X U Y V K T:Set ℂ}
    (hX:IsOpen X)(hKX:K⊆X)
    (A₀:RingCoordinates X K)(A:RingCoordinates U K)
    (B₀:RingCoordinates Y T)(B:RingCoordinates V T)
    (Es:EndTransport A₀.P A.P id A₀.h A.h)
    (Et:EndTransport B₀.P B.P id B₀.h B.h)
    {F f:ℂ→ℂ}(Fm:MapsTo F (S A₀.h) (S B₀.h))
    (Fe:∀z∈S A₀.h,B₀.P (F z)=f (A₀.P z))
    {b:ℝ→ℝ}(bL:∀x:ℝ,Tendsto F (𝓝[S A₀.h] (x:ℂ)) (𝓝 (b x:ℂ))):
    ∃L:ℂ→ℂ,∀x:ℝ,
      Tendsto L (𝓝[S A.h] (Es.k x:ℂ)) (𝓝[S B.h] (Et.k (b x):ℂ))∧
      (∀ᶠ z in 𝓝[S A.h] (Es.k x:ℂ),B.P (L z)=f (A.P z)):=by
  obtain ⟨Esi,EsImage,EsInv⟩:=actual_same_hole_transport_inverse A₀ A Es
  let H:=invFunOn Es.T (S A₀.h)
  let L:=Et.T∘F∘H
  have hLow:∀x:ℝ,∀ᶠ z in 𝓝[S A.h] (Es.k x:ℂ),z∈Es.T '' S A₀.h:=by
    intro x
    obtain ⟨ε,hε,hLX⟩:=A.chart.af.low X (hX.mem_nhdsSet.mpr hKX)
    filter_upwards [self_mem_nhdsWithin,
      ((continuous_im.tendsto (Es.k x:ℂ)).mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (show (Es.k x:ℂ).im<ε by simpa using hε))] with z hz hzε
    rw [EsImage]
    exact ⟨hz,hLX _ hz hzε⟩
  have hH:∀x:ℝ,Tendsto H (𝓝[S A.h] (Es.k x:ℂ)) (𝓝[S A₀.h] (x:ℂ)):=fun x=>
    tendsto_nhdsWithin_iff.mpr ⟨EsInv x,(hLow x).mono fun z hz=>invFunOn_mem hz⟩
  have hF:∀x:ℝ,Tendsto F (𝓝[S A₀.h] (x:ℂ)) (𝓝[S B₀.h] (b x:ℂ)):=fun x=>
    tendsto_nhdsWithin_iff.mpr ⟨bL x,eventually_mem_nhdsWithin.mono Fm⟩
  have hEt:∀y:ℝ,Tendsto Et.T (𝓝[S B₀.h] (y:ℂ)) (𝓝[S B.h] (Et.k y:ℂ)):=fun y=>
    tendsto_nhdsWithin_iff.mpr ⟨Et.low y,eventually_mem_nhdsWithin.mono Et.m⟩
  refine ⟨L,fun x=>⟨(hEt (b x)).comp ((hF x).comp (hH x)),?_⟩⟩
  filter_upwards [hLow x] with z hz
  have hHz:H z∈S A₀.h:=invFunOn_mem hz
  have he:Es.T (H z)=z:=invFunOn_eq hz
  change B.P (Et.T (F (H z)))=f (A.P z)
  rw [Et.c _ (Fm hHz),Fe _ hHz]
  change f (A₀.P (H z))=f (A.P z)
  have hE:=Es.c _ hHz
  rw [he] at hE
  exact congrArg f hE.symm

end GeneralMultibrot.ActualDLRealAttachment

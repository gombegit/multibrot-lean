/- Genuine open path reflection from the sewn cover to the
embedded physical PL domain, starting from either marked
ordinary end. The literal projected path remains in the
embedded domain, and actual analytic inverse germs give an
exact common lift, not a chosen formal relation. -/
module
public import GeneralMultibrot.ActualALReflectEmbeddedHop
@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualALEndTransportInverseGerm
noncomputable section
namespace GeneralMultibrot.ActualALEmbeddedOpenLift
set_option maxHeartbeats 2000000

theorem actual_embedded_open_lift {X Y:Set ℂ}{N N':Filter ℂ}{P Q J:ℂ→ℂ}{h k:ℝ}
    (hX:IsOpen X)(A:AF X N P h)(B:AF Y N' Q k)(E:EndTransport P Q J h k)
    (hJi:InjOn J X)(hTi:InjOn E.T (S h))
    {g v:ℝ→ℂ}(hg:ContinuousOn g (Ioo 0 1))(hv:ContinuousOn v (Ioo 0 1))
    (hgm:MapsTo g (Ioo 0 1) X)(hvm:MapsTo v (Ioo 0 1) (S k))
    (hProj:∀t∈Ioo 0 1,Q (v t)=J (g t))
    {F:Filter ℝ}[F.NeBot](hF:∀ᶠ t in F,t∈Ioo (0:ℝ) 1){x:ℝ}
    (hLim:Tendsto v F (𝓝[S k] (E.k x:ℂ))):
    ∃ζ:ℝ→ℂ,ContinuousOn ζ (Ioo 0 1)∧MapsTo ζ (Ioo 0 1) (S h)∧
      (∀t∈Ioo 0 1,P (ζ t)=g t)∧(∀t∈Ioo 0 1,E.T (ζ t)=v t)∧
        Tendsto ζ F (𝓝[S h] (x:ℂ)):=by
  obtain ⟨hG,hInv⟩:=actual_end_transport_inverse_germ A.h_pos E hTi x
  obtain ⟨t₀,ht₀,hz⟩:=(hF.and (hLim.eventually hG)).exists
  obtain ⟨z₀,hz₀,hEq⟩:=hz
  have hzP:P z₀=g t₀:=hJi (A.maps hz₀) (hgm ht₀)
    ((E.c _ hz₀).symm.trans ((congrArg Q hEq).trans (hProj _ ht₀)))
  obtain ⟨ζ,hζc,hζm,hζP,hζ0⟩:=actual_AF_open_access_lift_at hX A hg hgm ht₀ hz₀ hzP
  have hComm:∀t∈Ioo (0:ℝ) 1,E.T (ζ t)=v t:=B.uniq isPreconnected_Ioo
    (E.d.continuousOn.comp hζc hζm) hv (E.m.comp hζm)
    (fun t ht=>by rw[E.c _ (hζm ht),hζP t ht,hProj t ht]) ht₀ (by rw[hζ0,hEq])
  have hAt:Tendsto ζ F (𝓝 (x:ℂ)):=by
    apply (hInv.comp hLim).congr'
    filter_upwards [hF] with t ht
    change invFunOn E.T (S h) (v t)=ζ t
    rw[←hComm t ht];exact hTi.leftInvOn_invFunOn (hζm ht)
  exact ⟨ζ,hζc,hζm,hζP,hComm,tendsto_nhdsWithin_iff.mpr ⟨hAt,hF.mono fun _ ht=>hζm ht⟩⟩

end GeneralMultibrot.ActualALEmbeddedOpenLift

/- Actual zero-inclusive sewn raw access yields the long window
under the same Et/Ep pin, even when the actual earlier physical
access is only a short initial segment of the full canonical
proper middle. -/
module
public import GeneralMultibrot.ActualDLH4RawCanonicalNativePhase
public import GeneralMultibrot.ActualDLH4ProjectedSelectedNewAccess
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualDLContextFatBundle GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualALMeasuredSelection (OriginalFatStagePacket OriginalLongWindow)
open GeneralMultibrot.ActualDynamicalSectorSeparation (completedRay)
open GeneralMultibrot.ActualGRLocalReturnShrink (MarkedReturnData)
namespace GeneralMultibrot.ActualDLRealAttachment
set_option autoImplicit false
local notation "Ipar"=>Ioo (0:ℝ) 1

theorem actual_H4_native_raw_long_off_base_sewn
    {d p q s:ℕ}{hd:2≤d}{c:ℂ}
    (hc:c∈multibrotSet d)
    {O:MarkedReturnData d p c}{N:MarkedReturnData d (p*q) c}
    (F:OriginalFatStagePacket (hd:=hd) O N)(k:Fin p)
    {Y K E:Set ℂ}(hD:36<d^s)(Win:OriginalLongWindow (s:=s) F k E hD)
    (A:FilledEnd Y K)
    (hEc:IsCompact E)(hEG:E⊆filledJuliaSet d c)
    (hBc:IsCompact (actualFlower N.L k))(hBG:actualFlower N.L k⊆filledJuliaSet d c)
    (D:RingCoordinates A.D (A.H ''E))(B:RingCoordinates A.D (A.H ''actualFlower N.L k))
    (G:NativeReturnData (d:=d) (t:=p*s) (e:=d^s) (c:=c) A D B)
    (RD:ReflectedOrdinaryEnd D.theta D.P D.h)
    (R₀:ReflectedOrdinaryEnd G.source.theta G.source.P G.source.h)
    (R₁:ReflectedOrdinaryEnd G.target.theta G.target.P G.target.h)
    {a₀ η₀:ℝ}(hRef:G.Es.k a₀=η₀)
    (hZero:Tendsto (G.source.theta∘completedRay hd c (Win.P ⟨0,by omega⟩).A (Win.P ⟨0,by omega⟩).x)
      (𝓝[>] (0:ℝ)) (𝓝 (R₀.axisPhase a₀)))
    {ι:Type*}{YS V L:Set ℂ}{N':ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (HS:Sys YS N' P h)(a:Arc P h)
    (Do:RingCoordinates V L)
    {transportMap:ℂ→ℂ}(Et:EndTransport D.P Do.P A.Q D.h Do.h)
    (Ep:EndTransport (P a.e) Do.P transportMap (h a.e) Do.h)
    (β:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    {z u:ℂ}(Γ:Path (A.H z) u)(hz:z∈E)
    (hΓ:∀t:I,0<t→Γ t∈A.D\(A.H ''E))
    {r:ℝ→ℝ}(rc:ContinuousOn r Ipar)(rm:MapsTo r Ipar Ipar)
    (r0:Tendsto r (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)))
    (hPhys:∀t∈Ipar,A.Q (Γ.extend t)=transportMap (P a.e ((actualProperPath β).extend (r t))))
    {η:ℝ}(hη:Et.k η=Ep.k (β.path 0).re)
    (hBand:|G.ν η-G.ν η₀|≤(18:ℝ)):
    z∉actualFlower N.L k:=by
  obtain ⟨η',ξ,hη',ξc,ξm,ξP,ξL,hξ⟩:=actual_H4_projected_selected_new_access HS a D RD Do Et Ep
    A.Dopen (hEc.image A.H.continuous) β Γ (mem_image_of_mem _ hz)
    (fun t ht=>hΓ t ht.1) rc rm r0 hPhys
  have hEq:η'=η:=Et.km.injective (hη'.trans hη.symm)
  subst η'
  have hOrd:Tendsto (D.theta∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (RD.axisPhase η)):=by
    apply ((actual_reflected_general_phase RD η).comp ξL).congr'
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    change D.theta (D.P (ξ t))=D.theta (Γ.extend t)
    rw [ξP _ ht]
  let Λ:Path z (A.H.symm u):=
    {toFun:=A.H.symm∘Γ
     continuous_toFun:=A.H.symm.continuous.comp Γ.continuous
     source':=by simp
     target':=by simp}
  have hΛ:∀t:I,0<t→Λ t∈Eᶜ:=by
    intro t ht h
    exact (hΓ t ht).2 ⟨Λ t,h,by simp [Λ]⟩
  have hOrd':Tendsto (D.theta∘A.H∘Λ.extend) (𝓝[>] (0:ℝ))
      (𝓝 (RD.axisPhase η)):=by
    apply hOrd.congr'
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    change D.theta (Γ.extend t)=D.theta (A.H (Λ.extend t))
    rw [Path.extend_apply Γ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply Λ ⟨ht.1.le,ht.2.le⟩]
    simp [Λ]
  exact actual_H4_native_raw_long_off_base_of_phase hc F k hD Win A hEc hEG hBc hBG
    D B G RD R₀ R₁ hRef hZero Λ hz hΛ hOrd' hBand

end GeneralMultibrot.ActualDLRealAttachment

/-
Actual local ordinary return from the inflated physical compact E
to the base B in the SAME earlier sewn source A.D. The genuine
small polynomial collar has its exact compact fibre degree e;
embed both sides into the same physical cap and transport the
global ordinary marks. This is a local analytic germ, not a
claim that the return maps all of A.D properly to A.D.
Its target mark now uses the identical old ring as the old
reference foot, avoiding an extra integer/coordinate mismatch.
Source recovery, kernel revalidation pending.
-/
module
public import GeneralMultibrot.ActualDLSewnInverseComponentGerm
public import GeneralMultibrot.ActualDLExactRelativeRingCover
public import GeneralMultibrot.ActualDLH4LaggedReturnMarks
public import GeneralMultibrot.ActualDLH4ReturnMarkTransfer
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualDLEmbeddedEndTransport GeneralMultibrot.ActualDLEmbeddedGlobalReturnGerm
open GeneralMultibrot.ActualDLInverseCollars GeneralMultibrot.ActualDLExactRelativeRingCover
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualPeriodicPhysicalFullTower (MarkedReturn)
open GeneralMultibrot.CanonicalActualALCoverPinning (MarkedCoverIso)
namespace GeneralMultibrot.ActualDLRealAttachment
set_option autoImplicit false
set_option maxHeartbeats 2700000

/-- All actual local collars, selected ordinary return chart and
the exact calibration retained in one genuine record. -/
structure NativeReturnData {d t e:ℕ}{c:ℂ}{Y K E B:Set ℂ}(A:FilledEnd Y K)
    (D:RingCoordinates A.D (A.H ''E))(C:RingCoordinates A.D (A.H ''B)) where
  I:InverseCollar d t c E B A.V A.V
  source:RingCoordinates I.U E
  target:RingCoordinates I.V B
  ret:ActualWaveReturnCover source target ((criticalIter d c)^[t]) e
  Es:EndTransport source.P D.P A.H source.h D.h
  Et:EndTransport target.P C.P A.H target.h C.h
  ν:ℝ→ℝ
  νcont:Continuous ν
  νmono:StrictMono ν
  νsurj:Surjective ν
  νdegree:∀x,ν (x+1)=ν x+(e:ℝ)
  calibrate:∀x,ν (Es.k x)=Et.k (ret.ν x)
  Lret:ℂ→ℂ
  low:∀x:ℝ,Tendsto Lret (𝓝[S D.h] (x:ℂ)) (𝓝[S C.h] (ν x:ℂ))
  native:∀x:ℝ,∀ᶠ z in 𝓝[S D.h] (x:ℂ),
    C.P (Lret z)=A.H (((criticalIter d c)^[t]) (A.Q (D.P z)))∧
    A.Q (C.P (Lret z))=((criticalIter d c)^[t]) (A.Q (D.P z))

theorem actual_H4_same_source_local_return_data {d t e:ℕ}(hd:2≤d){c:ℂ}
    {Y K E B:Set ℂ}(A:FilledEnd Y K)
    (hEc:IsCompact E)(hEp:IsConnected E)(hEf:IsPreconnected Eᶜ)(hEn:E.Nontrivial)
    (hBc:IsCompact B)(hBp:IsConnected B)(hBf:IsPreconnected Bᶜ)(hBn:B.Nontrivial)
    (hEK:E⊆K)(hBK:B⊆K)
    {x w:ℂ}(hx:(criticalIter d c)^[t] x∈B)(hE:E=connectedComponentIn (((criticalIter d c)^[t])⁻¹'B) x)
    (hw:w∈B)(hwReg:w∉criticalValueSet d c t)(he:0<e)
    (hDegree:{z:ℂ|z∈E∧(criticalIter d c)^[t] z=w}.ncard=e)
    (D:RingCoordinates A.D (A.H ''E))(C:RingCoordinates A.D (A.H ''B)):
    Nonempty (NativeReturnData (d:=d) (t:=t) (e:=e) (c:=c) A D C):=by
  obtain ⟨I₀⟩:=actual_inverse_collar_exists hd c hBc hBp.isPreconnected hBf hBn hx A.Vjordan.isOpen A.Vjordan.isOpen
    (hE ▸ (hEK.trans A.KV)) (hBK.trans A.KV)
  let I:InverseCollar d t c E B A.V A.V:=hE.symm ▸ I₀
  obtain ⟨U⟩:=actual_ring_coordinates_exists I.openU I.simplyU I.boundedU hEc hEp.isPreconnected hEf hEn I.containsK
  obtain ⟨V⟩:=actual_ring_coordinates_exists I.openV I.simplyV I.boundedV hBc hBp.isPreconnected hBf hBn I.containsL
  obtain ⟨Ret⟩:=actual_inverse_collar_wave_return hd I hEc hBc U V he hw hwReg hDegree
  obtain ⟨Es⟩:=actual_embedded_local_end_transport I.openU I.containsK U D (A.Hdiff.mono I.subU)
    A.H.injective.injOn rfl ((image_mono I.subU).trans A.HV)
  obtain ⟨Et⟩:=actual_embedded_local_end_transport I.openV I.containsL V C (A.Hdiff.mono I.subV)
    A.H.injective.injOn rfl ((image_mono I.subV).trans A.HV)
  let g:ℂ→ℂ:=A.H∘((criticalIter d c)^[t])∘A.Q
  have hConj:∀z∈I.U\E,A.H (((criticalIter d c)^[t]) z)=g (A.H z):=by
    intro z hz
    change A.H (((criticalIter d c)^[t]) z)=A.H (((criticalIter d c)^[t]) (A.Q (A.H z)))
    rw [show A.Q (A.H z)=z from A.QH (I.subU hz.1)]
  obtain ⟨ν,hνc,hνm,hνs,hνp,hCal,Lret,hL⟩:=actual_embedded_global_return_germ I.containsK U D V C Es Et
    A.H.injective.injOn rfl (A.H.isOpenMap _ I.openU) Ret.Fm Ret.Fe hConj he Ret.νc Ret.νm Ret.νp Ret.νL
  have hNear:A.H ''A.V∈𝓝ˢ (A.H ''B):=(A.H.isOpenMap _ A.Vjordan.isOpen).mem_nhdsSet.mpr (image_mono (hBK.trans A.KV))
  obtain ⟨δ,hδ,hLow⟩:=C.chart.af.low _ hNear
  refine ⟨⟨I,U,V,Ret,Es,Et,ν,hνc,hνm,hνs,hνp,hCal,Lret,fun x=>(hL x).1,?_⟩⟩
  intro x
  have hLim:∀ᶠ z in 𝓝[S D.h] (x:ℂ),(Lret z).im<δ:=
    (continuous_im.continuousAt.tendsto.comp ((hL x).1.mono_right nhdsWithin_le_nhds)).eventually
      (Iio_mem_nhds (by simpa using hδ))
  filter_upwards [(hL x).2,((hL x).1.eventually eventually_mem_nhdsWithin),hLim] with z hz hzS hzδ
  refine ⟨hz,?_⟩
  obtain ⟨v,hv,hvEq⟩:=hLow _ hzS hzδ
  have hF:A.H v=A.H (((criticalIter d c)^[t]) (A.Q (D.P z))):=hvEq.trans hz
  have hEq:=A.H.injective hF
  rw [←hvEq,show A.Q (A.H v)=v from A.QH hv]
  exact hEq

theorem actual_H4_same_source_local_return_germ {d t e:ℕ}(hd:2≤d){c:ℂ}
    {Y K E B:Set ℂ}(A:FilledEnd Y K)
    (hEc:IsCompact E)(hEp:IsConnected E)(hEf:IsPreconnected Eᶜ)(hEn:E.Nontrivial)
    (hBc:IsCompact B)(hBp:IsConnected B)(hBf:IsPreconnected Bᶜ)(hBn:B.Nontrivial)
    (hEK:E⊆K)(hBK:B⊆K)
    {x w:ℂ}(hx:(criticalIter d c)^[t] x∈B)(hE:E=connectedComponentIn (((criticalIter d c)^[t])⁻¹'B) x)
    (hw:w∈B)(hwReg:w∉criticalValueSet d c t)(he:0<e)
    (hDegree:{z:ℂ|z∈E∧(criticalIter d c)^[t] z=w}.ncard=e)
    (D:RingCoordinates A.D (A.H ''E))(C:RingCoordinates A.D (A.H ''B)):
    ∃ν:ℝ→ℝ,Continuous ν∧StrictMono ν∧Surjective ν∧(∀x,ν (x+1)=ν x+(e:ℝ))∧
      ∃Lret:ℂ→ℂ,∀ x:ℝ,
        Tendsto Lret (𝓝[S D.h] (x:ℂ)) (𝓝[S C.h] (ν x:ℂ))∧
        (∀ᶠ z in 𝓝[S D.h] (x:ℂ),
          C.P (Lret z)=A.H (((criticalIter d c)^[t]) (A.Q (D.P z)))∧
          A.Q (C.P (Lret z))=((criticalIter d c)^[t]) (A.Q (D.P z))):=by
  obtain ⟨G⟩:=actual_H4_same_source_local_return_data hd A hEc hEp hEf hEn hBc hBp hBf hBn
    hEK hBK hx hE hw hwReg he hDegree D C
  exact ⟨G.ν,G.νcont,G.νmono,G.νsurj,G.νdegree,G.Lret,fun x=>⟨G.low x,G.native x⟩⟩

/-- Compare a genuine native same-earlier-source low return to
the literal selected lagged polynomial return. Both return marks
are measured in the SAME old ordinary ring via its real map Es.k. -/
theorem actual_H4_native_lagged_return_marks {Y K Y' K' Z B W E Bbase V V':Set ℂ}
    (R:FilledEnd Y K)(T:FilledEnd Y' K')(A:FilledEnd Z B)
    {f:ℂ→ℂ}{e:ℕ}(G:MarkedReturn R T f e)
    (hWR:W⊆R.V)(hWA:W⊆A.V)
    (X:RingCoordinates W E)(D:RingCoordinates A.D (A.H ''E))(Do:RingCoordinates V E)
    (Ao:RingCoordinates V' Bbase)(Aold:RingCoordinates A.D (A.H ''Bbase))
    {P Q:ℂ→ℂ}{h k:ℝ}
    (Esg:EndTransport X.P P R.H X.h h)(Esl:EndTransport X.P D.P A.H X.h D.h)
    (Ep:EndTransport P Do.P R.Q h Do.h)(Et:EndTransport D.P Do.P A.Q D.h Do.h)
    (Eq:EndTransport Q Ao.P T.Q k Ao.h)(Es:EndTransport Aold.P Ao.P A.Q Aold.h Ao.h)
    (C:MarkedCoverIso P Q G.G h k)(ν:ℝ→ℝ)(Lret:ℂ→ℂ)
    (hνc:Continuous ν)(hR:∀x:ℝ,Tendsto Lret (𝓝[S D.h] (x:ℂ)) (𝓝[S Aold.h] (ν x:ℂ)))
    (hLow:∀x:ℝ,∀ᶠ z in 𝓝[S D.h] (x:ℂ),A.Q (Aold.P (Lret z))=f (A.Q (D.P z)))
    (hAlign:∀x:ℝ,Ep.k (Esg.k x)=Et.k (Esl.k x)):
    ∃j:ℤ,∀v η:ℝ,Ep.k v=Et.k η→Eq.k (C.b v)=Es.k (ν η)+j:=by
  obtain ⟨j,hJ⟩:=actual_H4_projected_physical_return_real_marks_low X D Do Ao Esg Esl Ep Et Eq Aold Es C ν Lret hνc hR hAlign (by
    intro x
    have hE:Tendsto Esl.T (𝓝[S X.h] (x:ℂ)) (𝓝[S D.h] (Esl.k x:ℂ)):=
      tendsto_nhdsWithin_iff.mpr ⟨Esl.low x,eventually_mem_nhdsWithin.mono Esl.m⟩
    have hLowR:∀ᶠ t:ℝ in 𝓝[>] 0,A.Q (Aold.P (Lret (Esl.T (vert x t))))=f (A.Q (D.P (Esl.T (vert x t)))):=
      (hE.comp (actual_lower_strip_radial_tendsto X.chart.af.h_pos x)).eventually (hLow _)
    filter_upwards [Ioo_mem_nhdsGT X.chart.af.h_pos,hLowR] with t ht he
    have hz:=vert_mem (a:=x) ht
    have hW:X.P (vert x t)∈W:=(X.chart.af.maps hz).1
    have hzR:R.H (X.P (vert x t))∈R.D:=R.HV (mem_image_of_mem _ (hWR hW))
    rw [G.rel _ hzR,show R.Q (R.H (X.P (vert x t)))=X.P (vert x t) from R.QH (hWR hW),
      he,Esl.c _ hz,show A.Q (A.H (X.P (vert x t)))=X.P (vert x t) from A.QH (hWA hW)])
  exact ⟨j,fun v η hMark=>actual_H4_return_mark_transfer (r:=Eq.k ∘ C.b) Ep.km Esl.ks hAlign hJ hMark⟩

end GeneralMultibrot.ActualDLRealAttachment

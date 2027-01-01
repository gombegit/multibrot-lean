/- Actual degree-one universal lift of the sewn inclusion into
the original refined physical plane. The lift is GLOBALLY
univalent, not just injective on each source covering fiber:
the global old-hole clamp and its actual sewn lift separate
different physical points over the same original point. -/
module
public import GeneralMultibrot.ActualDLSewnGlobalPiReflection
public import GeneralMultibrot.ActualDLGlobalOldHoleClamp
public import GeneralMultibrot.ActualLocalInnerEndTransport
public import GeneralMultibrot.ActualFineReturnPeripheralDegree
@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function Bornology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualDLSewnFiberSeparator
open GeneralMultibrot.ActualDLFilledExteriorLift GeneralMultibrot.ActualDLSewnGlobalPiReflection
open GeneralMultibrot.ActualDLGlobalOldHoleClamp GeneralMultibrot.ActualDLFiniteOldHoleClamp
open GeneralMultibrot.ActualLocalInnerEndTransport GeneralMultibrot.ActualFineReturnPeripheralDegree
namespace GeneralMultibrot.ActualDLSewnInjectiveEndTransport
set_option maxHeartbeats 2900000

/-- Genuine univalent lift on the entire universal strip of the
refined sewn domain. Source and target may have arbitrarily
many other compact holes; no local connectivity or global
injectivity of the physical projection is required. -/
theorem actual_sewn_refined_univalent_lift {p:ℕ}{V L B:Set ℂ}{K:Fin p→Set ℂ}(i:Fin p)
    (hV:IsOpen V)(hVs:IsSimplyConnected V)(hVb:IsBounded V)
    (hL:IsCompact L)(hLK:L⊆⋃j,K j)(hK:∀j,IsCompact (K j))
    (hKc:∀j,IsPreconnected (K j))(hKf:∀j,IsPreconnected (K j)ᶜ)(hKn:∀j,(K j).Nontrivial)
    (hKV:∀j,K j⊆V)(hKDis:Pairwise fun i j=>Disjoint (K i) (K j))
    (hMeet:∀j,(K j∩L).Nonempty)(hB:B⊆K i∩L)
    (A:FilledEnd (V\⋃j,K j) (K i))
    {θ θ' P Q:ℂ→ℂ}{h k:ℝ}
    (U:UniversalEnd (A.D\A.H ''(K i∩L)) (𝓝ˢ (A.H ''B)) θ P h)
    (W:UniversalEnd (V\L) (𝓝ˢ B) θ' Q k):
    ∃E:EndTransport P Q A.Q h k,InjOn E.T (S h):=by
  let X:=A.D\A.H ''(K i∩L)
  let Y:=V\L
  let Z:=V\⋃j,K j
  let M:=A.D\A.C
  have hXo:IsOpen X:=A.Dopen.sdiff (((hK i).inter_right hL.isClosed).image A.H.continuous).isClosed
  have hYo:IsOpen Y:=hV.sdiff hL.isClosed
  have hZo:IsOpen Z:=hV.sdiff (isCompact_iUnion hK).isClosed
  have hQm:MapsTo A.Q X Y:=actual_sewn_refined_projection i hKV hLK A
  have hAH:A.H ''A.V⊆A.D:=A.HV
  have hBV:B⊆A.V:=hB.trans (inter_subset_left.trans A.KV)
  have hABV:A.H ''B⊆A.H ''A.V:=image_mono hBV
  have hCap:MapsTo A.Q (A.H ''B) B:=by
    rintro _ ⟨w,hw,rfl⟩;rw[show A.Q (A.H w)=w from A.QH (hBV hw)];exact hw
  have hEnd:=actual_local_physical_cover_end_approach A.Dopen (show X⊆A.D from sdiff_subset)
    (hABV.trans hAH) A.Qdiff.continuousOn hCap U.af
  have hInj:InjOn A.Q (A.H ''A.V):=by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
    rw[show A.Q (A.H u)=u from A.QH hu,show A.Q (A.H v)=v from A.QH hv] at he
    rw[he]
  obtain ⟨ε,hε,hLo⟩:=U.af.low (A.H ''A.V) ((A.H.isOpenMap _ A.Vjordan.isOpen).mem_nhdsSet.mpr hABV)
  have hLoc:∃τ>0,InjOn A.Q (P ''S τ):=⟨min ε h,lt_min hε U.af.h_pos,hInj.mono (by
    rintro _ ⟨z,hz,rfl⟩;exact hLo z ⟨hz.1,hz.2.trans_le (min_le_right _ _)⟩ (hz.2.trans_le (min_le_left _ _)))⟩
  obtain ⟨E⟩:=actual_inner_end_transport_from_local_injectivity U W (A.Qdiff.mono sdiff_subset) hQm hEnd hLoc
  obtain ⟨C,hCap₀⟩:=actual_global_old_hole_clamp hV hLK hK hKc hKf hKn hKV hKDis hMeet i A.Vjordan.isOpen A.KV
  obtain ⟨L₀,hLE,hSep⟩:=actual_sewn_refined_fiber_separator i hV hKV hK hLK hL A C hCap₀
  obtain ⟨qm,hq,hEq⟩:=actual_filled_outer_strip_quotient A
  let q:S A.h→M:=qm.restrict
  let π:M→Z:=fun z=>⟨A.Q z,A.exterior z.2⟩
  let p₀:S A.h→Z:=A.U.af.maps.restrict
  have hqP(z:S A.h):π (q z)=p₀ z:=Subtype.ext (hEq z z.2)
  let f:C(S k,Z):=⟨fun z=>⟨C.r (Q z),C.maps (W.af.maps z.2)⟩,
    (C.continuous.comp_continuous ((continuousOn_iff_continuous_domRestrict.mp W.af.diff.continuousOn))
       (fun z=>W.af.maps z.2)).subtype_mk _⟩
  let P₀:S h→X:=U.af.maps.restrict
  let T:S h→S k:=E.m.restrict
  let z₀:S h:=⟨(h/2:ℝ)*I,by change 0<((h/2:ℝ)*I:ℂ).im∧((h/2:ℝ)*I:ℂ).im<h;simp[U.af.h_pos]⟩
  obtain ⟨u₀,hu₀⟩:=hq.surjective (L₀ (P₀ z₀))
  have hu:q u₀=L₀ (P₀ z₀):=hu₀
  have hBase:f (T z₀)=p₀ u₀:=by
    rw[←hqP,hu]
    apply Subtype.ext
    change C.r (Q (E.T z₀))=A.Q (L₀ (P₀ z₀))
    rw[E.c _ z₀.2]
    exact (hLE (P₀ z₀)).symm
  letI:ContractibleSpace (S k):=(convex_S k).contractibleSpace ⟨T z₀, (T z₀).2⟩
  letI:LocallyPathConnectedSpace (S k):=(convex_S k).locallyPathConnectedSpace
  obtain ⟨G,⟨hG0,hG⟩,_⟩:=(A.U.af.actual_cover hZo).existsUnique_continuousMap_lifts f (T z₀) u₀ hBase.symm
  let H:C(S k,M):=⟨q∘G,hq.continuous.comp G.continuous⟩
  have hH(z:S k):π (H z)=f z:=(hqP (G z)).trans (congrFun hG z)
  have hTc:Continuous T:=(continuousOn_iff_continuous_domRestrict.mp E.d.continuousOn).subtype_mk _
  have hPc:Continuous P₀:=(continuousOn_iff_continuous_domRestrict.mp U.af.diff.continuousOn).subtype_mk _
  letI:PreconnectedSpace (S h):=isPreconnected_iff_preconnectedSpace.mp (convex_S h).isPreconnected
  have hSame:π∘(H∘T)=π∘(L₀∘P₀):=by
    funext z
    change π (H (T z))=π (L₀ (P₀ z))
    rw[hH]
    apply Subtype.ext
    change C.r (Q (E.T z))=A.Q (L₀ (P₀ z))
    rw[E.c _ z.2]
    exact (hLE (P₀ z)).symm
  have hAnchor:(H∘T) z₀=(L₀∘P₀) z₀:=by
    change q (G (T z₀))=L₀ (P₀ z₀)
    rw[hG0];exact hu
  have hHi:H∘T=L₀∘P₀:=(T2Space.isSeparatedMap π).eq_of_comp_eq
    (actual_filled_projection_locally_injective A) (H.continuous.comp hTc) (L₀.continuous.comp hPc) hSame z₀ hAnchor
  refine ⟨E,?_⟩
  intro z hz w hw he
  have hProj:A.Q (P z)=A.Q (P w):=(E.c z hz).symm.trans ((congrArg Q he).trans (E.c w hw))
  have hT:T ⟨z,hz⟩=T ⟨w,hw⟩:=Subtype.ext he
  have hL0:L₀ (P₀ ⟨z,hz⟩)=L₀ (P₀ ⟨w,hw⟩):=
    (congrFun hHi ⟨z,hz⟩).symm.trans ((congrArg H hT).trans (congrFun hHi ⟨w,hw⟩))
  have hP: P z=P w:=congrArg Subtype.val (hSep (P₀ ⟨z,hz⟩) (P₀ ⟨w,hw⟩) hProj hL0)
  exact actual_end_transport_fiber_injective U.af.h_pos W.af.h_pos E U.af.maps (U.af.actual_cover hXo)
    W.af.maps W.af.diff.continuousOn hQm (A.Qdiff.continuousOn.mono sdiff_subset)
    (actual_sewn_global_pi_reflection i hV hVs hVb hKV hLK (hK i) (hKc i) (hKf i) (hKn i) A) hz hw hP he

end GeneralMultibrot.ActualDLSewnInjectiveEndTransport

/- Reconstructed retained-factor companion of verified checkpoint proof; fresh check required. -/
/- The physical whole-petal annulus embeds into the true normalized
child annular line with a literal integer deck calibration. The
choice is pinned along the actual closed reference access to the
old physical anchor, not by assuming the new raw endpoints are
all that anchor. -/
module
public import GeneralMultibrot.ActualPetalImageBasedLine
public import GeneralMultibrot.ActualUnivalentImageFullRing
public import GeneralMultibrot.ActualBasedPetalMark
public import GeneralMultibrot.ActualDLNestedRingLift
public import GeneralMultibrot.UnboundedMotionLiftCompare
public import GeneralMultibrot.ActualFullReservoirPetalMark
public import GeneralMultibrot.ActualNestedEndUniformLow
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualLocalInnerEndTransport
open GeneralMultibrot.ActualFineReturnPeripheralDegree GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.UnboundedMotionLiftCompare
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4000000

theorem actual_physical_nested_ring_based_line_retained {W Q K Y:Set ℂ}
    (hW:IsOpen W)(hWs:IsSimplyConnected W)(hWb:IsBounded W)
    (hQ:IsCompact Q)(hQc:IsPreconnected Q)(hQf:IsPreconnected Qᶜ)(hQn:Q.Nontrivial)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hKQ:K⊆Q)(hQW:Q⊆W)
    (A:RingCoordinates W Q)
    {g:ℂ→ℂ}(hgd:DifferentiableOn ℂ g W)(hgi:InjOn g W)(hgb:IsBounded (g '' W))
    (hY:g '' (W\K)⊆Y)
    {p P θ:ℂ→ℂ}{h:ℝ}(hp:Univ Y p)(E:UniversalEnd Y (𝓝ˢ (g ''K)) θ P h)
    {a:ℂ}(ha:a∈Q\K)(haP:g a=p 0)
    (M:BasedPetalMark Y (g ''Q) (g ''K) p P h)
    {δ:ℝ}(hδ:0 < δ){γ ray:ℝ→ℂ}
    (hγc:ContinuousOn γ (Ioo 0 δ))(hγm:MapsTo γ (Ioo 0 δ) (S A.h))
    (hrayc:ContinuousOn ray (Ico 0 δ))(hray0:ray 0=a)
    (hγP:∀t∈Ioo 0 δ,A.P (γ t)=ray t):
    ∃J:ℂ→ℂ,DifferentiableOn ℂ J (S A.h)∧MapsTo J (S A.h) (S h)∧
      (∀z∈S A.h,P (J z)=g (A.P z))∧
      (∀z∈S A.h,J (z+1)=J z+1)∧
      (∀z∈S A.h,p (M.L.T' (J z))=g (A.P z))∧
      Tendsto (fun t=>M.L.T' (J (γ t))) (𝓝[>]0) (𝓝 0)∧
      (∀{ι:Type*}{l:Filter ι}{u:ι→ℂ},
        (∀ᶠ i in l,u i∈S A.h)→(∀O∈𝓝ˢ K,∀ᶠ i in l,A.P (u i)∈O)→
        ∀ε>0,∀ᶠ i in l,(J (u i)).im < ε)∧
      ∃B:RingCoordinates W K,∃Z:ℂ→ℂ,
        DifferentiableOn ℂ Z (S A.h)∧MapsTo Z (S A.h) (S B.h)∧
        (∀z∈S A.h,B.P (Z z)=A.P z)∧
        (∀z∈S A.h,Z (z+1)=Z z+1)∧
        ∃T:EndTransport B.P P g B.h h,∃j:ℤ,∀z∈S A.h,J z=T.T (Z z)+j:=by
  let K':=g ''K
  let Q':=g ''Q
  have hKW:=hKQ.trans hQW
  obtain ⟨B⟩:=actual_ring_coordinates_exists hW hWs hWb hK hKc hKf hKn hKW
  obtain ⟨hK'c,hK'conn,hK'f,hK'n⟩:=actual_univalent_image_full_ring B hW hWs hKW hK hKc hKn hgd hgi hgb
  obtain ⟨hQ'c,hQ'conn,hQ'f,hQ'n⟩:=actual_univalent_image_full_ring A hW hWs hQW hQ hQc hQn hgd hgi hgb
  have hK'Q':K'⊆Q':=image_mono hKQ
  have hK'W:K'⊆g ''W:=image_mono hKW
  have hQ'W:Q'⊆g ''W:=image_mono hQW
  have hCap:MapsTo g K K':=mapsTo_image _ _
  have hEnd:=actual_local_physical_cover_end_approach hW sdiff_subset hKW hgd.continuousOn hCap B.chart.af
  have hLoc:∃τ>0,InjOn g (B.P '' S τ):=by
    refine ⟨B.h/2,half_pos B.chart.af.h_pos,hgi.mono ?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact (B.chart.af.maps (CanonicalIdeal.half_sub B.chart.af.h_pos hw)).1
  obtain ⟨T⟩:=actual_inner_end_transport_from_local_injectivity B.chart E
    (hgd.mono sdiff_subset) (fun z hz=>hY (mem_image_of_mem _ hz)) hEnd hLoc
  have haB:a∈W\K:=⟨hQW ha.1,ha.2⟩
  obtain ⟨b,hb,hbP⟩:=B.chart.af.surj _ haB
  have hbP':g (B.P b)=p 0:=by rw[hbP,haP]
  obtain ⟨L,hL,hL'⟩:=actual_lifted_end_chart hp E.af h00 (T.m hb)
    (by rw[T.c _ hb,hbP'])
  have hW'Y:g ''W\K'⊆Y:=by
    rintro z ⟨⟨u,hu,rfl⟩,huK⟩
    exact hY ⟨u,⟨hu,fun hk=>huK (mem_image_of_mem _ hk)⟩,rfl⟩
  obtain ⟨B',R',L',b',hb',hb'P,hb'Pin,n,hn⟩:=
    actual_petal_image_based_line B hW hWs hKW hK'c hK'conn hK'f hK'n hgd hgi hgb
      (rfl:g ''K=K') hY hp E T L hb hbP' hL'
  have hW'o:IsOpen (g ''W):=TauCeti.isOpen_image_of_differentiableOn_of_injOn hW hgd hgi
  let M':BasedPetalMark Y Q' K' p P h:=
    ⟨g ''W,hW'o,hQ'W,hW'Y,B',R',L',b',hb',hb'P,hb'Pin⟩
  have hp0:p 0∈Q'\K':=by
    refine ⟨haP ▸ (mem_image_of_mem g ha.1),?_⟩
    rintro ⟨x,hx,hxP⟩
    have hxa:x=a:=hgi (hKW hx) haB.1 (hxP.trans haP.symm)
    exact ha.2 (hxa ▸ hx)
  obtain ⟨m,hm⟩:=actual_based_petal_marks_translate hQ'c hQ'conn hQ'f hQ'n hK'c hK'conn hK'f hK'n
    hK'Q' hp E.af hp0 M M'
  let j:ℤ:=n-m
  have hLine:∀z∈S h,M.L.T' (z+j)=L.T' z:=by
    intro z hz
    rw[hm _ (add_mem hz j),hn _ hz]
    change M'.L.T' (z+(j:ℂ)+m)=M'.L.T' (z+n)
    congr 1
    dsimp[j];push_cast;ring
  obtain ⟨U,Ud,Um,_,Ue,Up,_⟩:=actual_nested_ring_inclusion_lift hKQ hKn.nonempty B A
  have hRayMap:MapsTo ray (Ico 0 δ) (W\K):=by
    intro t ht
    rcases ht.1.eq_or_lt with he|he
    · rw[←he,hray0];exact haB
    · have ht':t∈Ioo 0 δ:=⟨he,ht.2⟩
      rw[←hγP _ ht']
      have hh:=A.chart.af.maps (hγm ht')
      exact ⟨hh.1,fun hk=>hh.2 (hKQ hk)⟩
  let f:=B.P∘ds B.h
  have hf:Univ (W\K) f:=actual_end_disk_cover B.chart.af
  have hbD:cs B.h b∈ball 0 1:=cs_mem B.chart.af.h_pos hb
  obtain ⟨s,sc,sm,se,s0⟩:=actual_lift_convex hf (hW.sdiff hK.isClosed) (convex_Ico 0 δ)
    hrayc hRayMap (show (0:ℝ)∈Ico 0 δ from ⟨le_rfl,hδ⟩) hbD (by
      change B.P (ds B.h (cs B.h b))=ray 0
      rw[ds_cs B.chart.af.h_pos hb,hbP,hray0])
  let v:ℝ→ℂ:=ds B.h∘s
  have hvc:ContinuousOn v (Ico 0 δ):=(ds_diff B.h).continuousOn.comp sc sm
  have hvm:MapsTo v (Ico 0 δ) (S B.h):=fun t ht=>ds_mem B.chart.af.h_pos (sm ht)
  have hvP:∀t∈Ico 0 δ,B.P (v t)=ray t:=se
  have hv0:v 0=b:=by change ds B.h (s 0)=b;rw[s0,ds_cs B.chart.af.h_pos hb]
  have hI:Ioo (0:ℝ) δ⊆Ico 0 δ:=Ioo_subset_Ico_self
  have ht:δ/2∈Ioo (0:ℝ) δ:=⟨half_pos hδ,half_lt_self hδ⟩
  obtain ⟨k,hk⟩:=B.fibers (v (δ/2)) (hvm (hI ht)) (U (γ (δ/2))) (Um (hγm ht))
    (by rw[hvP _ (hI ht),Ue _ (hγm ht),hγP _ ht])
  have hVs:∀t∈Ioo 0 δ,U (γ t)=v t+k:=B.chart.af.uniq isPreconnected_Ioo
    (Ud.continuousOn.comp hγc hγm) ((hvc.mono hI).add continuousOn_const)
    (fun t ht=>Um (hγm ht))
    (fun t ht=>by rw[Ue _ (hγm ht),B.chart.af.per (hvm (hI ht)) k,hvP _ (hI ht),hγP _ ht]) ht hk
  let J:=fun z=>T.T (U z-(k:ℂ))+(j:ℂ)
  have hUm':MapsTo (fun z=>U z-(k:ℂ)) (S A.h) (S B.h):=fun z hz=>by
    simpa[sub_eq_add_neg] using add_mem (Um hz) (-k)
  have hJd:DifferentiableOn ℂ J (S A.h):=(T.d.comp (Ud.sub_const _) hUm').add_const _
  have hJm:MapsTo J (S A.h) (S h):=fun z hz=>add_mem (T.m (hUm' hz)) j
  have hJe:∀z∈S A.h,P (J z)=g (A.P z):=by
    intro z hz
    dsimp[J]
    rw[E.af.per (T.m (hUm' hz)) j,T.c _ (hUm' hz)]
    change g (B.P (U z-(k:ℂ)))=g (A.P z)
    rw[sub_eq_add_neg,
       show -(k:ℂ)=((-k:ℤ):ℂ) by simp,B.chart.af.per (Um hz) (-k),Ue _ hz]
  have hJp:∀z∈S A.h,J (z+1)=J z+1:=by
    intro z hz
    dsimp[J]
    rw[Up _ hz,show U z+1-(k:ℂ)=U z-k+1 by ring,T.per _ (hUm' hz)]
    ring
  have hJphys:∀z∈S A.h,p (M.L.T' (J z))=g (A.P z):=by
    intro z hz
    rw[←M.L.proj _ (M.L.maps' (hJm hz)),M.L.right _ (hJm hz),hJe _ hz]
  have hvLim:Tendsto v (𝓝[>] (0:ℝ)) (𝓝 b):=by
    have H:ContinuousWithinAt v (Ioo 0 δ) 0:=(hvc 0 ⟨le_rfl,hδ⟩).mono hI
    rw[ContinuousWithinAt,hv0,nhdsWithin_Ioo_eq_nhdsGT hδ] at H
    exact H
  have hLlim:Tendsto (fun t=>L.T' (T.T (v t))) (𝓝[>]0) (𝓝 0):=by
    have H:=((L.diff'.differentiableAt ((isOpen_S _).mem_nhds (T.m hb))).continuousAt.tendsto.comp
      ((T.d.differentiableAt ((isOpen_S _).mem_nhds hb)).continuousAt.tendsto.comp hvLim))
    rwa[hL'] at H
  have hEq:∀ᶠ t in 𝓝[>] (0:ℝ),M.L.T' (J (γ t))=L.T' (T.T (v t)):=by
    filter_upwards[Ioo_mem_nhdsGT hδ] with t ht
    dsimp[J]
    rw[hVs _ ht,add_sub_cancel_right,hLine _ (T.m (hvm (hI ht)))]
  refine ⟨J,hJd,hJm,hJe,hJp,hJphys,hLlim.congr' (Filter.EventuallyEq.symm hEq),?_,?_⟩
  · intro ι l u hu hApproach ε hε
    obtain ⟨η,hη,hLow⟩:=actual_end_transport_uniform_low T ε hε
    have hBU:∀ᶠ i in l,U (u i)∈S B.h:=hu.mono (fun i hi=>Um hi)
    have hProj:∀O∈𝓝ˢ K,∀ᶠ i in l,B.P (U (u i))∈O:=by
      intro O hO
      filter_upwards[hu,hApproach O hO] with i hi hOi
      rw[Ue _ hi]
      exact hOi
    have hL:=actual_ring_lift_low_of_project_to_hole B hBU hProj η hη
    filter_upwards[hu,hL] with i hi hLi
    have H:=hLow _ (hUm' hi) (by simpa[sub_im] using hLi)
    simpa[J,add_im] using H
  · let Z:=fun z=>U z-(k:ℂ)
    refine ⟨B,Z,Ud.sub_const _,hUm',?_,?_,T,j,fun z hz=>rfl⟩
    · intro z hz
      change B.P (U z-(k:ℂ))=A.P z
      rw[sub_eq_add_neg,show -(k:ℂ)=((-k:ℤ):ℂ) by simp,B.chart.af.per (Um hz) (-k),Ue _ hz]
    · intro z hz
      dsimp[Z];rw[Up _ hz];ring

end GeneralMultibrot.ActualNormalizedFilledEnd

/- Actual local filled width estimate at the literal old cap.
The checked affine-mean filled-cover comparison is reused with
physical, same-chart hypotheses. No false global injectivity of the
filled projection Q and no estimated multiplicity of escaping paths.
Fresh integrated verification pending. -/
module
public import GeneralMultibrot.FilledCoverWidth
public import GeneralMultibrot.CanonicalPeripheralClassCount
public import GeneralMultibrot.ActualDLSewnInjectiveEndTransport
public import GeneralMultibrot.ActualDLInnerRingMono
public import GeneralMultibrot.ActualFilledReturnExactHeight

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.AnnularTurnLift
open GeneralMultibrot.FilledCoverWidth GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualDLSewnInjectiveEndTransport GeneralMultibrot.ActualDLSewnFiberSeparator
open GeneralMultibrot.ActualLocalInnerEndTransport GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualNormalizedFilledEnd
noncomputable section
namespace GeneralMultibrot.ActualDLLocalWidthComparison
set_option maxHeartbeats 3000000

/-- The marked lower strip approaches the lower ideal axis uniformly
in the real turn coordinate. This follows from the pointwise actual
boundary lifts, integer period, and compactness of one turn. -/
theorem actual_end_transport_uniform_low {P Q J:ℂ→ℂ}{h k:ℝ}
    (E:EndTransport P Q J h k):
    ∀η>0,∃δ>0,∀z∈S h,z.im<δ→(E.T z).im<η:=by
  intro η hη
  by_contra! hBad
  let δ:ℕ→ℝ:=fun n=>1/((n:ℝ)+1)
  choose z hz hzlo hzbad using fun n:ℕ=>hBad (δ n) (by dsimp[δ];positivity)
  let w:ℕ→ℂ:=fun n=>z n+((-⌊(z n).re⌋:ℤ):ℂ)
  let C:Set ℂ:=Icc (0:ℝ) 1 ×ℂ Icc 0 h
  have hC:IsCompact C:=isCompact_Icc.reProdIm isCompact_Icc
  have hw(n:ℕ):w n∈S h:=CanonicalIdeal.add_mem (hz n) (-⌊(z n).re⌋)
  have hwIm(n:ℕ):(w n).im=(z n).im:=by simp[w]
  have hwC(n:ℕ):w n∈C:=by
    refine mem_reProdIm.2 ⟨?_,?_⟩
    · change 0≤(w n).re∧(w n).re≤1
      have hRe:(w n).re=(z n).re-(⌊(z n).re⌋:ℝ):=by simp[w,sub_eq_add_neg]
      rw[hRe]
      constructor <;> linarith [Int.floor_le (z n).re,Int.lt_floor_add_one (z n).re]
    · rw[hwIm];exact ⟨(hz n).1.le,(hz n).2.le⟩
  obtain ⟨b,hb,f,hfm,hLim⟩:=hC.tendsto_subseq hwC
  have hδ:Tendsto δ atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hz0:Tendsto (fun n=>(w n).im) atTop (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
      (fun n=>by rw[hwIm];exact (hz n).1.le)
      (fun n=>by rw[hwIm];exact (hzlo n).le)
  have hb0:b.im=0:=tendsto_nhds_unique (continuous_im.continuousAt.tendsto.comp hLim)
    (hz0.comp hfm.tendsto_atTop)
  have he:b=(b.re:ℂ):=by apply Complex.ext <;> simp[hb0]
  have hWithin:Tendsto (w∘f) atTop (𝓝[S h] ((b.re:ℝ):ℂ)):=
    tendsto_nhdsWithin_iff.mpr ⟨he ▸ hLim,Eventually.of_forall fun n=>hw (f n)⟩
  have hT:=continuous_im.continuousAt.tendsto.comp ((E.low b.re).comp hWithin)
  have hT0:Tendsto (fun n=>(E.T (w (f n))).im) atTop (𝓝 0):=by
    simpa only [Function.comp_def, ofReal_im] using hT
  have hPer(n:ℕ):(E.T (w n)).im=(E.T (z n)).im:=by
    dsimp[w]
    rw[E.int_period (hz n) (-⌊(z n).re⌋)]
    simp
  obtain ⟨n,hn⟩:=(hT0.eventually (Iio_mem_nhds hη)).exists
  exact not_lt_of_ge (hzbad (f n)) (by rwa[hPer] at hn)

/-- Rotate the actual horizontal chart transport to the convention of
`FilledCoverWidth`, retaining its actual period and uniform lower limit. -/
theorem actual_vertical_end_transport {P Q J:ℂ→ℂ}{h k:ℝ}
    (E:EndTransport P Q J h k):
    let T:=fun z:ℂ=>-I*E.T (I*z)
    DifferentiableOn ℂ T (verticalStrip h)∧MapsTo T (verticalStrip h) (verticalStrip k)∧
    (∀z∈verticalStrip h,Q (I*T z)=J (P (I*z)))∧
    (∀z∈verticalStrip h,T (z+I)=T z+I)∧
    ∀η>0,∃δ>0,∀z∈verticalStrip h,z.re<δ→(T z).re<η:=by
  intro T
  have hd:DifferentiableOn ℂ T (verticalStrip h):=(E.d.comp (by fun_prop) rotate_to_horizontal).const_mul _
  have hm:MapsTo T (verticalStrip h) (verticalStrip k):=fun z hz=>rotate_to_vertical (E.m (rotate_to_horizontal hz))
  refine ⟨hd,hm,?_,?_,?_⟩
  · intro z hz
    rw[show I*T z=E.T (I*z) by dsimp[T];linear_combination (-E.T (I*z))*I_sq]
    exact E.c _ (rotate_to_horizontal hz)
  · intro z hz
    change -I*E.T (I*(z+I))=-I*E.T (I*z)+I
    rw[show I*(z+I)=I*z+(-1:ℤ) by push_cast;linear_combination I_sq,E.int_period (rotate_to_horizontal hz) (-1)]
    push_cast;ring
  · intro η hη
    obtain ⟨δ,hδ,hB⟩:=actual_end_transport_uniform_low E η hη
    refine ⟨δ,hδ,fun z hz ht=>?_⟩
    have he:=hB (I*z) (rotate_to_horizontal hz) (by simpa [mul_im] using ht)
    simpa [T,mul_re] using he

/-- Construct the exact filled physical cover interface from the actual
univalent sewn end transport. Exact removal and compact-label fields
are both derived using the original embedded cap and genuine QH, not
from a fictitious globally injective Q. -/
theorem actual_sewn_filled_lift_geometry {p:ℕ}{V L B:Set ℂ}{K:Fin p→Set ℂ}(i:Fin p)
    (hV:IsOpen V)(hL:IsCompact L)(hLK:L⊆⋃j,K j)(hK:∀j,IsCompact (K j))
    (hKV:∀j,K j⊆V)(hB:B⊆K i∩L)(hBc:IsCompact B)
    (A:FilledEnd (V\⋃j,K j) (K i))
    {θ θ' P Q:ℂ→ℂ}{h k:ℝ}
    (U:UniversalEnd (A.D\A.H ''(K i∩L)) (𝓝ˢ (A.H ''B)) θ P h)
    (W:UniversalEnd (V\L) (𝓝ˢ B) θ' Q k)
    (E:EndTransport P Q A.Q h k)(hEi:InjOn E.T (S h)):
    FilledLiftGeometry h k A.D (A.D\A.H ''(K i∩L)) (V\L) (A.H ''B) B
      (fun z=>P (I*z)) (fun z=>Q (I*z)) A.Q (fun z=>-I*E.T (I*z)):=by
  let X:=A.D\A.H ''(K i∩L)
  let Y:=V\L
  have hXo:IsOpen X:=A.Dopen.sdiff (((hK i).inter_right hL.isClosed).image A.H.continuous).isClosed
  have hYo:IsOpen Y:=hV.sdiff hL.isClosed
  have hXpc:IsPathConnected X:=by
    have hImg:P '' S h=X:=by
      apply subset_antisymm U.af.maps.image_subset
      intro z hz;obtain ⟨w,hw,he⟩:=U.af.surj z hz;exact ⟨w,hw,he⟩
    rw[←hImg]
    exact ((convex_S h).isPathConnected ⟨(h/2:ℝ)*I,by simp[S,U.af.h_pos]⟩).image' U.af.diff.continuousOn
  have hMaps:MapsTo A.Q X Y:=actual_sewn_refined_projection i hKV hLK A
  obtain ⟨hd,hm,hEq,hPer,hLow⟩:=actual_vertical_end_transport E
  refine ⟨U.af.vertical_cover hXo,W.af.vertical_cover hYo,A.Dopen,hXo,hXpc,sdiff_subset,
    A.Qdiff.continuousOn,hMaps,hd,hm,hEq,hPer,?_,?_,?_,hBc.isClosed,?_,hLow,?_,?_⟩
  · let s:ℂ:=(h/2:ℝ)*I
    have hs:s∈S h:=by simp[s,S,U.af.h_pos]
    refine ⟨P s,U.af.maps hs,?_⟩
    intro u hu v hv _ _ he
    have he':E.T (I*u)=E.T (I*v):=mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero) he
    have he'':I*u=I*v:=hEi (rotate_to_horizontal hu) (rotate_to_horizontal hv) he'
    exact mul_left_cancel₀ I_ne_zero he''
  · intro z hz hq
    refine ⟨hz,?_⟩
    rintro ⟨w,hw,rfl⟩
    have he:A.Q (A.H w)=w:=A.QH (A.KV hw.1)
    exact hq.2 (he.symm ▸ hw.2)
  · intro z hz hq
    have hC:z∈A.C:=by
      by_contra he
      exact (A.exterior ⟨hz,he⟩).2 (mem_iUnion.2 ⟨i,(hB hq).1⟩)
    obtain ⟨w,hw,rfl⟩:=A.HC.symm ▸ hC
    rw[show A.Q (A.H w)=w from A.QH (A.KV hw)] at hq
    exact mem_image_of_mem _ hq
  · intro ε hε
    obtain ⟨O,hO,hOnto⟩:=U.onto ε hε
    obtain ⟨O',hO'o,hKO',hO'O⟩:=mem_nhdsSet_iff_exists.mp hO
    refine ⟨O',hO'o,hKO',?_⟩
    intro u hu
    obtain ⟨v,hv,rfl⟩:=hOnto ⟨hO'O hu.1,hu.2⟩
    have hvS:v∈S h:=⟨hv.1,hv.2.trans_le (min_le_right _ _)⟩
    refine ⟨-I*v,rotate_to_vertical hvS,by simpa [mul_re] using hv.2.trans_le (min_le_left _ _),?_⟩
    congr 1
    linear_combination (-v)*I_sq
  · obtain ⟨η,hη,hI⟩:=W.af.inj
    refine ⟨η,hη,?_⟩
    intro u hu v hv huL hvL he
    obtain ⟨j,hj⟩:=hI (I*u) (rotate_to_horizontal hu) (I*v) (rotate_to_horizontal hv)
      (by simpa [mul_im] using huL) (by simpa [mul_im] using hvL) he
    refine ⟨-j,?_⟩
    push_cast
    linear_combination -I*hj+(v-u)*I_sq
  · intro O hO hBO
    obtain ⟨δ,hδ,h⟩:=W.af.low O (hO.mem_nhdsSet.mpr hBO)
    exact ⟨δ,hδ,fun z hz ht=>h (I*z) (rotate_to_horizontal hz) (by simpa [mul_im] using ht)⟩

/-- The physical surrounding ring of the very same marked compact
inside the local sewn disk supplies the second analytic lift. -/
theorem actual_sewn_filled_outer_ring {D K X:Set ℂ}{P θ:ℂ→ℂ}{h:ℝ}
    (hDo:IsOpen D)(hK:IsCompact K)(hKD:K⊆D)(hX:X⊆D\K)
    (U:UniversalEnd X (𝓝ˢ K) θ P h)(R:RingCoordinates D K):
    ∃T:ℂ→ℂ,FilledOuterRing h R.h D K (fun z=>P (I*z)) (fun z=>R.P (I*z)) T:=by
  obtain ⟨E⟩:=actual_inner_end_transport_from_local_injectivity U R.chart
    (J:=id) differentiableOn_id hX (fun O hO=>U.af.low O hO)
    ⟨h,U.af.h_pos,fun _ _ _ _ he=>he⟩
  obtain ⟨hd,hm,hEq,hPer,hLow⟩:=actual_vertical_end_transport E
  refine ⟨fun z=>-I*E.T (I*z),R.chart.af.h_pos,hK,hKD,?_,?_,?_,?_,hd,hm,?_,hPer,hLow⟩
  · exact (R.chart.af.vertical_cover (hDo.sdiff hK.isClosed)).holo.continuousOn
  · exact (R.chart.af.vertical_cover (hDo.sdiff hK.isClosed)).maps.mono_right sdiff_subset
  · exact (R.chart.af.vertical_cover (hDo.sdiff hK.isClosed)).period
  · intro O hO hKO
    obtain ⟨ε,hε,h⟩:=R.chart.af.low O (hO.mem_nhdsSet.mpr hKO)
    exact ⟨ε,hε,fun z hz hz'=>h _ (rotate_to_horizontal hz) (by simpa[mul_im] using hz')⟩
  · exact hEq

/-- The desired actual local comparison. K are the actual old
flowers, L the full later union and B the literal later flower inside
old flower i. The old cap height A.h bounds the surrounding ring
height by true nested-inner-ring monotonicity. -/
theorem actual_DL_local_width_comparison {p:ℕ}{V L B:Set ℂ}{K:Fin p→Set ℂ}(i:Fin p)
    (hV:IsOpen V)(hVs:IsSimplyConnected V)(hVb:IsBounded V)
    (hL:IsCompact L)(hLK:L⊆⋃j,K j)(hK:∀j,IsCompact (K j))
    (hKc:∀j,IsPreconnected (K j))(hKf:∀j,IsPreconnected (K j)ᶜ)(hKn:∀j,(K j).Nontrivial)
    (hKV:∀j,K j⊆V)(hKDis:Pairwise fun i j=>Disjoint (K i) (K j))
    (hMeet:∀j,(K j∩L).Nonempty)(hB:B⊆K i∩L)
    (hBc:IsCompact B)(hBconn:IsPreconnected B)(hBfull:IsPreconnected Bᶜ)(hBn:B.Nontrivial)
    (A:FilledEnd (V\⋃j,K j) (K i))
    {θ θ' P Q:ℂ→ℂ}{h k:ℝ}
    (U:UniversalEnd (A.D\A.H ''(K i∩L)) (𝓝ˢ (A.H ''B)) θ P h)
    (W:UniversalEnd (V\L) (𝓝ˢ B) θ' Q k):
    1/k≤1/h∧1/h≤1/k+1/A.h:=by
  obtain ⟨E,hEi⟩:=actual_sewn_refined_univalent_lift i hV hVs hVb hL hLK hK hKc hKf hKn hKV hKDis hMeet hB A U W
  have hG:=actual_sewn_filled_lift_geometry i hV hL hLK hK hKV hB hBc A U W E hEi
  let K₁:=A.H ''B
  have hK₁C:K₁⊆A.C:=A.HC ▸ image_mono (hB.trans inter_subset_left)
  have hK₁D:K₁⊆A.D:=hK₁C.trans A.CD
  have hK₁c:IsCompact K₁:=hBc.image A.H.continuous
  have hK₁conn:IsPreconnected K₁:=hBconn.image _ A.H.continuous.continuousOn
  have hK₁full:IsPreconnected K₁ᶜ:=by
    rw [show K₁=A.H ''B from rfl,←A.H.image_compl]
    exact hBfull.image _ A.H.continuous.continuousOn
  have hK₁n:K₁.Nontrivial:=hBn.image A.H.injective
  obtain ⟨C⟩:=actual_ring_coordinates_exists A.Dopen A.Dsimply A.Dbounded
    hK₁c hK₁conn hK₁full hK₁n hK₁D
  obtain ⟨C₀,hC₀⟩:=actual_filled_cap_ring_coordinates A (hKc i) (hKf i) (hKn i)
  have hHeight:A.h≤C.h:=hC₀ ▸ actual_nested_inner_ring_height hK₁C hK₁n.nonempty C C₀
  have hX:A.D\A.H ''(K i∩L)⊆A.D\K₁:=fun _ hz=>⟨hz.1,fun he=>hz.2 (image_mono hB he)⟩
  obtain ⟨T,hRing⟩:=actual_sewn_filled_outer_ring A.Dopen hK₁c hK₁D hX U C
  exact filled_cover_width_with_old_collar hG hRing A.U.af.h_pos hHeight

end GeneralMultibrot.ActualDLLocalWidthComparison

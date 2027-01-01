/-
Private general-degree Multibrot AL6.6. An actual analytic lower
peripheral lift only needs a bona fide AF source, not a separately
assumed normalized ordinary logarithm for that source. Extracted from
ActualLowEndLiftDeck and ActualLocalInnerEndTransport. The reflected
physical lift has a genuine uniform low strip in its image by compact
one-turn phase thickening, not an assumed collar equivalence.
-/
module
public import GeneralMultibrot.ActualLocalInnerEndTransport
public import GeneralMultibrot.ActualAnnularGateCuts

@[expose] public section
open Set Filter Topology Metric Function Complex
open scoped Real
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.ActualLowEndPositiveDeck
noncomputable section
namespace GeneralMultibrot.CanonicalActualRadialCollarLift
set_option maxHeartbeats 2500000

theorem actual_low_AF_source_lift_with_deck {X Y:Set ℂ}{N N':Filter ℂ}
    {P Q F θ':ℂ→ℂ}{h k:ℝ}(A:AF X N P h)(B:UniversalEnd Y N' θ' Q k)
    (Fd:DifferentiableOn ℂ F X)(Fm:MapsTo F X Y)
    (hEnd:∀O∈N',∃δ>0,∀z∈S h,z.im<δ→F (P z)∈O):
    ∃ e:ℤ,∃ T:ℂ→ℂ,DifferentiableOn ℂ T (S h)∧MapsTo T (S h) (S k)∧
      (∀z∈S h,Q (T z)=F (P z))∧(∀z∈S h,T (z+1)=T z+e)∧
      ∀η>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<η:=by
  obtain ⟨ε,hε,hInj⟩ := B.af.inj
  let r := min ε k/2
  have hr : 0<r := half_pos (lt_min hε B.af.h_pos)
  have hrε : r<ε := (half_lt_self (lt_min hε B.af.h_pos)).trans_le (min_le_left _ _)
  have hrk : r<k := (half_lt_self (lt_min hε B.af.h_pos)).trans_le (min_le_right _ _)
  obtain ⟨O,hO,hOlow⟩ := B.onto (r/2) (half_pos hr)
  obtain ⟨δ,hδ,hFnear⟩ := hEnd O hO
  let τ := min δ h/2
  have hτ : 0<τ := half_pos (lt_min hδ A.h_pos)
  have hτδ : τ<δ := (half_lt_self (lt_min hδ A.h_pos)).trans_le (min_le_left _ _)
  have hτh : τ<h := (half_lt_self (lt_min hδ A.h_pos)).trans_le (min_le_right _ _)
  let a : ℂ := (τ/2:ℝ)*I
  have haτ : a∈S τ := by simp [a,S,hτ]
  have hτsub : S τ⊆S h := fun z hz=>⟨hz.1,hz.2.trans hτh⟩
  have ha : a∈S h := hτsub haτ
  have hF : ∀ z∈S τ,∃ b∈S (min (r/2) k),Q b=F (P z) := fun z hz=>
    hOlow ⟨hFnear z (hτsub hz) (hz.2.trans hτδ),Fm (A.maps (hτsub hz))⟩
  obtain ⟨b,hb,hQb⟩ := hF a haτ
  have hb' : b∈S k := ⟨hb.1,hb.2.trans_le (min_le_right _ _)⟩
  have hbLow : b.im<r/2 := hb.2.trans_le (min_le_left _ _)
  obtain ⟨T,Td,Tm,Te₀,Ta⟩:=B.af.lift (S h) (isOpen_S h) (convex_S h)
    (F∘P) (Fd.comp A.diff A.maps) (Fm.comp A.maps) a ha b hb' hQb
  have Te:∀z∈S h,Q (T z)=F (P z):=Te₀
  have hSmall : ∀ z∈S τ,(T z).im<r := by
    intro z hz
    by_contra! hz'
    have hCont : ContinuousOn (fun w=>(T w).im) (S τ) :=
      continuous_im.comp_continuousOn (Td.continuousOn.mono hτsub)
    obtain ⟨w,hw,hwr⟩ := (convex_S τ).isPreconnected.intermediate_value haτ hz hCont
      (show r∈Icc (T a).im (T z).im from ⟨by rw [Ta];linarith, hz'⟩)
    change (T w).im=r at hwr
    obtain ⟨v,hv,hvQ⟩ := hF w hw
    obtain ⟨n,hn⟩ := hInj (T w) (Tm (hτsub hw)) v ⟨hv.1,hv.2.trans_le (min_le_right _ _)⟩
      (by rw [hwr];exact hrε) (lt_trans (hv.2.trans_le (min_le_left _ _)) (lt_trans (half_lt_self hr) hrε))
      ((Te _ (hτsub hw)).trans hvQ.symm)
    have he := congrArg Complex.im hn
    simp only [Complex.add_im,Complex.intCast_im,add_zero] at he
    rw [hwr] at he
    linarith [hv.2.trans_le (min_le_left (r/2) k)]
  have hLow : ∀ η>0,∃ δ'>0,∀ z∈S h,z.im<δ'→(T z).im<η := by
    intro η hη
    obtain ⟨O',hO',hO'low⟩ := B.onto (min η (r/2)) (lt_min hη (half_pos hr))
    obtain ⟨δ',hδ',hFnear'⟩ := hEnd O' hO'
    refine ⟨min δ' τ,lt_min hδ' hτ,?_⟩
    intro z hz hzi
    have hzτ : z∈S τ := ⟨hz.1,hzi.trans_le (min_le_right _ _)⟩
    obtain ⟨v,hv,hvQ⟩ := hO'low ⟨hFnear' _ hz (hzi.trans_le (min_le_left _ _)),Fm (A.maps hz)⟩
    have hvk : v∈S k := ⟨hv.1,hv.2.trans_le (min_le_right _ _)⟩
    have hvη : v.im<η := hv.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hvε : v.im<ε :=
      hv.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)) |>.trans ((half_lt_self hr).trans hrε)
    obtain ⟨n,hn⟩ := hInj (T z) (Tm hz) v hvk ((hSmall _ hzτ).trans hrε) hvε
      ((Te _ hz).trans hvQ.symm)
    have he := congrArg Complex.im hn
    simp only [Complex.add_im,Complex.intCast_im,add_zero] at he
    rwa [←he]
  have ha1 : a+1∈S τ := by simpa using CanonicalIdeal.add_mem haτ 1
  have hQ : Q (T a)=Q (T (a+1)) := by
    rw [Te _ ha,Te _ (hτsub ha1),A.period _ ha]
  obtain ⟨e,he⟩ := hInj (T a) (Tm ha) (T (a+1)) (Tm (hτsub ha1))
    ((hSmall _ haτ).trans hrε) ((hSmall _ ha1).trans hrε) hQ
  have hperiod : ∀ z∈S h,T (z+1)=T z+e := B.af.uniq (convex_S h).isPreconnected
    (Td.continuousOn.comp (by fun_prop) (fun z hz=>by simpa using CanonicalIdeal.add_mem hz 1))
    (Td.continuousOn.add continuousOn_const)
    (fun z hz=>Tm (by simpa using CanonicalIdeal.add_mem hz 1))
    (fun z hz=>by
      rw [B.af.per (Tm hz) e,Te _ hz,Te _ (by simpa using CanonicalIdeal.add_mem hz 1),A.period _ hz])
    ha he
  exact ⟨e,T,Td,Tm,Te,hperiod,hLow⟩


theorem actual_AF_source_reflected_peripheral_band {X Y:Set ℂ}{N N':Filter ℂ}
    {P Q J θ':ℂ→ℂ}{h k:ℝ}(A:AF X N P h)(B:UniversalEnd Y N' θ' Q k)
    (Jd:DifferentiableOn ℂ J X)(Jm:MapsTo J X Y)
    (hEnd:∀O∈N',∃δ>0,∀z∈S h,z.im<δ→J (P z)∈O)
    (hLocal:∃τ>0,InjOn J (P '' S τ)):
    ∃E:EndTransport P Q J h k,∃r τ:ℝ,0<r∧r<h∧0<τ∧τ<k∧
      InjOn E.T (S r)∧S τ⊆E.T '' S r:=by
  obtain ⟨e,T,Td,Tm,Te,Tp,Tlow⟩:=actual_low_AF_source_lift_with_deck A B Jd Jm hEnd
  have he:0<e:=actual_horizontal_lower_positive_deck A.h_pos Td Tm Tp Tlow
  obtain ⟨τ,hτ,hJi⟩:=hLocal
  obtain ⟨ε,hε,hPi⟩:=A.inj
  let r:=min h (min τ ε)/2
  have hrmin:0<min h (min τ ε):=lt_min A.h_pos (lt_min hτ hε)
  have hr:0<r:=half_pos hrmin
  have hrh:r<h:=(half_lt_self hrmin).trans_le (min_le_left _ _)
  have hrτ:r<τ:=(half_lt_self hrmin).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrε:r<ε:=(half_lt_self hrmin).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hrSub:S r⊆S h:=fun z hz=>⟨hz.1,hz.2.trans hrh⟩
  have hInt:=actual_peripheral_lift_int_shift Tp
  have hlocalFibre(z w:ℂ)(hz:z∈S r)(hw:w∈S r)(heq:Q (T z)=Q (T w)):∃n:ℤ,w=z+n:=by
    have hPz:P z∈P '' S τ:=mem_image_of_mem _ ⟨hz.1,hz.2.trans hrτ⟩
    have hPw:P w∈P '' S τ:=mem_image_of_mem _ ⟨hw.1,hw.2.trans hrτ⟩
    have hJ:J (P z)=J (P w):=(Te z (hrSub hz)).symm.trans (heq.trans (Te w (hrSub hw)))
    exact hPi z (hrSub hz) w (hrSub hw) (hz.2.trans hrε) (hw.2.trans hrε) (hJi hPz hPw hJ)
  have hTi:InjOn T (S r):=by
    intro z hz w hw hEq
    obtain ⟨n,hn⟩:=hlocalFibre z w hz hw (congrArg Q hEq)
    have hR:T w=T z+(n:ℂ)*e:=by rw [hn];exact hInt z (hrSub hz) n
    have hMul:(n:ℂ)*(e:ℂ)=0:=by rw [hEq] at hR;linear_combination -hR
    have hn0:n=0:=by
      have hne:(e:ℂ)≠0:=by exact_mod_cast he.ne'
      have hzero:= (mul_eq_zero.mp hMul).resolve_right hne
      exact_mod_cast hzero
    simp [hn,hn0]
  obtain ⟨G,b,Gc,Gd,Gi,GE,Gneg,bc,bm,bp,Gax,hLow⟩:=actual_reflected_peripheral_boundary hr he (Td.mono hrSub)
    (Tm.comp hrSub) hTi (fun z hz=>Tp z (hrSub hz)) (fun η hη=>by
      obtain ⟨δ,hδ,hδL⟩:=Tlow η hη
      exact ⟨δ,hδ,fun z hz hzi=>hδL z (hrSub hz) hzi⟩)
  have bSurj:=actual_periodic_real_cover_surjective he bc bp
  -- If e were larger than one, two sufficiently low source points
  -- would have images differing by exactly one target deck turn,
  -- contrary to the true injective physical low collar.
  let V:=G '' idealBand (r/2)
  have hVo:IsOpen V:=TauCeti.isOpen_image_of_differentiableOn_of_injOn (idealBand_open _) Gd Gi
  have hAz(x:ℝ):(x:ℂ)∈idealBand (r/2):=by simp [idealBand,half_pos hr,show -(r/2)<0 by linarith]
  let s:=b 0
  obtain ⟨x,hx⟩:=bSurj (s+1)
  have hsV:(s:ℂ)∈V:=⟨((0:ℝ):ℂ),hAz 0,by rw [Gax]⟩
  have hs1V:((s+1:ℝ):ℂ)∈V:=⟨(x:ℂ),hAz x,by rw [Gax,hx]⟩
  obtain ⟨η₀,hη₀,hU₀⟩:=Metric.isOpen_iff.mp hVo (s:ℂ) hsV
  obtain ⟨η₁,hη₁,hU₁⟩:=Metric.isOpen_iff.mp hVo ((s+1:ℝ):ℂ) hs1V
  let η:=min η₀ η₁/2
  have hηmin:0<min η₀ η₁:=lt_min hη₀ hη₁
  have hη:0<η:=half_pos hηmin
  have hη₀':η<η₀:=(half_lt_self hηmin).trans_le (min_le_left _ _)
  have hη₁':η<η₁:=(half_lt_self hηmin).trans_le (min_le_right _ _)
  let w₀:ℂ:=(s:ℂ)+η*I
  let w₁:ℂ:=((s+1:ℝ):ℂ)+η*I
  have hw₀:w₀∈V:=hU₀ (by rw [mem_ball,dist_eq_norm,show w₀-(s:ℂ)=(η:ℂ)*I by dsimp [w₀];ring,norm_mul,norm_real,Real.norm_of_nonneg hη.le];simpa using hη₀')
  have hw₁:w₁∈V:=hU₁ (by rw [mem_ball,dist_eq_norm,show w₁-((s+1:ℝ):ℂ)=(η:ℂ)*I by dsimp [w₁];ring,norm_mul,norm_real,Real.norm_of_nonneg hη.le];simpa using hη₁')
  obtain ⟨z,hz,heqz⟩:=hw₀
  obtain ⟨v,hv,heqv⟩:=hw₁
  have hPos(z:ℂ)(hz: z∈idealBand (r/2))(hGz:0<(G z).im):z∈S (r/2):=by
    refine ⟨?_,hz.2⟩
    by_contra h
    rcases eq_or_lt_of_le (not_lt.mp h) with hzero|hneg
    · have heq:z=(z.re:ℂ):=by apply Complex.ext <;> simp [hzero]
      rw [heq,Gax] at hGz
      simp at hGz
    · linarith [Gneg z hz hneg]
  have hzS:z∈S (r/2):=hPos z hz (by rw [heqz];simpa [w₀] using hη)
  have hvS:v∈S (r/2):=hPos v hv (by rw [heqv];simpa [w₁] using hη)
  have hzR:z∈S r:=⟨hzS.1,hzS.2.trans (half_lt_self hr)⟩
  have hvR:v∈S r:=⟨hvS.1,hvS.2.trans (half_lt_self hr)⟩
  have hTz:T z=w₀:=(GE hzS).symm.trans heqz
  have hTv:T v=w₁:=(GE hvS).symm.trans heqv
  have hShift:T v=T z+1:=by rw [hTz,hTv];dsimp [w₀,w₁];push_cast;ring
  have hQequal:Q (T z)=Q (T v):=by rw [hShift,B.af.period _ (Tm (hrSub hzR))]
  obtain ⟨n,hn⟩:=hlocalFibre z v hzR hvR hQequal
  have hCard:T v=T z+(n:ℂ)*e:=by rw [hn];exact hInt z (hrSub hzR) n
  have hReal:=congrArg Complex.re (hShift.symm.trans hCard)
  simp [Complex.mul_re] at hReal
  have hMul:n*e=1:=by exact_mod_cast (show (n:ℝ)*(e:ℝ)=1 by linarith)
  have he1:e=1:=by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hMul with h|h
    · exact h.2
    · omega
  have hLowGlobal(x:ℝ):Tendsto T (𝓝[S h] (x:ℂ)) (𝓝 (b x:ℂ)):=by
    have hFilter:𝓝[S r] (x:ℂ)=𝓝[S h] (x:ℂ):=by
      apply nhdsWithin_eq_iff_eventuallyEqSet.mpr
      filter_upwards [(continuous_im.tendsto (x:ℂ)).eventually (gt_mem_nhds (by simpa using hr))] with z hz
      change z∈S r↔z∈S h
      exact ⟨fun h=>hrSub h,fun h=>⟨h.1,hz⟩⟩
    rw [←hFilter]
    exact hLow x
  let E:EndTransport P Q J h k:=⟨T,b,Td,Tm,Te,fun z hz=>by rw [Tp z hz,he1,Int.cast_one],bc,bm,bSurj,
    fun x=>by rw [bp,he1,Int.cast_one],hLowGlobal⟩
  -- Uniform right sign and compact phase fundamental interval in the actual reflected image.
  let K:Set ℂ:=Icc (0:ℝ) 1 ×ℂ Icc (0:ℝ) 0
  have hK:IsCompact K:=isCompact_Icc.reProdIm isCompact_Icc
  have hKV:K⊆V:=by
    intro z hz
    have hzIm:z.im=0:=le_antisymm hz.2.2 hz.2.1
    have hzEq:z=(z.re:ℂ):=by apply Complex.ext <;> simp [hzIm]
    obtain ⟨w,hw⟩:=bSurj z.re
    rw [hzEq]
    exact ⟨(w:ℂ),hAz w,by rw [Gax,hw]⟩
  obtain ⟨δ,hδ,hδV⟩:=hK.exists_thickening_subset_open hVo hKV
  let σ:=min δ k/2
  have hσ:0<σ:=half_pos (lt_min hδ B.af.h_pos)
  have hσδ:σ<δ:=(half_lt_self (lt_min hδ B.af.h_pos)).trans_le (min_le_left _ _)
  have hσk:σ<k:=(half_lt_self (lt_min hδ B.af.h_pos)).trans_le (min_le_right _ _)
  have hSub:S (r/2)⊆S r:=fun z hz=>⟨hz.1,hz.2.trans (half_lt_self hr)⟩
  have hEi:InjOn E.T (S (r/2)):=hTi.mono hSub
  refine ⟨E,r/2,σ,half_pos hr,(half_lt_self hr).trans hrh,hσ,hσk,hEi,?_⟩
  intro z hz
  let n:ℤ:=⌊z.re⌋
  let v:=z-(n:ℂ)
  have hvR:v.re∈Icc (0:ℝ) 1:=by
    change z.re-(n:ℝ)∈Icc (0:ℝ) 1
    change Int.fract z.re∈Icc (0:ℝ) 1
    exact ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have hvI:v.im=z.im:=by simp [v]
  have hKpoint:(v.re:ℂ)∈K:=by exact ⟨by simpa using hvR,by simp⟩
  have hvDist:dist v (v.re:ℂ)<δ:=by
    rw [dist_eq_norm,show v-(v.re:ℂ)=(v.im:ℂ)*I by linear_combination (Complex.re_add_im v).symm,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hvI.symm ▸ hz.1.le),norm_I,mul_one,hvI]
    exact hz.2.trans hσδ
  obtain ⟨w,hw,hwv⟩:=hδV (Metric.mem_thickening_iff.mpr ⟨_,hKpoint,hvDist⟩)
  have hwS:w∈S (r/2):=hPos w hw (by rw [hwv,hvI];exact hz.1)
  have hTw:T w=v:=(GE hwS).symm.trans hwv
  have hwS':w∈S h:=hrSub ⟨hwS.1,hwS.2.trans (half_lt_self hr)⟩
  refine ⟨w+n,CanonicalIdeal.add_mem hwS n,?_⟩
  change T (w+n)=z
  rw [hInt w hwS' n,he1,Int.cast_one,mul_one,hTw]
  dsimp [v];ring


end GeneralMultibrot.CanonicalActualRadialCollarLift

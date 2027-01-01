/-
Private general-degree Multibrot AL5.1.3. A genuine nonproper analytic
map between actual filled complements induces exact marked degree-one
inner-end transport if it transports the whole compact lower filter
and is physically injective on one true low collar. Different physical
compact copies may be used. No globally conformal cap homeomorphism,
common global ordinary coordinate, physical LC, or outer-end marking
is required. Positivity and the exact index 1 are derived, not assumed.
-/
module
public import GeneralMultibrot.ActualLowEndLiftDeck
public import GeneralMultibrot.ActualLowEndPositiveDeck
public import GeneralMultibrot.CanonicalCrossSurfaceFarMarking
public import GeneralMultibrot.CanonicalActualPeripheralFiberCount

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualLowEndLiftDeck GeneralMultibrot.ActualLowEndPositiveDeck
noncomputable section
namespace GeneralMultibrot.ActualLocalInnerEndTransport
set_option maxHeartbeats 1900000

/-- Exact marked transport at one physical inner end of an actual
nonproper surface map. The two original filled charts need only agree
conformally in a low physical neighborhood, not globally. -/
theorem actual_inner_end_transport_from_local_injectivity {X Y:Set ℂ}{N N':Filter ℂ}
    {P Q J θ θ':ℂ→ℂ}{h k:ℝ}(A:UniversalEnd X N θ P h)(B:UniversalEnd Y N' θ' Q k)
    (Jd:DifferentiableOn ℂ J X)(Jm:MapsTo J X Y)
    (hEnd:∀O∈N',∃δ>0,∀z∈S h,z.im<δ→J (P z)∈O)
    (hLocal:∃τ>0,InjOn J (P '' S τ)):
    Nonempty (EndTransport P Q J h k):=by
  obtain ⟨e,T,Td,Tm,Te,Tp,Tlow⟩:=actual_low_end_lift_with_deck A B Jd Jm hEnd
  have he:0<e:=actual_horizontal_lower_positive_deck A.af.h_pos Td Tm Tp Tlow
  obtain ⟨τ,hτ,hJi⟩:=hLocal
  obtain ⟨ε,hε,hPi⟩:=A.af.inj
  let r:=min h (min τ ε)/2
  have hrmin:0<min h (min τ ε):=lt_min A.af.h_pos (lt_min hτ hε)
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
  exact ⟨⟨T,b,Td,Tm,Te,fun z hz=>by rw [Tp z hz,he1,Int.cast_one],bc,bm,bSurj,
    fun x=>by rw [bp,he1,Int.cast_one],hLowGlobal⟩⟩

end GeneralMultibrot.ActualLocalInnerEndTransport

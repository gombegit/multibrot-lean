/-
Private general-degree Multibrot AL6.3. The exact ordinary
physical marks of each base sewn end under the genuine global
projection are conjugated by its same degree-one real mark lift.
Independent chosen actual physical universal ends are allowed;
both directions are genuine conformal lifts, not merely symbolic
circle labels.
-/
module
public import GeneralMultibrot.ActualFilledBaseProjection
public import GeneralMultibrot.ActualBaseAFConjugation
public import GeneralMultibrot.ActualLocalInnerEndTransport
public import GeneralMultibrot.ActualFineReturnPeripheralDegree
public import GeneralMultibrot.CanonicalActualMarkRayCoverTransport

@[expose] public section
open Set Filter Topology Function
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualBaseAFConjugation
open GeneralMultibrot.ActualLocalInnerEndTransport
open GeneralMultibrot.ActualFineReturnPeripheralDegree
noncomputable section
namespace GeneralMultibrot.ActualFilledEndData
set_option maxHeartbeats 2000000

/-- Chosen genuine physical ordinary inner end at depth zero
has the exact degree-one real transport of the original sewn
end, with a genuine holomorphic inverse over the entire
universal strips. The physical ordinary angular limit of Q∘P
is that original transferred mark, not a newly chosen label.
-/
theorem actual_filled_base_inner_mark_conjugation {V K C L:Set ℂ}
    (hV:IsOpen V)(hVs:IsSimplyConnected V)(hVb:Bornology.IsBounded V)
    (hK:IsCompact K)(hKn:K.Nonempty)(hKV:K⊆V)
    (A:FilledEnd (V\K) K)(hC:IsCompact C)(hCK:C⊆K)(hLC:L⊆C)
    {θ θ' P Q:ℂ→ℂ}{h k:ℝ}
    (U:UniversalEnd (A.D\A.H '' C) (𝓝ˢ (A.H '' L)) θ P h)
    (B:UniversalEnd (V\C) (𝓝ˢ L) θ' Q k)(R':ReflectedOrdinaryEnd θ' Q k):
    ∃ T:EndTransport P Q A.Q h k,∃ T':ℂ→ℂ,
      Lift (A.Q∘P) Q h k T.T T' ∧
      ∀x:ℝ,Tendsto (θ'∘A.Q∘P) (𝓝[S h] (x:ℂ)) (𝓝 (R'.axisPhase (T.k x))):=by
  let X:=A.D\A.H '' C
  let Y:=V\C
  have hXD:X⊆A.D:=sdiff_subset
  have hYV:Y⊆V:=sdiff_subset
  have hXo:IsOpen X:=A.Dopen.sdiff (hC.image A.H.continuous).isClosed
  have hBij:=actual_filled_base_projection_bijective hV hVs hVb hK hKn hKV A
  have hBijXY:BijOn A.Q X Y:=actual_filled_base_complement_bijective A hBij hCK
  have hLD:A.H '' L⊆A.D:=(image_mono (hLC.trans hCK)).trans (A.HC.symm ▸ A.CD)
  have hQL:MapsTo A.Q (A.H '' L) L:=by
    rintro _ ⟨y,hy,rfl⟩
    have he:A.Q (A.H y)=y:=A.QH (A.KV (hCK (hLC hy)))
    rwa [he]
  have hEnd:=actual_local_physical_cover_end_approach A.Dopen hXD hLD A.Qdiff.continuousOn hQL U.af
  have hLocal:∃τ>0,InjOn A.Q (P '' S τ):=by
    refine ⟨h/2,half_pos U.af.h_pos,hBij.injOn.mono ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hXD (U.af.maps (half_sub U.af.h_pos hz))
  obtain ⟨T⟩:=actual_inner_end_transport_from_local_injectivity U B
    (A.Qdiff.mono hXD) hBijXY.mapsTo hEnd hLocal
  obtain ⟨e,heD,heV,heQ,hRd,hRH⟩:=actual_filled_base_biholomorphism
    hV hVs hVb hK hKn hKV A
  let R:ℂ→ℂ:=e.symm
  have hRG:∀x∈A.D,R (A.Q x)=x:=by
    intro x hx;change e.symm (A.Q x)=x
    rw [←heQ x];exact e.left_inv (heD.symm ▸ hx)
  have hGR:∀y∈V,A.Q (R y)=y:=by
    intro y hy;change A.Q (e.symm y)=y
    rw [←heQ (e.symm y)];exact e.right_inv (heV.symm ▸ hy)
  have hRm:MapsTo R Y X:=by
    intro y hy
    obtain ⟨x,hx,he⟩:=hBijXY.surjOn hy
    rwa [←he,hRG _ (hXD hx)]
  have Push:AF Y (𝓝ˢ L) (A.Q∘P) h:=
    actual_biholomorphic_AF_push U.af hXo
      (A.Qdiff.mono hXD) (fun z hz=>A.Qregular z (hXD hz)) hBijXY.mapsTo
      (hRd.mono hYV) hRm (fun x hx=>hRG x (hXD hx)) (fun y hy=>hGR y (hYV hy)) hEnd
  let z:ℂ:=(h/2:ℝ)*Complex.I
  have hz:z∈S h:=by simp [z,S,U.af.h_pos]
  obtain ⟨G,G',hLift,hG⟩:=Push.exists_lift B.af hz (T.m hz) (T.c z hz).symm
  have hMatch:∀w∈S h,G w=T.T w:=B.af.uniq
    (GeneralMultibrot.CanonicalStripAutomorphism.convex_S h).isPreconnected
    hLift.d.continuousOn T.d.continuousOn hLift.m
    (fun w hw=>(hLift.c w hw).trans (T.c w hw).symm) hz hG
  have TL:Lift (A.Q∘P) Q h k T.T G':=⟨T.d,T.m,hLift.d',hLift.m',
    fun w hw=>by rw [←hMatch w hw];exact hLift.l w hw,
    fun w hw=>by rw [←hMatch _ (hLift.m' hw)];exact hLift.r w hw,T.c⟩
  refine ⟨T,G',TL,fun x=>?_⟩
  have hTS:∀ᶠ z in 𝓝[S h] (x:ℂ),T.T z∈S k:=by
    filter_upwards [self_mem_nhdsWithin] with z hz using T.m hz
  have hT: Tendsto T.T (𝓝[S h] (x:ℂ)) (𝓝[S k] (T.k x:ℂ)):=
    tendsto_nhdsWithin_iff.mpr ⟨T.low x,hTS⟩
  refine ((actual_reflected_general_phase R' (T.k x)).comp hT).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  change θ' (Q (T.T z))=θ' (A.Q (P z))
  rw [T.c _ hz]

end GeneralMultibrot.ActualFilledEndData

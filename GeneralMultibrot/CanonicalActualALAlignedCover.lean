/-
Private general-degree Multibrot AL6.3. Adjust two genuine
cover lifts by the exact integer shifts forced by the SAME
original physical path and its actual proper-map image.
The adjusted inverse real endpoint maps and both genuine
source marked positions are thereby pinned simultaneously,
so the essential class replacement can no longer select an
incorrect sheet or endpoint turn.
-/
module
public import GeneralMultibrot.CanonicalActualALCoverPinning
public import GeneralMultibrot.CanonicalActualMarkedIntervalTransport

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALCoverPinning
noncomputable section
namespace GeneralMultibrot.CanonicalActualALAlignedCover
set_option maxHeartbeats 1900000

lemma actual_strip_shift_limit (k:ℝ)(z:ℂ)(n:ℤ):
    Tendsto (fun w:ℂ=>w+(n:ℂ)) (𝓝[S k] z) (𝓝[S k] (z+n)):=by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono fun w hw=>add_mem hw n⟩
  exact (continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Adjust the forward and reverse actual cover lifts, including
all lower and upper genuine boundary maps, by a true target deck
translate. The exact physical return remains unchanged. -/
def shiftedMarkedCoverIso {Y:Set ℂ}{N:Filter ℂ}{P Q F:ℂ→ℂ}{h k:ℝ}
    (A:AF Y N Q k)(C:MarkedCoverIso P Q F h k)(n:ℤ):MarkedCoverIso P Q F h k where
  T:=fun z=>C.T z+n
  R:=fun z=>C.R (z-n)
  e:=C.e
  ep:=C.ep
  Td:=C.Td.add_const _
  Rd:=C.Rd.comp (by fun_prop) (fun z hz=>by simpa [sub_eq_add_neg] using add_mem hz (-n))
  Tm:=fun z hz=>add_mem (C.Tm hz) n
  Rm:=fun z hz=>C.Rm (by simpa [sub_eq_add_neg] using add_mem hz (-n))
  RT:=fun z hz=>by rw [add_sub_cancel_right,C.RT _ hz]
  TR:=fun z hz=>by rw [C.TR _ (by simpa [sub_eq_add_neg] using add_mem hz (-n)),sub_add_cancel]
  phys:=fun z hz=>(A.per (C.Tm hz) n).trans (C.phys z hz)
  per:=fun z hz=>by rw [C.per _ hz];ring
  low:=by
    intro ε hε;obtain ⟨δ,hδ,hLow⟩:=C.low ε hε
    exact ⟨δ,hδ,fun z hz hzδ=>by simpa using hLow z hz hzδ⟩
  rlow:=by
    intro ε hε;obtain ⟨δ,hδ,hLow⟩:=C.rlow ε hε
    exact ⟨δ,hδ,fun z hz hzδ=>hLow _ (by simpa [sub_eq_add_neg] using add_mem hz (-n)) (by simpa using hzδ)⟩
  b:=fun x=>C.b x+n
  a:=fun y=>C.a (y-n)
  bm:=fun x y hxy=>add_lt_add_left (C.bm hxy) _
  am:=fun x y hxy=>C.am (sub_lt_sub_right hxy _)
  ab:=fun x=>by rw [add_sub_cancel_right,C.ab]
  ba:=fun x=>by rw [C.ba,sub_add_cancel]
  blo:=fun x=>by simpa using (C.blo x).add_const (n:ℂ)
  alo:=fun y=>by
    have hShift:=actual_strip_shift_limit k (y:ℂ) (-n)
    have hLim: Tendsto (fun z:ℂ=>z-n) (𝓝[S k] (y:ℂ)) (𝓝[S k] ((y-(n:ℝ)):ℂ)):=by
      simpa [sub_eq_add_neg] using hShift
    exact (C.alo (y-n)).comp (by simpa only [Complex.ofReal_sub] using hLim)
  rup:=fun y=>by
    obtain ⟨x,hx⟩:=C.rup (y-n)
    have hShift:=actual_strip_shift_limit k ((y:ℂ)+k*Complex.I) (-n)
    have hLim:Tendsto (fun z:ℂ=>z-n) (𝓝[S k] ((y:ℂ)+k*Complex.I))
        (𝓝[S k] (((y-(n:ℝ)):ℂ)+k*Complex.I)):=by
      have he:((y:ℂ)+k*Complex.I)+((-n:ℤ):ℂ)=((y-(n:ℝ)):ℂ)+k*Complex.I:=by push_cast;ring
      rw [he] at hShift
      simpa [sub_eq_add_neg] using hShift
    exact ⟨x,hx.comp (by simpa only [Complex.ofReal_sub] using hLim)⟩

/-- Two consecutive genuine marked intervals that contain
one common nonmark are equal. Used on both actual source
and target physical ordinary ends. -/
theorem actual_consecutive_mark_interval_overlap {M:Set ℝ}{l u l' u' x:ℝ}
    (hl:l∈M)(hu:u∈M)(hl':l'∈M)(hu':u'∈M)
    (hM:Disjoint (Ioo l u) M)(hM':Disjoint (Ioo l' u') M)
    (hx:x∈Ioo l u)(hx':x∈Ioo l' u'):
    l=l'∧u=u':=by
  constructor
  · rcases lt_trichotomy l l' with he|he|he
    · exact False.elim (disjoint_left.1 hM ⟨he,hx'.1.trans hx.2⟩ hl')
    · exact he
    · exact False.elim (disjoint_left.1 hM' ⟨he,hx.1.trans hx'.2⟩ hl)
  · rcases lt_trichotomy u u' with he|he|he
    · exact False.elim (disjoint_left.1 hM' ⟨hx'.1.trans hx.2,he⟩ hu)
    · exact he
    · exact False.elim (disjoint_left.1 hM ⟨hx.1.trans hx'.2,he⟩ hu')

/-- Source ordinary consecutive marks carried to the exact
target interval by genuine reflected real inverse map; no
extra endpoint alignment assumption. -/
theorem actual_AL_pinned_interval {B C:Set ℝ}{f g:ℝ→ℝ}
    (fm:StrictMono f)(fg:∀y,f (g y)=y)
    (hMarks:∀x:ℝ,x∈B↔f x∈C)
    {l u a b x:ℝ}(hl:l∈B)(hu:u∈B)(ha:a∈C)(hb:b∈C)
    (hGap:Disjoint (Ioo l u) B)(hGap':Disjoint (Ioo a b) C)
    (hx:x∈Ioo l u)(hy:f x∈Ioo a b):
    f l=a∧f u=b:=by
  obtain ⟨_,hL,hU,hNo,_⟩:=actual_consecutive_real_marks_transport fm (fun y=>⟨g y,fg y⟩)
    hMarks (hx.1.trans hx.2) hl hu hGap
  exact actual_consecutive_mark_interval_overlap hL hU ha hb hNo hGap'
    ⟨fm hx.1,fm hx.2⟩ hy

/-- The exact two source and target lift deck choices determined
by the ORIGINAL physical gap give actual adjusted cover isos
with a true global two-end commute. Both original proper path
limits are lifted to the very same real marks. -/
theorem actual_AL_aligned_essential_isos {ι κ:Type*}
    {Y Y':Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y N P h)(HT:Sys Y' N' Q k)(a:Arc P h)(b:Arc Q k){F:ℂ→ℂ}
    (L:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    (M:MarkedCoverIso (P a.f) (Q b.f) F (h a.f) (k b.f))
    {J K J' K':Set ℝ}(α:ProperIdealPath (h a.e) 0 (h a.e) J K)
    (β:ProperIdealPath (k b.e) 0 (k b.e) J' K')
    (hPhys:∀t∈Ioo (0:I) 1,Q b.e (β.path t)=F (P a.e (α.path t)))
    {x y:ℝ}(hα:Tendsto (a.T∘(actualProperPath α).extend) (𝓝[<] (1:ℝ))
      (𝓝[S (h a.f)] (x:ℂ)))
    (hβ:Tendsto (b.T∘(actualProperPath β).extend) (𝓝[<] (1:ℝ))
      (𝓝[S (k b.f)] (y:ℂ))):
    ∃n m:ℤ,∃ L':MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e),
      ∃M':MarkedCoverIso (P a.f) (Q b.f) F (h a.f) (k b.f),
      L'=shiftedMarkedCoverIso (HT.af b.e) L n∧M'=shiftedMarkedCoverIso (HT.af b.f) M m∧
      L'.b (α.path 0).re=(β.path 0).re∧M'.b x=y∧
      (∀z∈S (h a.e),b.T (L'.T z)=M'.T (a.T z)):=by
  obtain ⟨n,m,hn,hm,hSq⟩:=actual_AL_pin_essential_square HS HT a b L M α β hPhys hα hβ
  let L':=shiftedMarkedCoverIso (HT.af b.e) L n
  let M':=shiftedMarkedCoverIso (HT.af b.f) M m
  have h0α:=actual_proper_lower_start_limit α
  have h0β:=actual_proper_lower_start_limit β
  have h0L: Tendsto (L'.T∘(actualProperPath α).extend) (𝓝[>] (0:ℝ)) (𝓝 (L'.b (α.path 0).re:ℂ)):=
    (L'.blo _).comp h0α
  have h0eq:(L'.T∘(actualProperPath α).extend)=ᶠ[𝓝[>] (0:ℝ)] (actualProperPath β).extend:=by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    change L'.T ((actualProperPath α).extend t)=(actualProperPath β).extend t
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    dsimp [L',shiftedMarkedCoverIso,actualProperPath]
    change L.T (α.path ⟨t,ht.1.le,ht.2.le⟩)+n=β.path ⟨t,ht.1.le,ht.2.le⟩
    exact (hn _ ⟨ht.1,ht.2⟩).symm
  have hNear:=tendsto_nhds_unique (h0L.congr' h0eq) (h0β.mono_right nhdsWithin_le_nhds)
  have h1M:Tendsto (M'.T∘a.T∘(actualProperPath α).extend) (𝓝[<] (1:ℝ)) (𝓝 (M'.b x:ℂ)):=
    (M'.blo _).comp hα
  have h1eq:(M'.T∘a.T∘(actualProperPath α).extend)=ᶠ[𝓝[<] (1:ℝ)] (b.T∘(actualProperPath β).extend):=by
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    change M'.T (a.T ((actualProperPath α).extend t))=b.T ((actualProperPath β).extend t)
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    dsimp [M',shiftedMarkedCoverIso,actualProperPath]
    change M.T (a.T (α.path ⟨t,ht.1.le,ht.2.le⟩))+m=b.T (β.path ⟨t,ht.1.le,ht.2.le⟩)
    exact (hm _ ⟨ht.1,ht.2⟩).symm
  have hFar:=tendsto_nhds_unique (h1M.congr' h1eq) (hβ.mono_right nhdsWithin_le_nhds)
  exact ⟨n,m,L',M',rfl,rfl,by simpa using congrArg Complex.re hNear,
    by simpa using congrArg Complex.re hFar,by simpa [L',M',shiftedMarkedCoverIso] using hSq⟩

end GeneralMultibrot.CanonicalActualALAlignedCover

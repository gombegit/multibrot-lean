/-
DL5 final exact common-side endpoint inequalities: the same selected
actual excursion is over the WHOLE shared free side, not merely one
interior chosen free mark. Each interior mark uses a second adjacent
free mark and the true compact-contact wrong-side obstruction.
-/
module
public import GeneralMultibrot.ActualDLNestedEndpointOrder
public import GeneralMultibrot.ActualDLCompleteContactExcursion

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1300000

/-- The very same actual new-strip excursion has one real endpoint
before EVERY interior mark of the common free side and the other
after EVERY such mark. This is the exact DL Lemma5 over-side meaning. -/
theorem actual_arc_over_common_side_of_contacts {h k:ℝ}(hh:0<h)(hk:0<k)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S k))(Jm:MapsTo J (S k) (S h))(Ji:InjOn J (S k))
    (hTop:∀r∈Ioo 0 h,∃ δ > 0, ∀ z ∈ S k, k - δ < z.im → r < (J z).im)
    {u v:ℝ}{b:ℝ→ℝ}(bMono:StrictMonoOn b (Ioo u v))
    (bLim:∀x∈Ioo u v,Tendsto J (𝓝[S k] (b x:ℂ)) (𝓝 (x:ℂ)))
    {g ζ:ℝ→ℂ}(hgc:ContinuousOn g (Icc 0 1))
    (hgJ:∀t∈Ioo 0 1,ζ t∈S k∧g t=J (ζ t))
    {x y a c:ℝ}(hx:x≤u)(hy:v≤y)
    (hC:ContactWitness h k J x (g 0))(hD:ContactWitness h k J y (g 1))
    (hζ0:Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝 (a:ℂ)))
    (hζ1:Tendsto ζ (𝓝[<] (1:ℝ)) (𝓝 (c:ℂ))):
    ∀w∈Ioo u v,a≤b w∧b w≤c:=by
  intro w hw
  refine ⟨?_ ,?_⟩
  · by_contra! ha
    let w':ℝ:=(w+v)/2
    have hww':w<w':=by dsimp [w'];linarith [hw.2]
    have hw'v:w'<v:=by dsimp [w'];linarith [hw.2]
    have hw':w'∈Ioo u v:=⟨hw.1.trans hww',hw'v⟩
    obtain ⟨C,hCc,hCp,hxC,h0C,hCx⟩:=hC
    exact actual_nested_endpoint_wrong_side hh hk Jd Jm Ji hTop (bLim w hw) (bLim w' hw')
      hCc hCp hxC hCx hgc h0C hgJ hζ0
      (Or.inl ⟨hx.trans_lt hw.1,hww',bMono hw hw' hww',ha⟩)
  · by_contra! hc
    let w':ℝ:=(u+w)/2
    have huw':u<w':=by dsimp [w'];linarith [hw.1]
    have hw'w:w'<w:=by dsimp [w'];linarith [hw.1]
    have hw':w'∈Ioo u v:=⟨huw',hw'w.trans hw.2⟩
    obtain ⟨D,hDc,hDp,hyD,h1D,hDy⟩:=hD
    let f:ℝ→ℝ:=fun t=>1-t
    have fc:Continuous f:=continuous_const.sub continuous_id
    have fm:MapsTo f (Icc 0 1) (Icc 0 1):=fun t ht=>⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    have fm':MapsTo f (Ioo 0 1) (Ioo 0 1):=fun t ht=>⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
    have hfl:Tendsto f (𝓝[>] (0:ℝ)) (𝓝[<] 1):=by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa [f] using fc.continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_lt_self _ ht
    exact actual_nested_endpoint_wrong_side hh hk Jd Jm Ji hTop (bLim w hw) (bLim w' hw')
      hDc hDp hyD hDy (g:=g∘f) (γ:=ζ∘f) (hgc.comp fc.continuousOn fm) (by simpa [f] using h1D)
      (fun t ht=>hgJ _ (fm' ht)) (hζ1.comp hfl)
      (Or.inr ⟨hw'w,hw.2.trans_le hy,bMono hw' hw hw'w,hc⟩)

end GeneralMultibrot.ActualDLRealAttachment

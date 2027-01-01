/- The free side selected for the spiral alternative really is one
integer translate of a single fixed physical side. Both the nested
degree-one lift and the full return carry the exact same translate;
no independent modulo-one normalizations of either endpoint. -/
module
public import GeneralMultibrot.ActualDLSpiralOriginalRegistry
public import GeneralMultibrot.ActualDLTranslatedSideCalibration
public import GeneralMultibrot.ActualDLNestedAnchorSideOrder

@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1800000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Literal translate of a common free-side transition. -/
theorem actual_shift_common_free_side {U K T:Set ℂ}
    (A:RingCoordinates U K)(B:RingCoordinates U T)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    {J:ℂ→ℂ}(Jp:∀z∈S B.h,J (z+1)=J z+1)
    {a c:ℝ}{b:ℝ→ℝ}
    (hb:StrictMonoOn b (Ioo a c))
    (hBack:∀x∈Ioo a c,Tendsto J (𝓝[S B.h] (b x:ℂ)) (𝓝 (x:ℂ)))
    (hFree:∀x∈Ioo a c,RA.axisPhase x∉closure (A.theta '' (T\K)))
    (n:ℤ):
    let b':ℝ→ℝ:=fun x=>b (x-n)+n
    StrictMonoOn b' (Ioo (a+n) (c+n))∧
    (∀x∈Ioo (a+n) (c+n),Tendsto J (𝓝[S B.h] (b' x:ℂ)) (𝓝 (x:ℂ)))∧
    (∀x∈Ioo (a+n) (c+n),RA.axisPhase x∉closure (A.theta '' (T\K))) :=by
  dsimp only
  have hm:∀x∈Ioo (a+n) (c+n),x-(n:ℝ)∈Ioo a c:=fun x hx=>⟨by linarith [hx.1],by linarith [hx.2]⟩
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy hxy
    dsimp only
    linarith [hb (hm x hx) (hm y hy) (sub_lt_sub_right hxy _)]
  · intro x hx
    let t:=b (x-(n:ℝ))
    let P:ℂ→ℂ:=fun z=>z-(n:ℂ)
    have hPc:Continuous P:=continuous_id.sub continuous_const
    have hP:Tendsto P (𝓝[S B.h] ((t+(n:ℝ):ℝ):ℂ)) (𝓝[S B.h] (t:ℂ)):=by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have he:P ((t+(n:ℝ):ℝ):ℂ)=(t:ℂ):=by dsimp [P];push_cast;ring
        rw [←he]
        exact hPc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        simpa only [P,sub_eq_add_neg,Int.cast_neg] using CanonicalIdeal.add_mem hz (-n)
    have hL:=((hBack (x-(n:ℝ)) (hm _ hx)).comp hP).add_const (n:ℂ)
    have hEq:(fun z=>J (P z)+(n:ℂ))=ᶠ[𝓝[S B.h] ((t+(n:ℝ):ℝ):ℂ)] J:=by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hp:P z∈S B.h:=by simpa only [P,sub_eq_add_neg,Int.cast_neg] using CanonicalIdeal.add_mem hz (-n)
      rw [←actual_nested_lift_period_int Jp (P z) hp n]
      simp [P]
    change Tendsto J (𝓝[S B.h] ((t+(n:ℝ):ℝ):ℂ)) (𝓝 (x:ℂ))
    simpa only [Complex.ofReal_sub,Complex.ofReal_intCast,sub_add_cancel] using hL.congr' hEq
  · intro x hx
    have he:=RA.axisPhase_period (x-(n:ℝ)) n
    rw [sub_add_cancel] at he
    rw [he]
    exact hFree _ (hm _ hx)

/-- A genuine given old-strip prefix, with exact completed endpoint
labels. No side-selection field is assumed. -/
structure SpiralCompletedPrefix {U K T:Set ℂ}
    (A:RingCoordinates U K)(RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    (γ:Curve Ipar ℂ) where
  g:ℝ→ℂ
  gc:Continuous g
  gd:DifferentiableOn ℝ g Ipar
  gm:MapsTo g Ipar (S A.h)
  simple:InjOn (A.P∘g) Ipar
  curve:γ=smoothCurve (A.P∘g) (A.chart.af.diff.continuousOn.comp gd.continuousOn gm)
  Γ:ℝ→ℂ
  Γc:Continuous Γ
  physical:∀t∈Ipar,Γ t=A.P (g t)
  beginPt:Γ 0∈T
  end':Γ 1∈T
  x:ℝ
  y:ℝ
  first:MixedContactLabel (T:=T) A RA x (g 0)
  last:MixedContactLabel (T:=T) A RA y (g 1)

/-- One fixed physical free side yields every actual spiral
selection once its literal integer translate separates the
two completed mark labels of the physical prefix. -/
theorem actual_spiral_translated_prefix_selection {U K T V Q:Set ℂ}
    (A:RingCoordinates U K)(B:RingCoordinates U T)(C:RingCoordinates V Q)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    {J:ℂ→ℂ}(Jp:∀z∈S B.h,J (z+1)=J z+1)
    {f:ℂ→ℂ}{D:ℕ}(R:ActualWaveReturnCover B C f D)
    {u v a c:ℝ}{b:ℝ→ℝ}(hac:a<c)
    (hb:StrictMonoOn b (Ioo a c))
    (hBack:∀x∈Ioo a c,Tendsto J (𝓝[S B.h] (b x:ℂ)) (𝓝 (x:ℂ)))
    (hFree:∀x∈Ioo a c,RA.axisPhase x∉closure (A.theta '' (T\K)))
    (j:ℤ)(hCal:∀z∈Ioo u v,∃w∈Ioo a c,R.ν (b w)=z+(j:ℝ))
    {γ:Curve Ipar ℂ}(P:SpiralCompletedPrefix (T:=T) A RA γ)
    (n:ℤ)(hOrder:(P.x≤a+n∧c+n≤P.y)∨(P.y≤a+n∧c+n≤P.x)):
    Nonempty (SpiralPrefixSelection A B C RA J R u v γ):=by
  let b':ℝ→ℝ:=fun x=>b (x-n)+n
  obtain ⟨hM,hB,hF⟩:=actual_shift_common_free_side A B RA Jp hb hBack hFree n
  have hC:∀z∈Ioo u v,∃w∈Ioo (a+n) (c+n),R.ν (b' w)=z+((j+n*(D:ℤ):ℤ):ℝ):=by
    intro z hz
    obtain ⟨w,hw,he⟩:=hCal z hz
    refine ⟨w+n,⟨by linarith [hw.1],by linarith [hw.2]⟩,?_⟩
    dsimp [b']
    rw [add_sub_cancel_right,actual_real_return_integer_period R.νp,he]
    push_cast
    ring
  exact ⟨{
    g:=P.g,gc:=P.gc,gd:=P.gd,gm:=P.gm,simple:=P.simple,curve:=P.curve
    Γ:=P.Γ,Γc:=P.Γc,physical:=P.physical,beginPt:=P.beginPt,end':=P.end'
    a:=a+n,c:=c+n,ac:=by linarith,b:=b',mono:=hM,back:=hB,free:=hF
    x:=P.x,y:=P.y,first:=P.first,last:=P.last,order:=hOrder,j:=j+n*(D:ℤ),cal:=hC }⟩

/-- A large signed old real winding and a unit-bounded aligned
terminal return mark force one common free-side translate to
separate the two actual physical contact labels. The terminal
label is compared by the genuine nested-strip order theorem,
not an affine approximation of the angular map. -/
theorem actual_spiral_corridor_prefix_selection {U K T V Q:Set ℂ}
    (A:RingCoordinates U K)(B:RingCoordinates U T)(C:RingCoordinates V Q)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S B.h))(Jm:MapsTo J (S B.h) (S A.h))
    (Ji:InjOn J (S B.h))(Jp:∀z∈S B.h,J (z+1)=J z+1)
    (hTop:∀ r ∈ Ioo (0:ℝ) A.h, ∃ δ > 0, ∀ z ∈ S B.h, B.h - δ < z.im → r < (J z).im)
    {f:ℂ→ℂ}{D:ℕ}(hD:2≤D)(R:ActualWaveReturnCover B C f D)
    {u v a c a₀ y₀:ℝ}{b:ℝ→ℝ}(hac:a<c)(ha:a₀≤a)(hc:c≤a₀+1)
    (hb:StrictMonoOn b (Ioo a c))
    (hBack:∀x∈Ioo a c,Tendsto J (𝓝[S B.h] (b x:ℂ)) (𝓝 (x:ℂ)))
    (hFree:∀x∈Ioo a c,RA.axisPhase x∉closure (A.theta '' (T\K)))
    (hBand:∀x∈Ioo a c, R.ν (b x)∈Icc (y₀-(D:ℝ)) (y₀+(D:ℝ)))
    (j:ℤ)(hCal:∀z∈Ioo u v,∃w∈Ioo a c,R.ν (b w)=z+(j:ℝ))
    {γ:Curve Ipar ℂ}(P:SpiralCompletedPrefix (T:=T) A RA γ)
    {g₁ γ₁:ℝ→ℂ}(gc₁:ContinuousOn g₁ (Icc 0 1))
    (hg₁:∀t∈Ipar,γ₁ t∈S B.h∧g₁ t=J (γ₁ t))
    (hC₁:ContactWitness A.h B.h J P.y (g₁ 0))
    {η:ℝ}(hη:Tendsto γ₁ (𝓝[>] (0:ℝ)) (𝓝 (η:ℂ)))
    (hSpiral:(17<P.x-a₀∧R.ν η-y₀≤P.x-a₀+1)∨
      (P.x-a₀< -17∧P.x-a₀-1≤R.ν η-y₀)):
    Nonempty (SpiralPrefixSelection A B C RA J R u v γ):=by
  have hD':(2:ℝ)≤D:=by exact_mod_cast hD
  have hDp:0<(D:ℝ):=by linarith
  let X:=P.x-a₀
  rcases hSpiral with h|h
  · let n:ℤ:=⌊X⌋-2
    have hnL:X-3<(n:ℝ):=by dsimp [n];push_cast;linarith [Int.lt_floor_add_one X]
    have hnU:(n:ℝ)≤X-2:=by dsimp [n];push_cast;linarith [Int.floor_le X]
    let b':ℝ→ℝ:=fun x=>b (x-n)+n
    obtain ⟨hM,hB,_⟩:=actual_shift_common_free_side A B RA Jp hb hBack hFree n
    have hSide:∀w∈Ioo (a+n) (c+n),η<b' w:=by
      intro w hw
      have hw':w-(n:ℝ)∈Ioo a c:=⟨by linarith [hw.1],by linarith [hw.2]⟩
      have he:=actual_real_return_integer_period R.νp (b (w-(n:ℝ))) n
      have hh:=hBand _ hw'
      have hL:=mul_lt_mul_of_pos_left (show X-4<(n:ℝ)-1 by linarith) hDp
      have hL':=mul_le_mul_of_nonneg_right hD' (show 0≤X-4 by dsimp [X];linarith [h.1])
      have hLt:R.ν η<R.ν (b' w):=by
        dsimp [b'] at ⊢
        rw [he]
        dsimp [X] at hL hL'
        nlinarith [h.1,h.2,hh.1]
      exact (R.νm.lt_iff_lt).mp hLt
    have hOrd: P.y≤a+n:=(actual_nested_free_side_orders_contact A.chart.af.h_pos B.chart.af.h_pos
      Jd Jm Ji hTop (show a+(n:ℝ)<c+n by linarith) hM hB gc₁ hg₁ hC₁ hη).1 hSide
    apply actual_spiral_translated_prefix_selection A B C RA Jp R hac hb hBack hFree j hCal P n
    exact Or.inr ⟨hOrd,by dsimp [X] at hnU;linarith⟩
  · let n:ℤ:=⌈X⌉+2
    have hnL:X+2≤(n:ℝ):=by dsimp [n];push_cast;linarith [Int.le_ceil X]
    have hnU:(n:ℝ)<X+3:=by dsimp [n];push_cast;linarith [Int.ceil_lt_add_one X]
    let b':ℝ→ℝ:=fun x=>b (x-n)+n
    obtain ⟨hM,hB,_⟩:=actual_shift_common_free_side A B RA Jp hb hBack hFree n
    have hSide:∀w∈Ioo (a+n) (c+n),b' w<η:=by
      intro w hw
      have hw':w-(n:ℝ)∈Ioo a c:=⟨by linarith [hw.1],by linarith [hw.2]⟩
      have he:=actual_real_return_integer_period R.νp (b (w-(n:ℝ))) n
      have hh:=hBand _ hw'
      have hL:=mul_lt_mul_of_pos_left (show (n:ℝ)+1<X+4 by linarith) hDp
      have hL':=mul_le_mul_of_nonpos_right hD' (show X+4≤0 by dsimp [X];linarith [h.1])
      have hLt:R.ν (b' w)<R.ν η:=by
        dsimp [b'] at ⊢
        rw [he]
        dsimp [X] at hL hL'
        nlinarith [h.1,h.2,hh.2]
      exact (R.νm.lt_iff_lt).mp hLt
    have hOrd:c+n≤P.y:=(actual_nested_free_side_orders_contact A.chart.af.h_pos B.chart.af.h_pos
      Jd Jm Ji hTop (show a+(n:ℝ)<c+n by linarith) hM hB gc₁ hg₁ hC₁ hη).2 hSide
    apply actual_spiral_translated_prefix_selection A B C RA Jp R hac hb hBack hFree j hCal P n
    exact Or.inl ⟨by dsimp [X] at hnL;linarith,hOrd⟩

end GeneralMultibrot.ActualDLRealAttachment

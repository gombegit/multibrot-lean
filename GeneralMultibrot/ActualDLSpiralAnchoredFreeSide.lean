/- A genuine common free side can be put in the literal turn
starting at the occupied old attachment mark. The corresponding
new return coordinate is confined to one true degree-sized turn,
using the exact topological contact order, not an affine angle. -/
module
public import GeneralMultibrot.ActualDLSpiralTranslatedSelection
public import GeneralMultibrot.ActualDLNestedCompletedContact
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1700000

/-- The anchor is a genuine occupied added-obstacle mark. -/
theorem actual_added_contact_mark_occupied {U K T:Set ℂ}
    (A:RingCoordinates U K)(RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    {x:ℝ}{z:ℂ}(hx:MixedContactLabel (T:=T) A RA x z)
    (hz:z∈S A.h):
    RA.axisPhase x∈closure (A.theta '' (T\K)):=by
  rcases hx with h|⟨D,_,_,_,he⟩
  · rw [h] at hz
    exact False.elim (by simpa [S] using hz.1)
  · rw [←he]
    exact D.phase_in_obstacle_closure

/-- Normalize any actual common free side to the turn of the
specified occupied mark, retaining the exact target interval
and its single integer return calibration. -/
theorem actual_free_side_in_occupied_turn {U K T V Q:Set ℂ}
    (A:RingCoordinates U K)(B:RingCoordinates U T)(C:RingCoordinates V Q)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    {J:ℂ→ℂ}(Jp:∀z∈S B.h,J (z+1)=J z+1)
    {f:ℂ→ℂ}{D:ℕ}(R:ActualWaveReturnCover B C f D)
    {a c x₀ u v:ℝ}(hac:a<c)(hc:c≤a+1)
    (hOcc:RA.axisPhase x₀∈closure (A.theta '' (T\K)))
    {b:ℝ→ℝ}(hb:StrictMonoOn b (Ioo a c))
    (hBack:∀x∈Ioo a c,Tendsto J (𝓝[S B.h] (b x:ℂ)) (𝓝 (x:ℂ)))
    (hFree:∀x∈Ioo a c,RA.axisPhase x∉closure (A.theta '' (T\K)))
    (j:ℤ)(hCal:∀z∈Ioo u v,∃w∈Ioo a c,R.ν (b w)=z+(j:ℝ)):
    ∃a' c':ℝ,∃b':ℝ→ℝ,∃j':ℤ,x₀≤a'∧a'<c'∧c'≤x₀+1∧
      StrictMonoOn b' (Ioo a' c')∧
      (∀x∈Ioo a' c',Tendsto J (𝓝[S B.h] (b' x:ℂ)) (𝓝 (x:ℂ)))∧
      (∀x∈Ioo a' c',RA.axisPhase x∉closure (A.theta '' (T\K)))∧
      ∀z∈Ioo u v,∃w∈Ioo a' c',R.ν (b' w)=z+(j':ℝ):=by
  let n:ℤ:=⌈x₀-a⌉
  have hnL:x₀-a≤(n:ℝ):=Int.le_ceil _
  have hnU:(n:ℝ)<x₀-a+1:=Int.ceil_lt_add_one _
  let b':ℝ→ℝ:=fun x=>b (x-n)+n
  obtain ⟨hM,hB,hF⟩:=actual_shift_common_free_side A B RA Jp hb hBack hFree n
  have hc':c+(n:ℝ)≤x₀+1:=by
    by_contra! h
    have hIn:x₀+1∈Ioo (a+n) (c+n):=⟨by linarith,h⟩
    exact hF _ hIn (by rwa [show x₀+1=(x₀+(1:ℤ):ℝ) by simp,RA.axisPhase_period])
  refine ⟨a+n,c+n,b',j+n*(D:ℤ),by linarith,by linarith,hc',hM,hB,hF,?_⟩
  intro z hz
  obtain ⟨w,hw,he⟩:=hCal z hz
  refine ⟨w+n,⟨by linarith [hw.1],by linarith [hw.2]⟩,?_⟩
  dsimp [b']
  rw [add_sub_cancel_right,actual_real_return_integer_period R.νp,he]
  push_cast
  ring

/-- A side in one occupied anchor turn is in the corresponding
one turn of the actual enlarged-hole boundary, and therefore
in one degree-D turn of its true return. -/
theorem actual_spiral_free_side_anchor_band {U K T V Q:Set ℂ}
    (A:RingCoordinates U K)(B:RingCoordinates U T)(C:RingCoordinates V Q)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S B.h))(Jm:MapsTo J (S B.h) (S A.h))
    (Ji:InjOn J (S B.h))(Jp:∀z∈S B.h,J (z+1)=J z+1)
    (hTop:∀ r ∈ Ioo (0:ℝ) A.h, ∃ δ > 0, ∀ z ∈ S B.h, B.h - δ < z.im → r < (J z).im)
    {f:ℂ→ℂ}{D:ℕ}(R:ActualWaveReturnCover B C f D)
    {a c a₀:ℝ}(ha:a₀≤a)(hc:c≤a₀+1)
    {b:ℝ→ℝ}(hb:StrictMonoOn b (Ioo a c))
    (hBack:∀x∈Ioo a c,Tendsto J (𝓝[S B.h] (b x:ℂ)) (𝓝 (x:ℂ)))
    (hFree:∀x∈Ioo a c,RA.axisPhase x∉closure (A.theta '' (T\K)))
    {g γ:ℝ→ℂ}(gc:ContinuousOn g (Icc 0 1))
    (hg:∀t∈Ioo 0 1,γ t∈S B.h∧g t=J (γ t))
    (hC:ContactWitness A.h B.h J a₀ (g 0))
    {η₀:ℝ}(hL:Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 (η₀:ℂ))):
    ∀x∈Ioo a c, R.ν (b x)∈Ioo (R.ν η₀) (R.ν η₀+(D:ℝ)):=by
  obtain ⟨hL₁,_⟩:=actual_nested_anchor_orders_free_side A.chart.af.h_pos B.chart.af.h_pos
    Jd Jm Ji hTop hb hBack gc hg hC hL
  obtain ⟨hM,hB,_⟩:=actual_shift_common_free_side A B RA Jp hb hBack hFree (-1:ℤ)
  obtain ⟨_,hL₂⟩:=actual_nested_anchor_orders_free_side A.chart.af.h_pos B.chart.af.h_pos
    Jd Jm Ji hTop hM hB gc hg hC hL
  have hRight:c+((-1:ℤ):ℝ)≤a₀:=by norm_num;linarith
  intro x hx
  have hx':x+((-1:ℤ):ℝ)∈Ioo (a+(-1:ℤ)) (c+(-1:ℤ)):=⟨by linarith [hx.1],by linarith [hx.2]⟩
  have h:=hL₂ hRight _ hx'
  have he:(x+((-1:ℤ):ℝ))-((-1:ℤ):ℝ)=x:=by ring
  change b ((x+((-1:ℤ):ℝ))-((-1:ℤ):ℝ))+((-1:ℤ):ℝ)<η₀ at h
  rw [he] at h
  have hxB:b x<η₀+1:=by norm_num at h;linarith
  exact ⟨R.νm (hL₁ ha _ hx),by rw [←R.νp];exact R.νm hxB⟩

end GeneralMultibrot.ActualDLRealAttachment

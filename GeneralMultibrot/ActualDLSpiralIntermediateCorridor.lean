/- Spiral geometry through the true intermediate inflated bush.
H4's terminal access is on E, not necessarily on the outer
fat pruned tree T. The whole selected free side is free for
both, and its single separating integer is determined using
the actual E return mark; the original larger-tree wave side
is then translated by that same integer. -/
module
public import GeneralMultibrot.ActualDLSpiralAnchoredFreeSide
public import GeneralMultibrot.ActualDLNestedObstacleContact
public import GeneralMultibrot.ActualDLCommonFreeSide
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2000000
local notation "Ipar" => Ioo (0:ℝ) 1

theorem actual_spiral_corridor_integer_order {U K T V Q:Set ℂ}
    (A:RingCoordinates U K)(B:RingCoordinates U T)(C:RingCoordinates V Q)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S B.h))(Jm:MapsTo J (S B.h) (S A.h))
    (Ji:InjOn J (S B.h))(Jp:∀z∈S B.h,J (z+1)=J z+1)
    (hTop:∀ r ∈ Ioo (0:ℝ) A.h, ∃ δ > 0, ∀ z ∈ S B.h, B.h - δ < z.im → r < (J z).im)
    {f:ℂ→ℂ}{D:ℕ}(hD:2≤D)(R:ActualWaveReturnCover B C f D)
    {a c a₀ y₀ x y:ℝ}{b:ℝ→ℝ}(hac:a<c)(ha:a₀≤a)(hc:c≤a₀+1)
    (hb:StrictMonoOn b (Ioo a c))
    (hBack:∀x∈Ioo a c,Tendsto J (𝓝[S B.h] (b x:ℂ)) (𝓝 (x:ℂ)))
    (hFree:∀x∈Ioo a c,RA.axisPhase x∉closure (A.theta '' (T\K)))
    (hBand:∀x∈Ioo a c, R.ν (b x)∈Icc (y₀-(D:ℝ)) (y₀+(D:ℝ)))
    {g₁ γ₁:ℝ→ℂ}(gc₁:ContinuousOn g₁ (Icc 0 1))
    (hg₁:∀t∈Ipar,γ₁ t∈S B.h∧g₁ t=J (γ₁ t))
    (hC₁:ContactWitness A.h B.h J y (g₁ 0))
    {η:ℝ}(hη:Tendsto γ₁ (𝓝[>] (0:ℝ)) (𝓝 (η:ℂ)))
    (hSpiral:(17<x-a₀∧R.ν η-y₀≤x-a₀+1)∨
      (x-a₀< -17∧x-a₀-1≤R.ν η-y₀)):
    ∃n:ℤ,(x≤a+n∧c+n≤y)∨(y≤a+n∧c+n≤x):=by
  have hD':(2:ℝ)≤D:=by exact_mod_cast hD
  have hDp:0<(D:ℝ):=by linarith
  let X:=x-a₀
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
    have hOrd: y≤a+n:=(actual_nested_free_side_orders_contact A.chart.af.h_pos B.chart.af.h_pos
      Jd Jm Ji hTop (show a+(n:ℝ)<c+n by linarith) hM hB gc₁ hg₁ hC₁ hη).1 hSide
    exact ⟨n,Or.inr ⟨hOrd,by dsimp [X] at hnU;linarith⟩⟩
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
    have hOrd:c+n≤y:=(actual_nested_free_side_orders_contact A.chart.af.h_pos B.chart.af.h_pos
      Jd Jm Ji hTop (show a+(n:ℝ)<c+n by linarith) hM hB gc₁ hg₁ hC₁ hη).2 hSide
    exact ⟨n,Or.inl ⟨by dsimp [X] at hnL;linarith,hOrd⟩⟩


/-- Genuine spiral side selection with the H4 anchor/terminal
marks in the actual inflated-bush ring A'. No assumption that
those two access arcs lie outside the entire fat pruned tree. -/
theorem actual_spiral_corridor_through_inflated_bush {U K E T V Q V' Q':Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(hEc:IsCompact E)(hTU:T⊆U)(hKE:K⊆E)(hET:E⊆T)
    (A:RingCoordinates U K)(A':RingCoordinates U E)(B:RingCoordinates U T)
    (C:RingCoordinates V Q)(C':RingCoordinates V' Q')
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    {J₀:ℂ→ℂ}(J₀d:DifferentiableOn ℂ J₀ (S A'.h))(J₀m:MapsTo J₀ (S A'.h) (S A.h))
    (J₀i:InjOn J₀ (S A'.h))(J₀e:∀z∈S A'.h,A.P (J₀ z)=A'.P z)
    (J₀p:∀z∈S A'.h,J₀ (z+1)=J₀ z+1)(J₀Im:J₀ '' S A'.h=S A.h∩(A.P ⁻¹'E)ᶜ)
    (hTop:∀ r ∈ Ioo (0:ℝ) A.h, ∃ δ > 0, ∀ z ∈ S A'.h, A'.h - δ < z.im → r < (J₀ z).im)
    {J:ℂ→ℂ}(Jp:∀z∈S B.h,J (z+1)=J z+1)
    {f f':ℂ→ℂ}{D D':ℕ}(hD':2≤D')
    (R:ActualWaveReturnCover B C f D)(R':ActualWaveReturnCover A' C' f' D')
    {u v a c a₀:ℝ}{b:ℝ→ℝ}(hac:a<c)(ha:a₀≤a)(hc:c≤a₀+1)
    (hb:StrictMonoOn b (Ioo a c))
    (hBack:∀x∈Ioo a c,Tendsto J (𝓝[S B.h] (b x:ℂ)) (𝓝 (x:ℂ)))
    (hFree:∀x∈Ioo a c,RA.axisPhase x∉closure (A.theta '' (T\K)))
    (j:ℤ)(hCal:∀z∈Ioo u v,∃w∈Ioo a c,R.ν (b w)=z+(j:ℝ))
    (hRegions:∀z∈T\K,∃D:PhysicalAttachment T K (U\K),z∈D.B)
    {γ:Curve Ipar ℂ}(P:SpiralCompletedPrefix (T:=E) A RA γ)
    {g₀ γ₀ g₁ γ₁:ℝ→ℂ}(gc₀:ContinuousOn g₀ (Icc 0 1))(gc₁:ContinuousOn g₁ (Icc 0 1))
    (hg₀:∀t∈Ipar,γ₀ t∈S A'.h∧g₀ t=J₀ (γ₀ t))
    (hg₁:∀t∈Ipar,γ₁ t∈S A'.h∧g₁ t=J₀ (γ₁ t))
    (hC₀:ContactWitness A.h A'.h J₀ a₀ (g₀ 0))(hC₁:ContactWitness A.h A'.h J₀ P.y (g₁ 0))
    {η₀ η:ℝ}(hη₀:Tendsto γ₀ (𝓝[>] (0:ℝ)) (𝓝 (η₀:ℂ)))(hη:Tendsto γ₁ (𝓝[>] (0:ℝ)) (𝓝 (η:ℂ)))
    (hSpiral:(17<P.x-a₀∧R'.ν η-R'.ν η₀≤P.x-a₀+1)∨
      (P.x-a₀< -17∧P.x-a₀-1≤R'.ν η-R'.ν η₀)):
    Nonempty (SpiralPrefixSelection A B C RA J R u v γ):=by
  have hFree₀:∀x∈Ioo a c,RA.axisPhase x∉closure (A.theta '' (E\K)):=fun x hx he=>
    hFree x hx (closure_mono (image_mono (sdiff_subset_sdiff_left hET)) he)
  obtain ⟨b₀,_,hM,hB⟩:=actual_nested_free_side_transition hU hEc (hET.trans hTU) hKE A A' RA
    J₀d J₀i J₀e J₀Im hac hFree₀
  have hBack₀:∀x∈Ioo a c,Tendsto J₀ (𝓝[S A'.h] (b₀ x:ℂ)) (𝓝 (x:ℂ)):=fun x hx=>(hB x hx).2
  have hBand':=actual_spiral_free_side_anchor_band A A' C' RA J₀d J₀m J₀i J₀p hTop R' ha hc
    hM hBack₀ hFree₀ gc₀ hg₀ hC₀ hη₀
  have hBand:∀x∈Ioo a c,R'.ν (b₀ x)∈Icc (R'.ν η₀-(D':ℝ)) (R'.ν η₀+(D':ℝ)):=by
    intro x hx
    exact ⟨(sub_le_self _ (by positivity)).trans (hBand' x hx).1.le,(hBand' x hx).2.le⟩
  obtain ⟨n,hOrd⟩:=actual_spiral_corridor_integer_order A A' C' RA J₀d J₀m J₀i J₀p hTop hD' R'
    hac ha hc hM hBack₀ hFree₀ hBand gc₁ hg₁ hC₁ hη hSpiral
  exact actual_spiral_translated_prefix_selection A B C RA Jp R hac hb hBack hFree j hCal
    (P.enlarge hU hK hET hRegions) n hOrd

end GeneralMultibrot.ActualDLRealAttachment

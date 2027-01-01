/- Spiral H4 exact low-return germ variants. The inflated source bush
can have additional inverse components elsewhere in the previous outer
sewn cap. Only its genuine local monotone real degree is used; the full
pruned fat return remains an actual proper covering. -/
module
public import GeneralMultibrot.ActualDLSpiralFromPhysicalPetal
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualDLFixedSewnTargetWaves GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDLPhysicalSpiralRegistry GeneralMultibrot.ActualDLSourcePrefixReservoir
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualDLSewnPeriodicTargetWaves GeneralMultibrot.ActualDLPhysicalSpiralFixedSide
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.ActualDLPhysicalSide GeneralMultibrot.ActualDLWaveArcAssembly
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 3000000
local notation "Ipar" => Ioo (0:ℝ) 1

theorem actual_spiral_free_side_anchor_band_low {U K T:Set ℂ}
    (A:RingCoordinates U K)(B:RingCoordinates U T)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S B.h))(Jm:MapsTo J (S B.h) (S A.h))
    (Ji:InjOn J (S B.h))(Jp:∀z∈S B.h,J (z+1)=J z+1)
    (hTop:∀ r ∈ Ioo (0:ℝ) A.h, ∃ δ > 0, ∀ z ∈ S B.h, B.h - δ < z.im → r < (J z).im)
    {D:ℕ}(μ:ℝ→ℝ)(hμm:StrictMono μ)(hμp:∀x,μ (x+1)=μ x+(D:ℝ))
    {a c a₀:ℝ}(ha:a₀≤a)(hc:c≤a₀+1)
    {b:ℝ→ℝ}(hb:StrictMonoOn b (Ioo a c))
    (hBack:∀x∈Ioo a c,Tendsto J (𝓝[S B.h] (b x:ℂ)) (𝓝 (x:ℂ)))
    (hFree:∀x∈Ioo a c,RA.axisPhase x∉closure (A.theta '' (T\K)))
    {g γ:ℝ→ℂ}(gc:ContinuousOn g (Icc 0 1))
    (hg:∀t∈Ioo 0 1,γ t∈S B.h∧g t=J (γ t))
    (hC:ContactWitness A.h B.h J a₀ (g 0))
    {η₀:ℝ}(hL:Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 (η₀:ℂ))):
    ∀x∈Ioo a c, μ (b x)∈Ioo (μ η₀) (μ η₀+(D:ℝ)):=by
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
  exact ⟨hμm (hL₁ ha _ hx),by rw [←hμp];exact hμm hxB⟩


theorem actual_spiral_corridor_integer_order_low {U K T:Set ℂ}
    (A:RingCoordinates U K)(B:RingCoordinates U T)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S B.h))(Jm:MapsTo J (S B.h) (S A.h))
    (Ji:InjOn J (S B.h))(Jp:∀z∈S B.h,J (z+1)=J z+1)
    (hTop:∀ r ∈ Ioo (0:ℝ) A.h, ∃ δ > 0, ∀ z ∈ S B.h, B.h - δ < z.im → r < (J z).im)
    {D:ℕ}(hD:2≤D)(μ:ℝ→ℝ)(hμm:StrictMono μ)(hμp:∀x,μ (x+1)=μ x+(D:ℝ))
    {a c a₀ y₀ x y:ℝ}{b:ℝ→ℝ}(hac:a<c)(ha:a₀≤a)(hc:c≤a₀+1)
    (hb:StrictMonoOn b (Ioo a c))
    (hBack:∀x∈Ioo a c,Tendsto J (𝓝[S B.h] (b x:ℂ)) (𝓝 (x:ℂ)))
    (hFree:∀x∈Ioo a c,RA.axisPhase x∉closure (A.theta '' (T\K)))
    (hBand:∀x∈Ioo a c, μ (b x)∈Icc (y₀-(D:ℝ)) (y₀+(D:ℝ)))
    {g₁ γ₁:ℝ→ℂ}(gc₁:ContinuousOn g₁ (Icc 0 1))
    (hg₁:∀t∈Ipar,γ₁ t∈S B.h∧g₁ t=J (γ₁ t))
    (hC₁:ContactWitness A.h B.h J y (g₁ 0))
    {η:ℝ}(hη:Tendsto γ₁ (𝓝[>] (0:ℝ)) (𝓝 (η:ℂ)))
    (hSpiral:(17<x-a₀∧μ η-y₀≤x-a₀+1)∨
      (x-a₀< -17∧x-a₀-1≤μ η-y₀)):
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
      have he:=actual_real_return_integer_period hμp (b (w-(n:ℝ))) n
      have hh:=hBand _ hw'
      have hL:=mul_lt_mul_of_pos_left (show X-4<(n:ℝ)-1 by linarith) hDp
      have hL':=mul_le_mul_of_nonneg_right hD' (show 0≤X-4 by dsimp [X];linarith [h.1])
      have hLt:μ η<μ (b' w):=by
        dsimp [b'] at ⊢
        rw [he]
        dsimp [X] at hL hL'
        nlinarith [h.1,h.2,hh.1]
      exact (hμm.lt_iff_lt).mp hLt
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
      have he:=actual_real_return_integer_period hμp (b (w-(n:ℝ))) n
      have hh:=hBand _ hw'
      have hL:=mul_lt_mul_of_pos_left (show (n:ℝ)+1<X+4 by linarith) hDp
      have hL':=mul_le_mul_of_nonpos_right hD' (show X+4≤0 by dsimp [X];linarith [h.1])
      have hLt:μ (b' w)<μ η:=by
        dsimp [b'] at ⊢
        rw [he]
        dsimp [X] at hL hL'
        nlinarith [h.1,h.2,hh.2]
      exact (hμm.lt_iff_lt).mp hLt
    have hOrd:c+n≤y:=(actual_nested_free_side_orders_contact A.chart.af.h_pos B.chart.af.h_pos
      Jd Jm Ji hTop (show a+(n:ℝ)<c+n by linarith) hM hB gc₁ hg₁ hC₁ hη).2 hSide
    exact ⟨n,Or.inl ⟨by dsimp [X] at hnL;linarith,hOrd⟩⟩



theorem actual_spiral_corridor_through_inflated_bush_low {U K E T V Q:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(hEc:IsCompact E)(hTU:T⊆U)(hKE:K⊆E)(hET:E⊆T)
    (A:RingCoordinates U K)(A':RingCoordinates U E)(B:RingCoordinates U T)
    (C:RingCoordinates V Q)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    {J₀:ℂ→ℂ}(J₀d:DifferentiableOn ℂ J₀ (S A'.h))(J₀m:MapsTo J₀ (S A'.h) (S A.h))
    (J₀i:InjOn J₀ (S A'.h))(J₀e:∀z∈S A'.h,A.P (J₀ z)=A'.P z)
    (J₀p:∀z∈S A'.h,J₀ (z+1)=J₀ z+1)(J₀Im:J₀ '' S A'.h=S A.h∩(A.P ⁻¹'E)ᶜ)
    (hTop:∀ r ∈ Ioo (0:ℝ) A.h, ∃ δ > 0, ∀ z ∈ S A'.h, A'.h - δ < z.im → r < (J₀ z).im)
    {J:ℂ→ℂ}(Jp:∀z∈S B.h,J (z+1)=J z+1)
    {f:ℂ→ℂ}{D D':ℕ}(hD':2≤D')
    (R:ActualWaveReturnCover B C f D)(μ:ℝ→ℝ)(hμm:StrictMono μ)(hμp:∀x,μ (x+1)=μ x+(D':ℝ))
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
    (hSpiral:(17<P.x-a₀∧μ η-μ η₀≤P.x-a₀+1)∨
      (P.x-a₀< -17∧P.x-a₀-1≤μ η-μ η₀)):
    Nonempty (SpiralPrefixSelection A B C RA J R u v γ):=by
  have hFree₀:∀x∈Ioo a c,RA.axisPhase x∉closure (A.theta '' (E\K)):=fun x hx he=>
    hFree x hx (closure_mono (image_mono (sdiff_subset_sdiff_left hET)) he)
  obtain ⟨b₀,_,hM,hB⟩:=actual_nested_free_side_transition hU hEc (hET.trans hTU) hKE A A' RA
    J₀d J₀i J₀e J₀Im hac hFree₀
  have hBack₀:∀x∈Ioo a c,Tendsto J₀ (𝓝[S A'.h] (b₀ x:ℂ)) (𝓝 (x:ℂ)):=fun x hx=>(hB x hx).2
  have hBand':=actual_spiral_free_side_anchor_band_low A A' RA J₀d J₀m J₀i J₀p hTop μ hμm hμp ha hc
    hM hBack₀ hFree₀ gc₀ hg₀ hC₀ hη₀
  have hBand:∀x∈Ioo a c,μ (b₀ x)∈Icc (μ η₀-(D':ℝ)) (μ η₀+(D':ℝ)):=by
    intro x hx
    exact ⟨(sub_le_self _ (by positivity)).trans (hBand' x hx).1.le,(hBand' x hx).2.le⟩
  obtain ⟨n,hOrd⟩:=actual_spiral_corridor_integer_order_low A A' RA J₀d J₀m J₀i J₀p hTop hD' μ hμm hμp
    hac ha hc hM hBack₀ hFree₀ hBand gc₁ hg₁ hC₁ hη hSpiral
  exact actual_spiral_translated_prefix_selection A B C RA Jp R hac hb hBack hFree j hCal
    (P.enlarge hU hK hET hRegions) n hOrd


theorem actual_H4_physical_spiral_registry_low {r:ℝ}{q₀ f₀:ℂ→ℂ}{U K E T V Q:Set ℂ}
    (L:MarkedInitialLift r q₀ f₀ U)(hU:IsOpen U)(hUc:IsCompact (closure U))
    (hK:IsCompact K)(hKU:K⊆U)(hEc:IsCompact E)(hTc:IsCompact T)(hTU:T⊆U)(hKE:K⊆E)(hET:E⊆T)
    (A:RingCoordinates U K)(A':RingCoordinates U E)(B:RingCoordinates U T)
    (C:RingCoordinates V Q)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    {J₀:ℂ→ℂ}(J₀d:DifferentiableOn ℂ J₀ (S A'.h))(J₀m:MapsTo J₀ (S A'.h) (S A.h))
    (J₀i:InjOn J₀ (S A'.h))(J₀e:∀z∈S A'.h,A.P (J₀ z)=A'.P z)
    (J₀p:∀z∈S A'.h,J₀ (z+1)=J₀ z+1)(J₀Im:J₀ '' S A'.h=S A.h∩(A.P ⁻¹'E)ᶜ)
    (hTop₀:∀ r ∈ Ioo (0:ℝ) A.h, ∃ δ > 0, ∀ z ∈ S A'.h, A'.h - δ < z.im → r < (J₀ z).im)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S B.h))(Jm:MapsTo J (S B.h) (S A.h))
    (Ji:InjOn J (S B.h))(Je:∀z∈S B.h,A.P (J z)=B.P z)
    (Jp:∀z∈S B.h,J (z+1)=J z+1)(JIm:J '' S B.h=S A.h∩(A.P ⁻¹'T)ᶜ)
    (hTop:∀ r ∈ Ioo (0:ℝ) A.h, ∃ δ > 0, ∀ z ∈ S B.h, B.h - δ < z.im → r < (J z).im)
    {f:ℂ→ℂ}{D D' Dmax m:ℕ}(hD:0<D)(hD':2≤D')(hDs:(D:ℝ)≤2^m)
    (R:ActualWaveReturnCover B C f D)(μ:ℝ→ℝ)(hμm:StrictMono μ)(hμp:∀x,μ (x+1)=μ x+(D':ℝ))
    {u v a c a₀:ℝ}{b:ℝ→ℝ}(huv:u<v)(hac:a<c)(ha:a₀≤a)(hc:c≤a₀+1)
    (hb:StrictMonoOn b (Ioo a c))
    (hBack:∀x∈Ioo a c,Tendsto J (𝓝[S B.h] (b x:ℂ)) (𝓝 (x:ℂ)))
    (hFree:∀x∈Ioo a c,RA.axisPhase x∉closure (A.theta '' (T\K)))
    (j:ℤ)(hCal:∀z∈Ioo u v,∃w∈Ioo a c,R.ν (b w)=z+(j:ℝ))
    (hRegions:∀z∈T\K,∃D:PhysicalAttachment T K (U\K),z∈D.B)
    {g₀ γ₀:ℝ→ℂ}(gc₀:ContinuousOn g₀ (Icc 0 1))
    (hg₀:∀t∈Ipar,γ₀ t∈S A'.h∧g₀ t=J₀ (γ₀ t))
    (hC₀:ContactWitness A.h A'.h J₀ a₀ (g₀ 0))
    {η₀:ℝ}(hη₀:Tendsto γ₀ (𝓝[>] (0:ℝ)) (𝓝 (η₀:ℂ)))
    {M Emax:ℝ}(hM:0≤M)(hE:0≤Emax)(hA:A.h⁻¹≤Emax*M)(H:TargetSideWave C.h u v M Dmax m)
    (Γ:Set (Curve Ipar ℂ))(hΓ:Γ⊆failedPrefixFamily L K∪completePrefixFamily L K)
    (hH4:∀γ∈selectedCompletePrefixSourceFamily L K Γ,
      ∃P:SpiralCompletedPrefix (T:=E) A RA γ,∃g₁ γ₁:ℝ→ℂ,∃η:ℝ,
        ContinuousOn g₁ (Icc 0 1)∧(∀t∈Ipar,γ₁ t∈S A'.h∧g₁ t=J₀ (γ₁ t))∧
        ContactWitness A.h A'.h J₀ P.y (g₁ 0)∧Tendsto γ₁ (𝓝[>] (0:ℝ)) (𝓝 (η:ℂ))∧
        ((17<P.x-a₀∧μ η-μ η₀≤P.x-a₀+1)∨
          (P.x-a₀< -17∧P.x-a₀-1≤μ η-μ η₀))):
    ∃(A₁:Fin D→Set (Curve Ipar ℂ))(C₁:Set (Curve Ipar ℂ)),
      (∀i,width volume (A₁ i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))∧
      width volume C₁≤ENNReal.ofReal (Emax*(M+1))∧
      ∀γ∈Γ,∃δ∈C₁∪⋃i,A₁ i,Subcurve γ δ:=by
  apply actual_selected_spiral_prefix_registry_budgeted L hUc hK hKU hTc A B C RA RB Jd Jm Ji Je JIm hTop hRegions
    hD hDs R huv hM hE hA H Γ hΓ
  intro γ hγ
  obtain ⟨P,g₁,γ₁,η,hgc,hg,hC,hη,hSp⟩:=hH4 γ hγ
  exact actual_spiral_corridor_through_inflated_bush_low hU hK hEc hTU hKE hET A A' B C RA
    J₀d J₀m J₀i J₀e J₀p J₀Im hTop₀ Jp hD' R μ hμm hμp hac ha hc hb hBack hFree j hCal hRegions
    P gc₀ hgc hg₀ hg hC₀ hC hη₀ hη hSp


theorem actual_spiral_registry_from_physical_petal_low {d t e:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {Y Y' K L T E E' Q Q':Set ℂ}(A₀:FilledEnd Y K)(B₀:FilledEnd Y' L)
    (Ret:MarkedReturn A₀ B₀ ((criticalIter d c)^[t]) e)(he:0<e)
    {Dmax m:ℕ}(heM:e≤Dmax)(heDy:(e:ℝ)≤2^m)
    (hKp:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)(hKG:K⊆filledJuliaSet d c)
    (hL:IsCompact L)(hLc:IsConnected L)(hLf:IsPreconnected Lᶜ)(hLn:L.Nontrivial)
    (hT:IsCompact T)(hTc:IsConnected T)(hTf:IsPreconnected Tᶜ)(hTn:T.Nontrivial)(hTL:T⊆L)
    {x:ℂ}(hx:(criticalIter d c)^[t] x∈L)(hK:K=connectedComponentIn (((criticalIter d c)^[t])⁻¹'L) x)
    (hCV:Disjoint Y' (criticalValueSet d c t))(hRet:L∩criticalValueSet d c t⊆T)
    (hE:IsCompact E)(hEn:E.Nonempty)(hEA:Attached hd c E)
    (hE':IsCompact E')(hEE':E⊆E')
    (hE'W:E'⊆K∩((criticalIter d c)^[t])⁻¹'T)
    (hQ:IsCompact Q)(hQc:IsConnected Q)(hQf:IsPreconnected Qᶜ)(hQn:Q.Nontrivial)
    (hQ':IsCompact Q')(hQ'c:IsConnected Q')(hQ'f:IsPreconnected Q'ᶜ)(hQ'n:Q'.Nontrivial)
    (hQE:Q⊆E)(hQ'T:Q'⊆T)
    {z:ℂ}(hz:(criticalIter d c)^[t] z∈Q')(hComp:Q=connectedComponentIn (((criticalIter d c)^[t])⁻¹'Q') z)
    {w:ℂ}(hw:w∈Q')(hwReg:w∉criticalValueSet d c t)
    (A:RingCoordinates A₀.D (A₀.H ''E))(A':RingCoordinates A₀.D (A₀.H ''E'))
    (D₀:RingCoordinates B₀.D (B₀.H ''Q'))(D:RingCoordinates B₀.D (B₀.H ''T))
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RD₀:ReflectedOrdinaryEnd D₀.theta D₀.P D₀.h)
    {M:ℝ}(hM:0≤M)(hReservoir:B₀.h⁻¹≤M)(V:FixedTargetWaves d D₀ D RD₀ M Dmax m)
    {J₀:ℂ→ℂ}(J₀d:DifferentiableOn ℂ J₀ (S A'.h))(J₀m:MapsTo J₀ (S A'.h) (S A.h))
    (J₀i:InjOn J₀ (S A'.h))(J₀e:∀z∈S A'.h,A.P (J₀ z)=A'.P z)
    (J₀p:∀z∈S A'.h,J₀ (z+1)=J₀ z+1)(J₀Im:J₀ '' S A'.h=S A.h∩(A.P ⁻¹'(A₀.H ''E'))ᶜ)
    {D':ℕ}(hD':2≤D')(μ:ℝ→ℝ)(hμm:StrictMono μ)(hμp:∀x,μ (x+1)=μ x+(D':ℝ))
    {a₀:ℝ}{w₀:ℂ}(hOcc:MixedContactLabel (T:=A₀.H ''E') A RA a₀ w₀)(hw₀:w₀∈S A.h)
    {g₀ γ₀:ℝ→ℂ}(gc₀:ContinuousOn g₀ (Icc 0 1))
    (hg₀:∀t∈Ipar,γ₀ t∈S A'.h∧g₀ t=J₀ (γ₀ t))
    (hC₀:ContactWitness A.h A'.h J₀ a₀ (g₀ 0))
    {η₀:ℝ}(hη₀:Tendsto γ₀ (𝓝[>] (0:ℝ)) (𝓝 (η₀:ℂ)))
    {r:ℝ}{q₀ f₀:ℂ→ℂ}(I:MarkedInitialLift r q₀ f₀ A₀.D)
    (Γ:Set (Curve Ipar ℂ))(hΓ:Γ⊆failedPrefixFamily I (A₀.H ''E)∪completePrefixFamily I (A₀.H ''E))
    (hH4:∀γ∈selectedCompletePrefixSourceFamily I (A₀.H ''E) Γ,
      ∃P:SpiralCompletedPrefix (T:=A₀.H ''E') A RA γ,∃g₁ γ₁:ℝ→ℂ,∃η:ℝ,
        ContinuousOn g₁ (Icc 0 1)∧(∀t∈Ipar,γ₁ t∈S A'.h∧g₁ t=J₀ (γ₁ t))∧
        ContactWitness A.h A'.h J₀ P.y (g₁ 0)∧Tendsto γ₁ (𝓝[>] (0:ℝ)) (𝓝 (η:ℂ))∧
        ((17<P.x-a₀∧μ η-μ η₀≤P.x-a₀+1)∨
          (P.x-a₀< -17∧P.x-a₀-1≤μ η-μ η₀))):
    ∃(A₁:Fin e→Set (Curve Ipar ℂ))(C₁:Set (Curve Ipar ℂ)),
      (∀i,width volume (A₁ i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))∧
      width volume C₁≤ENNReal.ofReal ((e:ℝ)*(M+1))∧
      ∀γ∈Γ,∃δ∈C₁∪⋃i,A₁ i,Subcurve γ δ:=by
  let F:ℂ→ℂ:=(criticalIter d c)^[t]
  let W:=K∩F⁻¹'T
  have hEW:E⊆W:=hEE'.trans hE'W
  have hWK:W⊆K:=inter_subset_left
  have hWT:W⊆F⁻¹'T:=inter_subset_right
  obtain ⟨hWc,hWp,hWf,hWn,hWF,hWcomp,B,⟨RB⟩,⟨R⟩⟩:=
    actual_pruned_source_ring_fixed_target hd A₀ B₀ Ret he hL hLc hLf hLn hT hTc hTf hTn hTL hx hK hCV hRet D
  have hEcap:A₀.H ''E⊆A₀.D:=(image_mono (hEW.trans (hWK.trans A₀.KV))).trans A₀.HV
  have hE'cap:A₀.H ''E'⊆A₀.D:=(image_mono (hE'W.trans (hWK.trans A₀.KV))).trans A₀.HV
  have hWcap:A₀.H ''W⊆A₀.D:=(image_mono (hWK.trans A₀.KV)).trans A₀.HV
  have hEgeom:=hE.image A₀.H.continuous
  have hE'geom:=hE'.image A₀.H.continuous
  have hWgeom:=hWc.image A₀.H.continuous
  have hReg:=actual_sewn_attachment_regions hc A₀ hWc hWp.isPreconnected (hWK.trans hKG) hWK hE hEW hEA
  obtain ⟨J,Jd,Jm,Ji,Je,Jp,JIm⟩:=actual_nested_ring_inclusion_lift (image_mono hEW) (hEn.image A₀.H) A B
  have hOccupied:RA.axisPhase a₀∈closure (A.theta '' ((A₀.H ''W)\(A₀.H ''E))) :=
    closure_mono (image_mono (sdiff_subset_sdiff_left (image_mono hE'W))) (actual_added_contact_mark_occupied A RA hOcc hw₀)
  obtain ⟨i,a,b,β,j,ha,hac,hb,hβ,hBack,hFree,hCal⟩:=
    actual_spiral_fixed_side_from_actual_inverse_petal (hd:=hd) A₀ B₀ Ret hQ hQc hQf hQn hQ' hQ'c hQ'f hQ'n
      hE hQE hEW hWK hQ'T hTL hWc hT hz hComp hw hwReg hWT A B D₀ D RA RD₀ Jd Jm Ji Je Jp JIm R V hOccupied
  have hTop₀:∀r∈Ioo 0 A.h,∃ δ > 0,∀z∈S A'.h,A'.h - δ < z.im → r < (J₀ z).im:=
    fun r hr=>actual_nested_ring_upper_escape A₀.Dopen hEgeom hE'geom hEcap hE'cap A A' J₀m J₀e hr.1 hr.2
  have hTop:∀r∈Ioo 0 A.h,∃ δ > 0,∀z∈S B.h,B.h - δ < z.im → r < (J z).im:=
    fun r hr=>actual_nested_ring_upper_escape A₀.Dopen hEgeom hWgeom hEcap hWcap A B Jm Je hr.1 hr.2
  have hA:=actual_source_prefix_reservoir hd c A₀ B₀ Ret hKp hKf hKn hLc.isPreconnected hLf hLn hCV (hEW.trans hWK) hEn A hReservoir
  exact actual_H4_physical_spiral_registry_low I A₀.Dopen A₀.Dbounded.isCompact_closure hEgeom hEcap hE'geom hWgeom hWcap
    (image_mono hEE') (image_mono hE'W) A A' B D RA RB J₀d J₀m J₀i J₀e J₀p J₀Im hTop₀
    Jd Jm Ji Je Jp JIm hTop he hD' heDy R μ hμm hμp (V.Z.order i) hac ha hb hβ hBack hFree j hCal hReg
    gc₀ hg₀ hC₀ hη₀ hM (by positivity) hA (V.waves i) Γ hΓ hH4


end GeneralMultibrot.ActualDLRealAttachment

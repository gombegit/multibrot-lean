/-
Private general-degree Multibrot AL6.3. A genuine lower-to-lower
path in a real one-hole coarse cover must meet each actual marked
physical ray whose REAL lower mark lies between its endpoint
coordinates. Moreover a particular continued fine physical ray
lift, mapped to this coarse strip, can meet a marked coarse ray
lift only at the very same lower deck label: true path-lift
uniqueness on the common physical initial ray interval.
-/
module
public import GeneralMultibrot.CanonicalActualOneHoleDeckPath
public import GeneralMultibrot.CanonicalActualFineLowRayTrace
public import GeneralMultibrot.CanonicalActualInternalGapReplacement

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 2000000

/-- One actual mark crossed in the true coarse cover. The finite
upper level is chosen strictly above the whole original path;
the selected ray lift reaches it by genuine physical outer
approach, and the alternating crosscut theorem is applied in
that actual strip. -/
theorem actual_crossed_coarse_mark_ray {K U:Set ℂ}
    (hK:IsCompact K)(hU:IsOpen U)(hKU:K⊆U)
    {φ θ P:ℂ→ℂ}{h:ℝ}(E:ExteriorPair K φ θ)
    (A:AF (U\K) (𝓝ˢ K) P h)(R:ReflectedOrdinaryEnd θ P h)
    (hFib:∀z∈S h,∀w∈S h,P z=P w→∃n:ℤ,w=z+n)
    {γ:ℝ→ℂ}(γc:Continuous γ)(γ0:γ 0∈K)(γ1:γ 1∈frontier U)
    (γm:MapsTo γ (Ioo 0 1) (U\K))(γi:InjOn γ (Ioo 0 1))
    {x:ℝ}(hPhase:Tendsto (θ∘γ) (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase x)))
    {J L:Set ℝ}(β:ProperIdealPath h 0 0 J L)
    (hx:x∈Ioo (min (β.path 0).re (β.path 1).re) (max (β.path 0).re (β.path 1).re)):
    ∃r:ℝ,0<r∧r<h∧∃α:ProperIdealPath r 0 r univ univ,
      (α.path 0).re=x∧∃u∈Ioo (0:ℝ) 1,
      (∀s∈Ioo (0:I) 1,P (α.path s)=γ ((s:ℝ)*u))∧
      ∃s∈Ioo (0:I) 1,∃t∈Ioo (0:I) 1,α.path s=β.path t:=by
  let f:I→ℝ:=fun t=>(β.path t).im
  have fc:Continuous f:=continuous_im.comp β.path.continuous
  obtain ⟨v,_,hv⟩:=isCompact_univ.exists_isMaxOn (univ_nonempty (α:=I)) fc.continuousOn
  have hF(s:I):f s<h:=by
    rcases eq_or_lt_of_le s.2.1 with he|hl
    · have h0:s=0:=Subtype.ext he.symm;rw [h0,show f 0=0 from β.start.2];exact A.h_pos
    rcases eq_or_lt_of_le s.2.2 with he|hu
    · have h1:s=1:=Subtype.ext he;rw [h1,show f 1=0 from β.finish.2];exact A.h_pos
    exact (β.interior s ⟨hl,hu⟩).2
  let r:=(max 0 (f v)+h)/2
  have hr:0<r:=by dsimp [r];linarith [le_max_left 0 (f v),A.h_pos]
  have hrh:r<h:=by dsimp [r];linarith [max_lt A.h_pos (hF v)]
  let β':ProperIdealPath r 0 0 J L:=⟨β.path,fun s hs=>⟨(β.interior s hs).1,by
    change f s<r;have hs':f s≤f v:=hv (mem_univ s);dsimp [r];linarith [le_max_right 0 (f v),max_lt A.h_pos (hF v)]⟩,β.start,β.finish⟩
  obtain ⟨α,hα,hI,u,hu,hP⟩:=actual_one_hole_vertical_cut hK hU hKU E A R hFib γc γ0 γ1 γm γi
    (R.axisPhase_norm x) hPhase hr hrh rfl
  refine ⟨r,hr,hrh,α,hα,u,hu,hP,?_⟩
  rcases le_total (β.path 0).re (β.path 1).re with he|he
  · rw [min_eq_left he,max_eq_right he] at hx
    exact actual_vertical_cut_blocks_lower_path hr α β' hI (by rw [hα];exact hx)
  · rw [min_eq_right he,max_eq_left he] at hx
    let B:ProperIdealPath r 0 0 L J:=⟨⟨β.path∘unitInterval.symm,β.path.continuous.comp unitInterval.continuous_symm⟩,
      fun t ht=>β'.interior _ (by change 0<1-(t:ℝ)∧1-(t:ℝ)<1;exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩),
      by simpa using β.finish,by simpa using β.start⟩
    have hB0:B.path 0=β.path 1:=by simp [B,Function.comp_def]
    have hB1:B.path 1=β.path 0:=by simp [B,Function.comp_def]
    obtain ⟨s,hs,t,ht,heq⟩:=actual_vertical_cut_blocks_lower_path hr α B hI (by
      rw [hB0,hB1,hα];exact hx)
    exact ⟨s,hs,unitInterval.symm t,by change 0<1-(t:ℝ)∧1-(t:ℝ)<1;exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩,heq⟩

/-- Given an actual marked coarse crosscut and an independently
continued fine lift of that very physical ray, matching one
positive point fixes the whole common initial section and
therefore its exact real coarse boundary label. -/
theorem actual_crossed_ray_mark_pinned {Y:Set ℂ}{N:Filter ℂ}{Q:ℂ→ℂ}{h r:ℝ}
    (A:AF Y N Q h)(hrh:r<h)
    (α:ProperIdealPath r 0 r univ univ){γ L:ℝ→ℂ}
    (Lc:ContinuousOn L (Ioo 0 1))(Lm:MapsTo L (Ioo 0 1) (S h))
    (Lphys:∀s∈Ioo 0 1,Q (L s)=γ s)
    {u:ℝ}(hu:u∈Ioo (0:ℝ) 1)
    (hP:∀s∈Ioo (0:I) 1,Q (α.path s)=γ ((s:ℝ)*u))
    {s:I}(hs:s∈Ioo (0:I) 1)(hHit:L ((s:ℝ)*u)=α.path s):
    Tendsto L (𝓝[>] (0:ℝ)) (𝓝 ((α.path 0).re:ℂ)):=by
  let δ:I→ℂ:=fun t=>L ((t:ℝ)*u)
  have htU(t:I)(ht:t∈Ioo (0:I) 1):(t:ℝ)*u∈Ioo (0:ℝ) 1:=
    ⟨mul_pos ht.1 hu.1,(mul_le_of_le_one_left hu.1.le ht.2.le).trans_lt hu.2⟩
  have hδc:ContinuousOn δ (Ioo (0:I) 1):=Lc.comp ((continuous_subtype_val.mul continuous_const).continuousOn) htU
  have hαm:MapsTo α.path (Ioo (0:I) 1) (S h):=fun t ht=>⟨(α.interior t ht).1,(α.interior t ht).2.trans hrh⟩
  have he:∀t∈Ioo (0:I) 1,Q (δ t)=Q (α.path t):=fun t ht=>(Lphys _ (htU t ht)).trans (hP t ht).symm
  have hEq:=A.uniq isPreconnected_Ioo hδc α.path.continuous.continuousOn
    (Lm.comp htU) he hs hHit
  let g:ℝ→ℝ:=fun τ=>τ/u
  have hg:Tendsto g (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [g] using ((continuous_id.div_const u).continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht;exact div_pos ht hu.1
  have hLim:=((actual_proper_lower_start_limit α).mono_right nhdsWithin_le_nhds).comp hg
  refine hLim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hu.1] with t ht
  have htu:t/u∈Ioo (0:ℝ) 1:=⟨div_pos ht.1 hu.1,(div_lt_one hu.1).mpr ht.2⟩
  change (actualProperPath α).extend (t/u)=L t
  rw [Path.extend_apply _ ⟨htu.1.le,htu.2.le⟩]
  change α.path ⟨t/u,htu.1.le,htu.2.le⟩=L t
  rw [←hEq _ ⟨htu.1,htu.2⟩]
  change L (t/u*u)=L t
  rw [div_mul_cancel₀ _ hu.1.ne']

end GeneralMultibrot.CanonicalFullContinuum

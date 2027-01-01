/-
DL5 endpoint order for a literal excursion in the complement of the
larger physical obstacle. Opposite-side new prime end is impossible:
its initial old contact is joined by the REAL attached continuum to
one old lower mark; a short true new-strip connector reaches a second
common free mark on the opposite side. Their compact union violates
the genuine vertical cut theorem. Includes singleton ideal contacts.
-/
module
public import GeneralMultibrot.ActualDLNestedVerticalCut

@[expose] public section
open Set Filter Topology Function Complex unitInterval Metric
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1800000

/-- The real old attachment mark and the new prime end must be on
compatible sides of every common free-side vertical. Both endpoint
orientations are included, with a second actual common mark
strictly on the supposedly opposite side. -/
theorem actual_nested_endpoint_wrong_side {h k:ℝ}(hh:0<h)(hk:0<k)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S k))(Jm:MapsTo J (S k) (S h))(Ji:InjOn J (S k))
    (hTop:∀r∈Ioo 0 h,∃ δ > 0, ∀ z ∈ S k, k - δ < z.im → r < (J z).im)
    {a c b d x y:ℝ}(hc:Tendsto J (𝓝[S k] (a:ℂ)) (𝓝 (c:ℂ)))
    (hd:Tendsto J (𝓝[S k] (b:ℂ)) (𝓝 (d:ℂ)))
    {C:Set ℂ}(hCc:IsCompact C)(hCp:IsPreconnected C)
    (hx:(x:ℂ)∈C)(hC:∀z∈C,z=(x:ℂ)∨(z∈S h∧z∉J '' S k))
    {g γ:ℝ→ℂ}(hgc:ContinuousOn g (Icc 0 1))(hC0:g 0∈C)
    (hgJ:∀t∈Ioo 0 1,γ t∈S k∧g t=J (γ t))
    (hγL:Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 (y:ℂ)))
    (hWrong:(x<c∧c<d∧a<b∧a<y)∨(d<c∧c<x∧b<a∧y<a)):
    False:=by
  let V:Set ℂ:=if a<y then {z|a<z.re} else {z|z.re<a}
  have hVo:IsOpen V:=by
    by_cases h:a<y
    · simp [V,h,isOpen_lt continuous_const continuous_re]
    · simp [V,h,isOpen_lt continuous_re continuous_const]
  have hV:(y:ℂ)∈V∧(b:ℂ)∈V:=by
    rcases hWrong with h|h
    · simp [V,h.2.2.2,h.2.2.1]
    · simp [V,not_lt_of_ge h.2.2.2.le,h.2.2.1,h.2.2.2]
  have hVC:Convex ℝ V:=by
    intro z hz w hw p q hp hq hpq
    by_cases h:a<y
    · have hz':z.re∈Ioi a:=by simpa [V,h] using hz
      have hw':w.re∈Ioi a:=by simpa [V,h] using hw
      have he: p•z.re+q•w.re∈Ioi a:=convex_Ioi a hz' hw' hp hq hpq
      simpa [V,h,Complex.real_smul,smul_eq_mul,mul_re] using he
    · have hz':z.re∈Iio a:=by simpa [V,h] using hz
      have hw':w.re∈Iio a:=by simpa [V,h] using hw
      have he:p•z.re+q•w.re∈Iio a:=convex_Iio a hz' hw' hp hq hpq
      simpa [V,h,Complex.real_smul,smul_eq_mul,mul_re] using he
  have hVa:∀z∈V,z.re≠a:=by
    intro z hz
    by_cases h:a<y
    · exact (show a<z.re from by simpa [V,h] using hz).ne'
    · exact (show z.re<a from by simpa [V,h] using hz).ne
  obtain ⟨O,hO,hOL⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hγL.eventually (hVo.mem_nhds hV.1))
  obtain ⟨ε,hε,hεO⟩:=Metric.mem_nhds_iff.mp hO
  let t₀:ℝ:=min ε 1/2
  have ht₀:0<t₀:=half_pos (lt_min hε one_pos)
  have ht₀1:t₀<1:=(half_lt_self (lt_min hε one_pos)).trans_le (min_le_right _ _)
  have ht₀ε:t₀<ε:=(half_lt_self (lt_min hε one_pos)).trans_le (min_le_left _ _)
  have hSmall:∀t∈Ioc 0 t₀,γ t∈V:=fun t ht=>hOL ⟨hεO (mem_ball.mpr (by
    rw [Real.dist_eq,sub_zero,abs_of_pos ht.1];exact ht.2.trans_lt ht₀ε)),ht.1⟩
  have htI:t₀∈Ioo (0:ℝ) 1:=⟨ht₀,ht₀1⟩
  let C₁:=g '' Icc 0 t₀
  have hC₁c:IsCompact C₁:=isCompact_Icc.image_of_continuousOn (hgc.mono (Icc_subset_Icc_right ht₀1.le))
  have hC₁p:IsPreconnected C₁:=isPreconnected_Icc.image _ (hgc.mono (Icc_subset_Icc_right ht₀1.le))
  have hw:g 0∈C₁:=mem_image_of_mem _ ⟨le_rfl,ht₀.le⟩
  have ht:g t₀∈C₁:=mem_image_of_mem _ ⟨ht₀.le,le_rfl⟩
  let s:ℝ→ℂ:=fun t=>(1-t)•γ t₀+t•(b:ℂ)
  have hsc:Continuous s:=by dsimp [s];fun_prop
  have hs0:s 0=γ t₀:=by simp [s]
  have hs1:s 1=(b:ℂ):=by simp [s]
  have hsV:∀t∈Icc 0 1,s t∈V:=fun t ht=>hVC (hSmall t₀ ⟨ht₀,le_rfl⟩) hV.2 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have hsS:∀t∈Ioo 0 1,s t∈S k:=by
    intro t ht
    change 0<(s t).im∧(s t).im<k
    have hg:0<(γ t₀).im∧(γ t₀).im<k:=(hgJ t₀ htI).1
    have hIm:(s t).im=(1-t)*(γ t₀).im:=by simp [s,Complex.real_smul,mul_im]
    rw [hIm]
    exact ⟨mul_pos (sub_pos.mpr ht.2) hg.1,(mul_le_of_le_one_left hg.1.le (by linarith [ht.1])).trans_lt hg.2⟩
  have hsJT:Tendsto (J∘s) (𝓝[>] (0:ℝ)) (𝓝 (g t₀)):=by
    have hsL:Tendsto s (𝓝[>] (0:ℝ)) (𝓝 (γ t₀)):=by
      simpa [hs0] using hsc.continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    rw [(hgJ _ htI).2]
    exact ((Jd.differentiableAt ((isOpen_S _).mem_nhds (hgJ _ htI).1)).continuousAt.tendsto).comp hsL
  have hsJE:Tendsto (J∘s) (𝓝[<] (1:ℝ)) (𝓝 (d:ℂ)):=by
    apply hd.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [hs1] using hsc.continuousAt.tendsto.mono_left (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
    · exact (show ∀ᶠ t:ℝ in 𝓝[<] 1,t∈Ioo 0 1 from Ioo_mem_nhdsLT one_pos).mono fun t ht=>hsS _ ht
  let β:=Path.ofContinuousOnIoo (show (0:ℝ)<1 by norm_num)
    (Jd.continuousOn.comp hsc.continuousOn hsS) hsJT hsJE
  have hβ(t:I)(ht:t∈Ioo (0:I) 1):β t=J (s t):=by
    rw [show β t=(J∘s) (AffineMap.lineMap (0:ℝ) 1 (t:ℝ)) from Path.ofContinuousOnIoo_apply_of_mem_Ioo _ _ _ _ ht]
    simp [AffineMap.lineMap_apply_ring]
  let C₂:=range β
  have hC₂c:IsCompact C₂:=isCompact_range β.continuous
  have hC₂p:IsPreconnected C₂:=isPreconnected_range β.continuous
  have ht₂:g t₀∈C₂:=⟨0,β.source⟩
  have hd₂:(d:ℂ)∈C₂:=⟨1,β.target⟩
  let Z:=(C∪C₁)∪C₂
  have hZc:IsCompact Z:=(hCc.union hC₁c).union hC₂c
  have hZp:IsPreconnected Z:=(hCp.union (g 0) hC0 hw hC₁p).union (g t₀) (Or.inr ht) ht₂ hC₂p
  have hZheight:∀z∈Z,0≤z.im∧z.im<h:=by
    intro z hz
    rcases hz with (hz|⟨t,ht,rfl⟩)|⟨t,rfl⟩
    · rcases hC z hz with rfl|he
      · simp [hh]
      · exact ⟨he.1.1.le,he.1.2⟩
    · by_cases h:t=0
      · rw [h];rcases hC _ hC0 with he|he
        · rw [he];simp [hh]
        · exact ⟨he.1.1.le,he.1.2⟩
      · have hm:=Jm (hgJ t ⟨lt_of_le_of_ne ht.1 (Ne.symm h),ht.2.trans_lt ht₀1⟩).1
        rw [←(hgJ t ⟨lt_of_le_of_ne ht.1 (Ne.symm h),ht.2.trans_lt ht₀1⟩).2] at hm
        exact ⟨hm.1.le,hm.2⟩
    · by_cases h:t=0
      · rw [h,β.source,(hgJ _ htI).2]
        exact ⟨(Jm (hgJ _ htI).1).1.le,(Jm (hgJ _ htI).1).2⟩
      · by_cases he:t=1
        · rw [he,β.target];simp [hh]
        · have ht':t∈Ioo (0:I) 1:=⟨lt_of_le_of_ne t.2.1 (Ne.symm h),lt_of_le_of_ne t.2.2 he⟩
          rw [hβ _ ht']
          exact ⟨(Jm (hsS _ ht')).1.le,(Jm (hsS _ ht')).2⟩
  have hZx:(x:ℂ)∈Z:=Or.inl (Or.inl hx)
  have hZd:(d:ℂ)∈Z:=Or.inr hd₂
  have hxc:x≠c:=by rcases hWrong with h|h;exact h.1.ne;exact h.2.1.ne'
  have hdc:d≠c:=by rcases hWrong with h|h;exact h.2.1.ne';exact h.1.ne
  have hAvoid:∀z∈Z,z≠(c:ℂ)∧∀t∈Ioo 0 k,z≠J (vert a t):=by
    have hNear:∀w∈S k,w∈V→J w≠(c:ℂ)∧∀t∈Ioo 0 k,J w≠J (vert a t):=by
      intro w hw hwV
      refine ⟨fun he=>by have hp:0<(J w).im:=(Jm hw).1;rw [he] at hp;simp at hp,?_⟩
      intro t ht he
      exact hVa _ hwV (by rw [Ji hw (vert_mem ht) he,vert_re])
    have hCA:∀z∈C,z≠(c:ℂ)∧∀t∈Ioo 0 k,z≠J (vert a t):=by
      intro z hz
      rcases hC z hz with rfl|he
      · exact ⟨fun h=>hxc (ofReal_injective h),fun t ht he=>by
          have hp:0<(J (vert a t)).im:=(Jm (vert_mem ht)).1
          rw [←he] at hp;simp at hp⟩
      · exact ⟨fun h=>by have hp:0<z.im:=he.1.1;rw [h] at hp;simp at hp,
          fun t ht h=>he.2 ⟨_,vert_mem ht,h.symm⟩⟩
    intro z hz
    rcases hz with (hz|⟨t,ht,rfl⟩)|⟨t,rfl⟩
    · exact hCA _ hz
    · by_cases h:t=0
      · rw [h];exact hCA _ hC0
      · have htp:0<t:=lt_of_le_of_ne ht.1 (Ne.symm h)
        rw [(hgJ t ⟨htp,ht.2.trans_lt ht₀1⟩).2]
        exact hNear _ (hgJ _ ⟨htp,ht.2.trans_lt ht₀1⟩).1 (hSmall _ ⟨htp,ht.2⟩)
    · by_cases h:t=0
      · rw [h,β.source,(hgJ _ htI).2]
        exact hNear _ (hgJ _ htI).1 (hSmall _ ⟨ht₀,le_rfl⟩)
      · by_cases he:t=1
        · rw [he,β.target]
          exact ⟨fun h=>hdc (ofReal_injective h),fun t ht he=>by
            have hp:0<(J (vert a t)).im:=(Jm (vert_mem ht)).1;rw [←he] at hp;simp at hp⟩
        · have ht':t∈Ioo (0:I) 1:=⟨lt_of_le_of_ne t.2.1 (Ne.symm h),lt_of_le_of_ne t.2.2 he⟩
          rw [hβ _ ht'];exact hNear _ (hsS _ ht') (hsV _ ⟨ht'.1.le,ht'.2.le⟩)
  obtain ⟨z,hz,hMax⟩:=hZc.exists_isMaxOn ⟨_,hZx⟩ continuous_im.continuousOn
  let r:ℝ:=(z.im+h)/2
  have hr:0<r:=by dsimp [r];linarith [(hZheight z hz).1]
  have hrh:r<h:=by dsimp [r];linarith [(hZheight z hz).2]
  have hZr:∀w∈Z,0≤w.im∧w.im<r:=fun w hw=>⟨(hZheight w hw).1,by
    have hh':w.im≤z.im:=hMax hw;dsimp [r];linarith [(hZheight z hz).2]⟩
  obtain ⟨α,hα0,hαI,hαP⟩:=actual_nested_vertical_cut hk Jd Jm Ji hc hr hrh (hTop r ⟨hr,hrh⟩)
  have hord:(x<c∧c<d)∨(d<c∧c<x):=hWrong.imp (fun h=>⟨h.1,h.2.1⟩) (fun h=>⟨h.1,h.2.1⟩)
  have hHit:(Z∩range α.path).Nonempty:=by
    rcases hord with h|h
    · apply actual_vertical_cut_blocks_attached_continuum hr α hαI hZc hZp hZr hZx hZd
      rw [hα0];simpa using h
    · apply actual_vertical_cut_blocks_attached_continuum hr α hαI hZc hZp hZr hZd hZx
      rw [hα0];simpa using h
  obtain ⟨w,hwZ,t,rfl⟩:=hHit
  by_cases ht:t=0
  · rw [ht,hα0] at hwZ
    exact (hAvoid _ hwZ).1 rfl
  · obtain ⟨s,hs,he⟩:=hαP t (lt_of_le_of_ne t.2.1 (Ne.symm ht))
    exact (hAvoid _ hwZ).2 s hs he

end GeneralMultibrot.ActualDLRealAttachment

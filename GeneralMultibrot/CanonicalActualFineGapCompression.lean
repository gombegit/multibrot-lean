/-
Private general-degree Multibrot AL6.3, r=0 without interior
contacts. A genuine fine lower-to-lower path and its actual
coarse continued lift can be compressed into ANY sufficiently
low rectangle containing its two fine marks. The clamping
preserves the literal actual initial/terminal tails, not just
ordinary circular phases, hence keeps both exact coarse deck
coordinates. This is the geometric precursor of transferring
one-mark hop count from fine to coarse.
-/
module
public import GeneralMultibrot.CanonicalActualALNoEssentialCollapse
public import GeneralMultibrot.CanonicalActualMarkedSectorRectangle

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalActualHopMarkCount
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 1800000

private def clampFineRect (l u τ:ℝ)(z:ℂ):ℂ:=
  ((max l (min z.re u):ℝ):ℂ)+((min z.im (τ/2):ℝ):ℂ)*Complex.I

private lemma clampFineRect_cont (l u τ:ℝ):Continuous (clampFineRect l u τ):=by
  unfold clampFineRect
  exact (continuous_ofReal.comp (continuous_const.max (continuous_re.min continuous_const))).add
    ((continuous_ofReal.comp (continuous_im.min continuous_const)).mul continuous_const)

private lemma clampFineRect_eq {l u τ:ℝ}{z:ℂ}(hz:z.re∈Icc l u)(hz':z.im≤τ/2):
    clampFineRect l u τ z=z:=by
  simp only [clampFineRect,min_eq_left hz.2,max_eq_right hz.1,min_eq_left hz']
  exact Complex.re_add_im z

private lemma clampFineRect_mem {h l u τ:ℝ}(hlu:l≤u)(hτ:0<τ){z:ℂ}(hz:z∈S h):
    clampFineRect l u τ z∈S h∧clampFineRect l u τ z∈lowRect l u τ:=by
  have hi:0<min z.im (τ/2):=lt_min hz.1 (half_pos hτ)
  have hh:min z.im (τ/2)<h:=(min_le_left _ _).trans_lt hz.2
  have ht:min z.im (τ/2)<τ:=(min_le_right _ _).trans_lt (half_lt_self hτ)
  have hl:l≤max l (min z.re u):=le_max_left _ _
  have hu:max l (min z.re u)≤u:=max_le hlu (min_le_right _ _)
  exact ⟨by simpa [clampFineRect,S] using And.intro hi hh,
    by simpa [clampFineRect,lowRect] using And.intro (And.intro hl hu) (And.intro hi ht)⟩

/-- True fine and coarse proper representatives of the same original
relative-end classes, with the fine entire open arc in the desired
low rectangle and the original physical correspondence retained.
Both chosen coarse real marks survive exactly because the literal
positive original tails are unchanged. -/
theorem actual_fine_gap_pinned_low_rectangle_with_tails {h k e:ℝ}{T:ℂ→ℂ}
    (Tc:ContinuousOn T (S h))(Tm:MapsTo T (S h) (S k))
    {J K J' K':Set ℝ}(α:ProperIdealPath h 0 0 J K)(β:ProperIdealPath k 0 e J' K')
    (hT:∀t∈Ioo (0:I) 1,T (α.path t)=β.path t)
    {l u τ:ℝ}(hτ:0<τ)(h₀:(α.path 0).re∈Ioo l u)(h₁:(α.path 1).re∈Ioo l u):
    ∃ α':ProperIdealPath h 0 0 J K,∃ β':ProperIdealPath k 0 e J' K',
      α'.path 0=α.path 0∧α'.path 1=α.path 1∧β'.path 0=β.path 0∧β'.path 1=β.path 1∧
      (∀t∈Ioo (0:I) 1,α'.path t∈lowRect l u τ)∧
      (∀t∈Ioo (0:I) 1,T (α'.path t)=β'.path t)∧
      ((actualProperPath α').extend=ᶠ[𝓝[>] (0:ℝ)](actualProperPath α).extend)∧
      ((actualProperPath α').extend=ᶠ[𝓝[<] (1:ℝ)](actualProperPath α).extend)∧
      ((actualProperPath β').extend=ᶠ[𝓝[>] (0:ℝ)](actualProperPath β).extend)∧
      ((actualProperPath β').extend=ᶠ[𝓝[<] (1:ℝ)](actualProperPath β).extend):=by
  classical
  let f:=clampFineRect l u τ
  let αc:C(I,ℂ):=⟨f∘α.path,(clampFineRect_cont l u τ).comp α.path.continuous⟩
  have hα₀:αc 0=α.path 0:=clampFineRect_eq ⟨h₀.1.le,h₀.2.le⟩ (by rw [α.start.2];exact (half_pos hτ).le)
  have hα₁:αc 1=α.path 1:=clampFineRect_eq ⟨h₁.1.le,h₁.2.le⟩ (by rw [α.finish.2];exact (half_pos hτ).le)
  have hαm:∀t∈Ioo (0:I) 1,αc t∈S h∧αc t∈lowRect l u τ:=fun t ht=>
    clampFineRect_mem (h₀.1.trans h₀.2).le hτ (α.interior t ht)
  let g:I→ℂ:=fun t=>if ht:t∈Ioo (0:I) 1 then T (αc t) else β.path t
  have hg₀:g 0=β.path 0:=by simp [g]
  have hg₁:g 1=β.path 1:=by simp [g]
  have hgEq:∀t∈Ioo (0:I) 1,g t=T (αc t):=fun t ht=>if_pos ht
  have hgC:Continuous g:=by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht:t∈Ioo (0:I) 1
    · have htN:∀ᶠ s:I in 𝓝 t,s∈Ioo (0:I) 1:=isOpen_Ioo.mem_nhds ht
      have hc:ContinuousAt (T∘αc) t:=
        (Tc.continuousAt ((isOpen_S h).mem_nhds (hαm t ht).1)).comp αc.continuous.continuousAt
      exact hc.congr (htN.mono (fun s hs=> (hgEq s hs).symm))
    · have he:t=0∨t=1:=by
        rcases eq_or_lt_of_le t.2.1 with he|hl
        · exact Or.inl (Subtype.ext he.symm)
        rcases eq_or_lt_of_le t.2.2 with he|hu
        · exact Or.inr (Subtype.ext he)
        exact False.elim (ht ⟨hl,hu⟩)
      have hx:(α.path t).re∈Ioo l u:=by rcases he with rfl|rfl <;> assumption
      have hy:(α.path t).im<τ/2:=by
        rcases he with rfl|rfl
        · rw [α.start.2];exact half_pos hτ
        · rw [α.finish.2];exact half_pos hτ
      have hNear:∀ᶠ s:I in 𝓝 t,(α.path s).re∈Ioo l u∧(α.path s).im<τ/2:=
        (((continuous_re.comp α.path.continuous).continuousAt.tendsto).eventually (isOpen_Ioo.mem_nhds hx)).and
          (((continuous_im.comp α.path.continuous).continuousAt.tendsto).eventually (Iio_mem_nhds hy))
      apply β.path.continuous.continuousAt.congr
      filter_upwards [hNear] with s hs
      by_cases hsi:s∈Ioo (0:I) 1
      · rw [hgEq s hsi,show αc s=α.path s from clampFineRect_eq ⟨hs.1.1.le,hs.1.2.le⟩ hs.2.le,hT s hsi]
      · exact (if_neg hsi).symm
  let α':ProperIdealPath h 0 0 J K:=⟨αc,fun t ht=>(hαm t ht).1,
    by rw [hα₀];exact α.start,by rw [hα₁];exact α.finish⟩
  let β':ProperIdealPath k 0 e J' K':=⟨⟨g,hgC⟩,fun t ht=>by change g t∈S k;rw [hgEq t ht];exact Tm (hαm t ht).1,
    by change (g 0).re∈J'∧(g 0).im=0;rw [hg₀];exact β.start,
    by change (g 1).re∈K'∧(g 1).im=e;rw [hg₁];exact β.finish⟩
  have hFix(t:I)(ht:t∈Ioo (0:I) 1)(hr:α.path t∈lowRect l u (τ/2)):
      α'.path t=α.path t∧β'.path t=β.path t:=by
    have he:αc t=α.path t:=clampFineRect_eq hr.1 hr.2.2.le
    exact ⟨he,by change g t=β.path t;rw [hgEq t ht,he,hT t ht]⟩
  have hNear₀:=actual_tendsto_low_rect (half_pos hτ) h₀ (actual_proper_lower_start_limit α)
  have hNear₁:=actual_tendsto_low_rect (half_pos hτ) h₁ (actual_proper_lower_finish_limit α)
  have he₀:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),(actualProperPath α').extend t=(actualProperPath α).extend t∧
      (actualProperPath β').extend t=(actualProperPath β).extend t:=by
    filter_upwards [Ioo_mem_nhdsGT one_pos,hNear₀] with t ht hr
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩] at hr
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,
      Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact hFix _ ⟨ht.1,ht.2⟩ hr
  have he₁:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),(actualProperPath α').extend t=(actualProperPath α).extend t∧
      (actualProperPath β').extend t=(actualProperPath β).extend t:=by
    filter_upwards [Ioo_mem_nhdsLT one_pos,hNear₁] with t ht hr
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩] at hr
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,
      Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact hFix _ ⟨ht.1,ht.2⟩ hr
  exact ⟨α',β',hα₀,hα₁,hg₀,hg₁,fun t ht=>(hαm t ht).2,fun t ht=>(hgEq t ht).symm,
    he₀.mono fun _ h=>h.1,he₁.mono fun _ h=>h.1,he₀.mono fun _ h=>h.2,he₁.mono fun _ h=>h.2⟩

/-- The same exact low-rectangle replacement, omitting the explicit
fixed-tail output when only real marked endpoints are needed. -/
theorem actual_fine_gap_pinned_low_rectangle {h k e:ℝ}{T:ℂ→ℂ}
    (Tc:ContinuousOn T (S h))(Tm:MapsTo T (S h) (S k))
    {J K J' K':Set ℝ}(α:ProperIdealPath h 0 0 J K)(β:ProperIdealPath k 0 e J' K')
    (hT:∀t∈Ioo (0:I) 1,T (α.path t)=β.path t)
    {l u τ:ℝ}(hτ:0<τ)(h₀:(α.path 0).re∈Ioo l u)(h₁:(α.path 1).re∈Ioo l u):
    ∃ α':ProperIdealPath h 0 0 J K,∃ β':ProperIdealPath k 0 e J' K',
      α'.path 0=α.path 0∧α'.path 1=α.path 1∧β'.path 0=β.path 0∧β'.path 1=β.path 1∧
      (∀t∈Ioo (0:I) 1,α'.path t∈lowRect l u τ)∧
      ∀t∈Ioo (0:I) 1,T (α'.path t)=β'.path t:=by
  obtain ⟨α',β',ha₀,ha₁,hb₀,hb₁,hRect,hT',_,_,_,_⟩:=
    actual_fine_gap_pinned_low_rectangle_with_tails Tc Tm α β hT hτ h₀ h₁
  exact ⟨α',β',ha₀,ha₁,hb₀,hb₁,hRect,hT'⟩

end GeneralMultibrot.CanonicalFullContinuum

/-
Private general-degree Multibrot. Actual ordered marked strip
rectangle for a side (u,v) of the true ordinary circle. The boundary
labels are those of the actual holomorphic coordinate, not chosen
independently of its vertical leaves.
-/
module
public import GeneralMultibrot.ActualDLOrderedStrip
public import GeneralMultibrot.ActualDLOrderedHPFull
public import GeneralMultibrot.CanonicalPhysicalMarkedMonotonicity
public import GeneralMultibrot.ActualDLSeriesMetric
public import GeneralMultibrot.ActualDLVerticalMeasure

@[expose] public section
open Set Filter Topology Function Complex
open scoped Real
open GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ActualDLSeriesMetric (PhysicalRect)
open GeneralMultibrot.ActualDLVerticalMeasure (line)
noncomputable section
namespace GeneralMultibrot.ActualDLOrderedStrip
set_option maxHeartbeats 2300000

structure FullWaveRect (h u v K:ℝ)(Q q:ℂ→ℂ)(X Y:ℝ→ℝ):Prop where
  base:WaveRect h u v K Q q X Y
  lowForward:∀s∈Ioo 0 K,Tendsto q (𝓝[Bx K] (s:ℂ)) (𝓝 (X s:ℂ))
  highForward:∀s∈Ioo 0 K,Tendsto q (𝓝[Bx K] ((s:ℂ)+I)) (𝓝 (Y s:ℂ))

/-- The true side rectangle exists with the ordered endpoint
labels and both actual forward/backward ideal limits. -/
theorem exists_actual_full_wave_rect {h u v:ℝ}(hh:0<h)(huv:u<v)(hvu:v<u+1):
    ∃K Q q X Y,FullWaveRect h u v K Q q X Y:=by
  let f:=lowerMark h
  have hf:=lowerMark_mono hh
  have hlu:v-1<u:=by linarith
  obtain ⟨K,F,G,p₀,q₀,H⟩:=actual_ordered_hp_four_sides_full (hf hlu) (hf hvu) (Or.inr (hf huv))
  let Q:=G ∘ se h
  let q:=sl h ∘ F
  have Qd:DifferentiableOn ℂ Q (S h):=H.rect.d'.comp (se_diff h).differentiableOn (se_maps hh)
  have qd:DifferentiableOn ℂ q (Bx K):=(sl_diff h).comp H.rect.d H.rect.m
  have Qm:MapsTo Q (S h) (Bx K):=H.rect.m'.comp (se_maps hh)
  have qm:MapsTo q (Bx K) (S h):=(sl_maps hh).comp H.rect.m
  have hRect:PhysicalRect K (S h) Q q:=by
    refine ⟨H.rect.pos,isOpen_S h,Qd,qd,Qm,qm,?_,?_⟩
    · intro z hz;change sl h (F (G (se h z)))=z
      rw [H.rect.r _ (se_maps hh hz),sl_se hh hz]
    · intro z hz;change G (se h (sl h (F z)))=z
      rw [se_sl hh (H.rect.m hz),H.rect.l _ hz]
  have hImg₀:f '' Ioo (v-1) u=Ioo (f (v-1)) (f u):=(lowerMark_cont h).image_Ioo_of_strictMono hf
  have hImg₁:f '' Ioo v (u+1)=Ioo (f v) (f (u+1)):=(lowerMark_cont h).image_Ioo_of_strictMono hf
  have hSel(s:ℝ)(hs:s∈Ioo 0 K):∃x∈Ioo (v-1) u,∃y∈Ioo v (u+1),
      p₀ (f x)=s∧q₀ (f y)=s∧
      Tendsto (q ∘ line s) (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ))∧
      Tendsto (q ∘ line s) (𝓝[<] (1:ℝ)) (𝓝 (y:ℂ)):=by
    obtain ⟨a,ha,h0⟩:=H.rect.start s hs
    obtain ⟨b,hb,h1⟩:=H.rect.fin s hs
    obtain ⟨x,hx,rfl⟩:=show a∈f '' Ioo (v-1) u from hImg₀.symm ▸ ha
    obtain ⟨y,hy,rfl⟩:=show b∈f '' Ioo v (u+1) from hImg₁.symm ▸ hb
    have h₀:Tendsto (F ∘ line s) (𝓝[>] (0:ℝ)) (𝓝[upperHP] (f x:ℂ)):=by
      refine tendsto_nhdsWithin_iff.mpr ⟨h0,?_⟩
      filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using H.rect.m (CanonicalQuadCore.bx_pt hs ht)
    have h₁:Tendsto (F ∘ line s) (𝓝[<] (1:ℝ)) (𝓝[upperHP] (f y:ℂ)):=by
      refine tendsto_nhdsWithin_iff.mpr ⟨h1,?_⟩
      filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using H.rect.m (CanonicalQuadCore.bx_pt hs ht)
    have hp₀:= (H.bot _ ha).comp h₀
    have hp₁:= (H.top _ hb).comp h₁
    have hL0:Tendsto (G ∘ F ∘ line s) (𝓝[>] (0:ℝ)) (𝓝 (s:ℂ)):=by
      have h':Tendsto (line s) (𝓝[>] (0:ℝ)) (𝓝 (s:ℂ)):=by
        simpa [line] using (((ActualDLVerticalMeasure.line_d s).continuous.continuousAt (x:=(0:ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
      refine h'.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      exact (H.rect.l _ (CanonicalQuadCore.bx_pt hs ht)).symm
    have hL1:Tendsto (G ∘ F ∘ line s) (𝓝[<] (1:ℝ)) (𝓝 ((s:ℂ)+I)):=by
      have h:=((ActualDLVerticalMeasure.line_d s).continuous.continuousAt (x:=(1:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
      have h':Tendsto (line s) (𝓝[<] (1:ℝ)) (𝓝 ((s:ℂ)+I)):=by simpa [line] using h
      refine h'.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
      exact (H.rect.l _ (CanonicalQuadCore.bx_pt hs ht)).symm
    have ep:p₀ (f x)=s:=Complex.ofReal_injective (tendsto_nhds_unique hp₀ hL0)
    have eq:q₀ (f y)=s:=Complex.ofReal_injective (add_right_cancel (tendsto_nhds_unique hp₁ hL1))
    exact ⟨x,hx,y,hy,ep,eq,((sl_lowerMark hh x).comp h₀).mono_right nhdsWithin_le_nhds,
      ((sl_lowerMark hh y).comp h₁).mono_right nhdsWithin_le_nhds⟩
  classical
  have hSel'(s:ℝ):∃x y:ℝ,s∈Ioo 0 K→
      x∈Ioo (v-1) u∧y∈Ioo v (u+1)∧p₀ (f x)=s∧q₀ (f y)=s∧
      Tendsto (q ∘ line s) (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ))∧
      Tendsto (q ∘ line s) (𝓝[<] (1:ℝ)) (𝓝 (y:ℂ)):=by
    by_cases hs:s∈Ioo 0 K
    · obtain ⟨x,hx,y,hy,hp,hq,hl,hr⟩:=hSel s hs
      exact ⟨x,y,fun _=>⟨hx,hy,hp,hq,hl,hr⟩⟩
    · exact ⟨0,0,fun h=>False.elim (hs h)⟩
  choose X Y hXY using hSel'
  have hX(s:ℝ)(hs:s∈Ioo 0 K):X s∈Ioo (v-1) u:=(hXY s hs).1
  have hY(s:ℝ)(hs:s∈Ioo 0 K):Y s∈Ioo v (u+1):=(hXY s hs).2.1
  have ep(s:ℝ)(hs:s∈Ioo 0 K):p₀ (f (X s))=s:=(hXY s hs).2.2.1
  have eq(s:ℝ)(hs:s∈Ioo 0 K):q₀ (f (Y s))=s:=(hXY s hs).2.2.2.1
  refine ⟨K,Q,q,X,Y,⟨⟨hRect,hh,huv,hvu,fun s hs=>hX s hs,fun s hs=>hY s hs,?_,?_,
    fun s hs=>(hXY s hs).2.2.2.2.1,fun s hs=>(hXY s hs).2.2.2.2.2,?_,?_⟩,?_,?_⟩⟩
  · intro s hs t ht hst
    by_contra! h
    have h₁:f (X s)∈Ioo (f (v-1)) (f u):=hImg₀ ▸ mem_image_of_mem f (hX s hs)
    have h₂:f (X t)∈Ioo (f (v-1)) (f u):=hImg₀ ▸ mem_image_of_mem f (hX t ht)
    have hp:=H.p_mono.monotoneOn h₂ h₁ (hf.monotone h)
    rw [ep s hs,ep t ht] at hp
    exact hst.not_ge hp
  · intro s hs t ht hst
    by_contra! h
    have h₁:f (Y s)∈Ioo (f v) (f (u+1)):=hImg₁ ▸ mem_image_of_mem f (hY s hs)
    have h₂:f (Y t)∈Ioo (f v) (f (u+1)):=hImg₁ ▸ mem_image_of_mem f (hY t ht)
    have hp:=H.q_anti.antitoneOn h₁ h₂ (hf.monotone h)
    rw [eq s hs,eq t ht] at hp
    exact hst.not_ge hp
  · intro x hx
    have hE:se h (x:ℂ)=(f x:ℂ):=by
      change exp (π*(x:ℂ)/h)=((Real.exp (π*x/h)):ℂ)
      exact exp_low x
    have hse:Tendsto (se h) (𝓝[S h] (x:ℂ)) (𝓝[upperHP] (f x:ℂ)):=by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · rw [←hE];exact (se_diff h).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · exact eventually_mem_nhdsWithin.mono fun z hz=>se_maps hh hz
    have hLim:=(H.bot _ (hImg₀ ▸ mem_image_of_mem f hx)).comp hse
    simpa [Q,Function.comp_def] using continuous_im.continuousAt.tendsto.comp hLim
  · intro x hx
    have hE:se h (x:ℂ)=(f x:ℂ):=by
      change exp (π*(x:ℂ)/h)=((Real.exp (π*x/h)):ℂ)
      exact exp_low x
    have hse:Tendsto (se h) (𝓝[S h] (x:ℂ)) (𝓝[upperHP] (f x:ℂ)):=by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · rw [←hE];exact (se_diff h).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · exact eventually_mem_nhdsWithin.mono fun z hz=>se_maps hh hz
    have hLim:=(H.top _ (hImg₁ ▸ mem_image_of_mem f hx)).comp hse
    simpa [Q,Function.comp_def] using continuous_im.continuousAt.tendsto.comp hLim

  · intro s hs
    obtain ⟨a,ha,hL⟩:=H.lowFull s hs
    obtain ⟨x,hx,rfl⟩:=show a∈f '' Ioo (v-1) u from hImg₀.symm ▸ ha
    have hL':Tendsto F (𝓝[Bx K] (s:ℂ)) (𝓝[upperHP] (f x:ℂ)):=
      tendsto_nhdsWithin_iff.mpr ⟨hL,eventually_mem_nhdsWithin.mono (fun z hz=>H.rect.m hz)⟩
    have hq: Tendsto q (𝓝[Bx K] (s:ℂ)) (𝓝 (x:ℂ)):=
      ((sl_lowerMark hh x).comp hL').mono_right nhdsWithin_le_nhds
    have hv:Tendsto (line s) (𝓝[>] (0:ℝ)) (𝓝[Bx K] (s:ℂ)):=by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa [line] using (((ActualDLVerticalMeasure.line_d s).continuous.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
      · exact (show ∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ioo 0 1 from Ioo_mem_nhdsGT one_pos).mono (fun t ht=>CanonicalQuadCore.bx_pt hs ht)
    have he:x=X s:=Complex.ofReal_injective (tendsto_nhds_unique (hq.comp hv) (hXY s hs).2.2.2.2.1)
    rwa [he] at hq
  · intro s hs
    obtain ⟨a,ha,hL⟩:=H.highFull s hs
    obtain ⟨x,hx,rfl⟩:=show a∈f '' Ioo v (u+1) from hImg₁.symm ▸ ha
    have hL':Tendsto F (𝓝[Bx K] ((s:ℂ)+I)) (𝓝[upperHP] (f x:ℂ)):=
      tendsto_nhdsWithin_iff.mpr ⟨hL,eventually_mem_nhdsWithin.mono (fun z hz=>H.rect.m hz)⟩
    have hq:Tendsto q (𝓝[Bx K] ((s:ℂ)+I)) (𝓝 (x:ℂ)):=
      ((sl_lowerMark hh x).comp hL').mono_right nhdsWithin_le_nhds
    have hv:Tendsto (line s) (𝓝[<] (1:ℝ)) (𝓝[Bx K] ((s:ℂ)+I)):=by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa [line] using (((ActualDLVerticalMeasure.line_d s).continuous.continuousAt (x:=(1:ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
      · exact (show ∀ᶠ t:ℝ in 𝓝[<] 1,t∈Ioo 0 1 from Ioo_mem_nhdsLT one_pos).mono (fun t ht=>CanonicalQuadCore.bx_pt hs ht)
    have he:x=Y s:=Complex.ofReal_injective (tendsto_nhds_unique (hq.comp hv) (hXY s hs).2.2.2.2.2)
    rwa [he] at hq

end GeneralMultibrot.ActualDLOrderedStrip

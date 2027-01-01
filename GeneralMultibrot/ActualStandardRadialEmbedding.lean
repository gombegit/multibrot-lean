/-
Private general-degree Multibrot AL6.6. A genuine physical annular
radial standard cut, with its two actual different landed endpoints
removed from the physical complement, is a CLOSED embedded line
there. Both bounded-chart end limits and exact integer deck fibers
are retained. This supplies actual input to the simultaneous
universal-cover standard-cut avoidance theorem.
-/
module
public import GeneralMultibrot.ActualAnnularCutClosures
public import Mathlib.Order.Interval.Set.IsoIoo

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.ActualAnnularCutClosures
open GeneralMultibrot.BoundedLocalBranches (strip_open)
open GeneralMultibrot.AnnularTurnLift (AnnularStripCover)
noncomputable section
namespace GeneralMultibrot.ActualStandardRadialEmbedding
set_option maxHeartbeats 1800000

/-- Ordinary whole real parameter for a genuine finite positive
open radial interval. -/
def realRadialHomeo {h:ℝ}(hh:0<h):ℝ≃ₜ Ioo 0 h:=by
  let g:Ioo (-1:ℝ) 1→Ioo (0:ℝ) h:=fun t=>⟨h*((t:ℝ)+1)/2,by
    constructor
    · have ht:0<(t:ℝ)+1:=by linarith [t.2.1]
      exact div_pos (mul_pos hh ht) (by norm_num)
    · nlinarith [mul_pos hh (sub_pos.mpr t.2.2)]⟩
  have hs:StrictMono g:=by
    intro u v huv
    change h*((u:ℝ)+1)/2<h*((v:ℝ)+1)/2
    have ht:(u:ℝ)<v:=huv
    nlinarith [mul_pos hh (sub_pos.mpr ht)]
  have hsur:Surjective g:=by
    intro v
    let t:ℝ:=2*(v:ℝ)/h-1
    have ht:t∈Ioo (-1:ℝ) 1:=by
      dsimp[t]
      constructor
      · have hp:0<2*(v:ℝ)/h:=div_pos (by linarith [v.2.1]) hh;linarith
      · have hp:2*(v:ℝ)/h<2:=(div_lt_iff₀ hh).mpr (by linarith [v.2.2]);linarith
    refine ⟨⟨t,ht⟩,Subtype.ext ?_⟩
    change h*(t+1)/2=(v:ℝ)
    dsimp[t];field_simp [hh.ne'] <;> ring
  exact ((orderIsoIooNegOneOne ℝ).trans (StrictMono.orderIsoOfSurjective g hs hsur)).toHomeomorph

/-- A true radial cut is a closed embedded physical line in the
surface obtained by removing its landed lower/upper endpoints.
Its whole range is precisely the open actual cut, not its closure. -/
theorem actual_standard_radial_closedEmbedding {Ω K Y:Set ℂ}{R:ℂ→ℂ}{h s:ℝ}
    (A:AnnularStripCover h (Ω\K) R)(hΩb:IsBounded Ω)
    (hFib:∀z∈verticalStrip h,∀w∈verticalStrip h,R z=R w→∃n:ℤ,w=z+(n:ℂ)*I)
    {l u:ℂ}(hne:l≠u)(hlY:l∉Y)(huY:u∉Y)
    (hRY: R '' cutStrip h s⊆Y)
    (hl:Tendsto (fun t:ℝ=>R ((t:ℂ)+(s:ℂ)*I)) (𝓝[>] 0) (𝓝 l))
    (hu:Tendsto R (𝓝[verticalStrip h] ((h:ℂ)+(s:ℂ)*I)) (𝓝 u)):
    ∃g:ℝ→Y,IsClosedEmbedding g∧(Subtype.val:Y→ℂ) '' range g=R '' cutStrip h s:=by
  let p:ℝ→ℂ:=fun t=>(t:ℂ)+(s:ℂ)*I
  have hp:Continuous p:=by unfold p;fun_prop
  have hpM:MapsTo p (Ioo 0 h) (verticalStrip h):=fun t ht=>by simpa [p,verticalStrip] using ht
  have hpCut:MapsTo p (Ioo 0 h) (cutStrip h s):=fun t ht=>⟨hpM ht,by simp [p]⟩
  have hUpper:Tendsto (R∘p) (𝓝[<] h) (𝓝 u):=by
    apply hu.comp
    refine tendsto_nhdsWithin_iff.2 ⟨hp.continuousAt.tendsto.comp nhdsWithin_le_nhds,?_⟩
    filter_upwards [Ioo_mem_nhdsLT A.pos] with t ht using hpM ht
  let G:ℝ→ℂ:=fun t=>if t=0 then l else if t=h then u else R (p t)
  have hG0:G 0=l:=by simp [G]
  have hGh:G h=u:=by simp [G,A.pos.ne']
  have hGi:∀t∈Ioo 0 h,G t=R (p t):=fun t ht=>by simp [G,ht.1.ne',ht.2.ne]
  have hGc:ContinuousOn G (Icc 0 h):=by
    intro t ht
    rcases ht.1.eq_or_lt with he|ht0
    · subst t
      apply continuousWithinAt_sdiff_self.mp
      rw [ContinuousWithinAt,hG0]
      have hh:𝓝[Icc (0:ℝ) h\{0}] 0≤𝓝[>] 0:=nhdsWithin_mono _ (fun v hv=>lt_of_le_of_ne hv.1.1 (Ne.symm hv.2))
      refine (hl.mono_left hh).congr' ?_
      filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds : 𝓝[Icc (0:ℝ) h\{0}] 0≤𝓝 0) (Iio_mem_nhds A.pos)] with v hv hh'
      exact (hGi v ⟨lt_of_le_of_ne hv.1.1 (Ne.symm hv.2),hh'⟩).symm
    rcases ht.2.eq_or_lt with he|hth
    · subst t
      apply continuousWithinAt_sdiff_self.mp
      rw [ContinuousWithinAt,hGh]
      have hh:𝓝[Icc (0:ℝ) h\{h}] h≤𝓝[<] h:=nhdsWithin_mono _ (fun v hv=>lt_of_le_of_ne hv.1.2 hv.2)
      refine (hUpper.mono_left hh).congr' ?_
      filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds : 𝓝[Icc (0:ℝ) h\{h}] h≤𝓝 h) (Ioi_mem_nhds A.pos)] with v hv hh'
      exact (hGi v ⟨hh',lt_of_le_of_ne hv.1.2 hv.2⟩).symm
    · have htI:t∈Ioo 0 h:=⟨ht0,hth⟩
      have hC:ContinuousAt (R∘p) t:=(A.holo.continuousOn.continuousAt ((strip_open h).mem_nhds (hpM htI))).comp hp.continuousAt
      apply (hC.congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [isOpen_Ioo.mem_nhds htI] with z hz using hGi z hz
  have hGY:∀t∈Ioo 0 h,G t∈Y:=fun t ht=>(hGi t ht).symm ▸ hRY (mem_image_of_mem _ (hpCut ht))
  have hInj:InjOn G (Icc 0 h):=by
    intro t ht r hr he
    by_cases htI:t∈Ioo 0 h
    · by_cases hrI:r∈Ioo 0 h
      · obtain ⟨n,hn⟩:=hFib _ (hpM htI) _ (hpM hrI) (by simpa [hGi t htI,hGi r hrI] using he)
        exact (by simpa [p] using congrArg Complex.re hn : r=t).symm
      · exfalso
        have hOut:G r∉Y:=by
          rcases hr.1.eq_or_lt with he|hr0
          · rw [←he,hG0];exact hlY
          · have he:r=h:=le_antisymm hr.2 (not_lt.mp fun hrh=>hrI ⟨hr0,hrh⟩)
            rw [he,hGh];exact huY
        exact hOut (he ▸ hGY t htI)
    · by_cases hrI:r∈Ioo 0 h
      · exfalso
        have hOut:G t∉Y:=by
          rcases ht.1.eq_or_lt with he|ht0
          · rw [←he,hG0];exact hlY
          · have he:t=h:=le_antisymm ht.2 (not_lt.mp fun hth=>htI ⟨ht0,hth⟩)
            rw [he,hGh];exact huY
        exact hOut (he.symm ▸ hGY r hrI)
      · have htE:t=0∨t=h:=by rcases ht.1.eq_or_lt with he|ht0;exact Or.inl he.symm;exact Or.inr (le_antisymm ht.2 (not_lt.mp fun hth=>htI ⟨ht0,hth⟩))
        have hrE:r=0∨r=h:=by rcases hr.1.eq_or_lt with he|hr0;exact Or.inl he.symm;exact Or.inr (le_antisymm hr.2 (not_lt.mp fun hrh=>hrI ⟨hr0,hrh⟩))
        rcases htE with rfl|rfl <;> rcases hrE with rfl|rfl <;> first | rfl | rw [hG0,hGh] at he;exact (hne he).elim | rw [hGh,hG0] at he;exact (hne he.symm).elim
  let E:Icc (0:ℝ) h→ℂ:=fun t=>G t
  haveI:CompactSpace (Icc (0:ℝ) h):=isCompact_iff_compactSpace.mp isCompact_Icc
  have hEc:Continuous E:=continuousOn_iff_continuous_domRestrict.mp hGc
  have hEi:Injective E:=fun t r he=>Subtype.ext (hInj t.2 r.2 he)
  have hEmb:Topology.IsClosedEmbedding E:=hEc.isClosedEmbedding hEi
  let j:Ioo (0:ℝ) h→Icc (0:ℝ) h:=fun t=>⟨t.1,Ioo_subset_Icc_self t.2⟩
  have hj:Topology.IsEmbedding j:=Topology.IsEmbedding.subtypeVal.of_comp_iff.mp (show Topology.IsEmbedding ((Subtype.val:Icc (0:ℝ) h→ℝ)∘j) from Topology.IsEmbedding.subtypeVal)
  let g₀:Ioo (0:ℝ) h→Y:=fun t=>⟨G t,hGY t t.2⟩
  have hgEmb:Topology.IsEmbedding g₀:=Topology.IsEmbedding.subtypeVal.of_comp_iff.mp (show Topology.IsEmbedding (E∘j) from hEmb.isEmbedding.comp hj)
  obtain ⟨_,_,hClos⟩:=actual_radial_cut_closure A hΩb hl hu
  have hRan:(range g₀:Set Y)=(Subtype.val:Y→ℂ)⁻¹'closure (R '' cutStrip h s):=by
    ext v
    constructor
    · rintro ⟨t,rfl⟩
      change G t∈closure (R '' cutStrip h s)
      rw [hGi t t.2]
      exact subset_closure (mem_image_of_mem R (hpCut t.2))
    · intro hv
      change (v:ℂ)∈closure (R '' cutStrip h s) at hv
      rw [hClos] at hv
      rcases hv with ⟨z,hz,he⟩|hv
      · let t:Ioo (0:ℝ) h:=⟨z.re,hz.1⟩
        have hz' : p t=z := Complex.ext (by simp [p,t]) (by simp [p,t,hz.2])
        exact ⟨t,Subtype.ext (by change G t=v.1;rw [hGi t t.2,hz'];exact he)⟩
      · rcases hv with hv|hv
        · exact (hlY (mem_singleton_iff.mp hv ▸ v.2)).elim
        · exact (huY (mem_singleton_iff.mp hv ▸ v.2)).elim
  have hClosed:Topology.IsClosedEmbedding g₀:=⟨hgEmb,by rw [hRan];exact isClosed_closure.preimage continuous_subtype_val⟩
  let g:=g₀∘realRadialHomeo A.pos
  refine ⟨g,hClosed.comp (realRadialHomeo A.pos).isClosedEmbedding,?_⟩
  rw [show range g=range g₀ from (realRadialHomeo A.pos).surjective.range_comp _]
  ext v
  constructor
  · rintro ⟨w,⟨t,rfl⟩,rfl⟩
    change G t∈R '' cutStrip h s
    rw [hGi t t.2]
    exact mem_image_of_mem R (hpCut t.2)
  · rintro ⟨z,hz,rfl⟩
    let t:Ioo (0:ℝ) h:=⟨z.re,hz.1⟩
    refine ⟨g₀ t,mem_range_self t,?_⟩
    change G t=R z
    have hpz:p t=z:=Complex.ext (by simp [p,t]) (by simp [p,t,hz.2])
    rw [hGi t t.2,hpz]

end GeneralMultibrot.ActualStandardRadialEmbedding

/-
Private general-degree Multibrot AL6.6. Each actual proper
individual-cut avoiding representative of one genuine horizontal
flower class supplies a finite path in the canonical universal
strip between ANY prescribed sufficiently narrow lower and far
collars of that SAME class. The real selected ideal marks need not
agree between representatives; their lifted boundary lines do.
-/
module
public import GeneralMultibrot.CanonicalActualStripStandardAvoidance
public import GeneralMultibrot.CanonicalActualContactGlobalSplice
public import GeneralMultibrot.CanonicalActualGapMarkedClass

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
noncomputable section
namespace GeneralMultibrot.CanonicalActualProperCollarTruncation
set_option maxHeartbeats 1500000

/-- Actual finite truncation of an individual avoiding proper
representative into the two correct connected collar regions. -/
theorem actual_proper_arc_collar_truncation {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(a:Arc P h){τ υ:ℝ}(hτ:0<τ)(hυ:0<υ)
    (β:ProperIdealPath (h a.e) 0 (h a.e) univ a.J){C:Set Y}
    (hAvoid:∀(t:I)(ht:t∈Ioo (0:I) 1),((H.af a.e).maps.restrict:S (h a.e)→Y) ⟨β.path t,β.interior t ht⟩∉C):
    ∃u:S (h a.e), (u:ℂ)∈S τ∧∃v:S (h a.e),a.T v∈S υ∧
      ∃γ:Path u v,∀t,((H.af a.e).maps.restrict:S (h a.e)→Y) (γ t)∉C:=by
  let p:=actualProperPath β
  let g:ℝ→ℂ:=p.extend
  have gm:MapsTo g (Ioo 0 1) (S (h a.e)):=by
    intro t ht;change p.extend t∈S (h a.e);rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact β.interior _ ht
  have hg0:Tendsto g (𝓝[>] (0:ℝ)) (𝓝[S (h a.e)] (β.path 0)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [g,p,actualProperPath,Path.extend_zero] using (p.continuous_extend.continuousAt (x:=(0:ℝ))).tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using gm ht
  have hg1:Tendsto g (𝓝[<] (1:ℝ)) (𝓝[S (h a.e)] (β.path 1)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [g,p,actualProperPath,Path.extend_one] using (p.continuous_extend.continuousAt (x:=(1:ℝ))).tendsto.mono_left (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using gm ht
  have hGlo:Tendsto (im∘g) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have he:=(continuous_im.tendsto (β.path 0)).comp (hg0.mono_right nhdsWithin_le_nhds)
    simpa only [β.start.2] using he
  obtain ⟨_,_,_,_,D⟩:=H.cf a.L a.N
  obtain ⟨w,hw⟩:=D.lim_up a.L.m β.finish.1
  have hFarEq:β.path 1=((β.path 1).re:ℂ)+h a.e*Complex.I:=by apply Complex.ext <;> simp [β.finish.2]
  rw [←hFarEq] at hw
  have hGhi:Tendsto (fun t=> (a.T (g t)).im) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    have h:=(continuous_im.tendsto (w:ℂ)).comp (hw.comp hg1)
    simpa [Function.comp_def] using h
  have hL:∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ioo (0:ℝ) (1/2)∧g t∈S τ:=by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num),hGlo.eventually (gt_mem_nhds hτ)] with t ht hu
    exact ⟨ht,⟨(gm ⟨ht.1,by linarith [ht.2]⟩).1,hu⟩⟩
  have hR:∀ᶠ t:ℝ in 𝓝[<] 1,t∈Ioo (1/2:ℝ) 1∧a.T (g t)∈S υ:=by
    filter_upwards [Ioo_mem_nhdsLT (show (1/2:ℝ)<1 by norm_num),hGhi.eventually (gt_mem_nhds hυ)] with t ht hu
    exact ⟨ht,⟨(a.L.m (gm ⟨by linarith [ht.1],ht.2⟩)).1,hu⟩⟩
  obtain ⟨s,hs,hSL⟩:=hL.exists
  obtain ⟨t,ht,hTR⟩:=hR.exists
  let s' : I:=⟨s,hs.1.le,by linarith [hs.2]⟩
  let t' : I:=⟨t,by linarith [ht.1],ht.2.le⟩
  have hsi:s'∈Ioo (0:I) 1:=by change 0<s∧s<1;exact ⟨hs.1,by linarith [hs.2]⟩
  have hti:t'∈Ioo (0:I) 1:=by change 0<t∧t<1;exact ⟨by linarith [ht.1],ht.2⟩
  have hst:s'≤t':=by change s≤t;linarith [hs.2,ht.1]
  have hInt(v:I)(hv:v∈Icc s' t'):v∈Ioo (0:I) 1:=⟨hsi.1.trans_le hv.1,hv.2.trans_lt hti.2⟩
  let u:S (h a.e):=⟨β.path s',β.interior s' hsi⟩
  let v:S (h a.e):=⟨β.path t',β.interior t' hti⟩
  let η:Path u v:=actual_strip_subpath β.path hst (fun w hw=>β.interior w (hInt w hw))
  have hU:(u:ℂ)∈S τ:=by change β.path s'∈S τ;change p.extend s∈S τ at hSL;rw [Path.extend_apply _ s'.2] at hSL;exact hSL
  have hV:a.T v∈S υ:=by change a.T (β.path t')∈S υ;change a.T (p.extend t)∈S υ at hTR;rw [Path.extend_apply _ t'.2] at hTR;exact hTR
  refine ⟨u,hU,v,hV,η,?_⟩
  intro q
  exact hAvoid _ (hInt _ ⟨Icc.le_convexComb hst q,Icc.convexComb_le hst q⟩)

end GeneralMultibrot.CanonicalActualProperCollarTruncation

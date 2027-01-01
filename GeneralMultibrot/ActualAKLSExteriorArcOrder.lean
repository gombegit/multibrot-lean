/- Actual ordering of two distinct proper lifted annular arcs at
both ends. No orientation of a merely abstract marked phase set
is assumed; this is an order theorem on genuine disjoint curves. -/
module
public import GeneralMultibrot.ActualArcOrderCore

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ArcOrder
namespace GeneralMultibrot.ActualAKLSExteriorArcOrder
set_option maxHeartbeats 2000000

/-- If the imaginary limits at the right end are strictly ordered,
the corresponding left-end imaginary limits have the same weak order. -/
theorem actual_proper_arc_ends_order {g h:ℝ→ℂ}
    (hg:Arc g)(hh:Arc h)(hDis:Dis g h)
    (hgR:Tendsto (fun s=>(g s).re) atTop atTop)
    (hhR:Tendsto (fun s=>(h s).re) atTop atTop)
    {a b c e:ℝ}
    (hg0:Tendsto (fun s=>(g s).im) atBot (𝓝 a))
    (hh0:Tendsto (fun s=>(h s).im) atBot (𝓝 b))
    (hg1:Tendsto (fun s=>(g s).im) atTop (𝓝 c))
    (hh1:Tendsto (fun s=>(h s).im) atTop (𝓝 e))
    (hce:c < e):a≤b:=by
  by_contra! hba
  have hNear:∀ᶠ s in atBot,(h s).im < (a+b)/2 ∧ (a+b)/2 < (g s).im:=
    (hh0.eventually_lt_const (by linarith)).and (hg0.eventually_const_lt (by linarith))
  obtain ⟨T,hT⟩:=eventually_atBot.1 hNear
  obtain ⟨u,hu,v,hv,hGu,hGv,hE⟩:=exists_good2 hh hg T
  have hBelow:Below h g:=⟨u,v,hGu,hGv,hE,(hT u hu).1.trans (hT v hv).2⟩
  have hRight(s:ℝ):∀ᶠ t in atTop,(h s).re < (h t).re ∧ (g s).re < (h t).re ∧
      (h s).re < (g t).re ∧ (g s).re < (g t).re:=by
    exact (hhR.eventually_gt_atTop (h s).re).and ((hhR.eventually_gt_atTop (g s).re).and
      ((hgR.eventually_gt_atTop (h s).re).and (hgR.eventually_gt_atTop (g s).re)))
  exact not_le_of_gt hce (hBelow.le_end hh hg hDis.symm hRight hh1 hg1)

/-- Straighten only the real coordinate of a lifted exterior arc;
this is an actual coordinate injection from positive real half-plane
to the entire strip-log plane. -/
def squeeze (z:ℂ):ℂ:=(Real.log z.re:ℂ)+(z.im:ℂ)*I

lemma squeeze_inj {z w:ℂ}(hz:0 < z.re)(hw:0 < w.re)
    (he:squeeze z=squeeze w):z=w:=by
  have hR:Real.log z.re=Real.log w.re:=by simpa [squeeze] using congrArg Complex.re he
  have hI:z.im=w.im:=by simpa [squeeze] using congrArg Complex.im he
  apply Complex.ext
  · have h:=congrArg Real.exp hR
    simpa only [Real.exp_log hz,Real.exp_log hw] using h
  · exact hI

/-- The proper-arc ordering theorem applied to two genuine logarithmic
lifts of disjoint exterior curves. Real coordinates tend to zero on
the inner end and infinity on the outer end. -/
theorem actual_exterior_log_arc_ends_order {g h:ℝ→ℂ}
    (hg:Continuous g)(hh:Continuous h)
    (hPosg:∀s,0 < (g s).re)(hPosh:∀s,0 < (h s).re)
    (hDis:Dis g h)
    (hgB:Tendsto (fun s=>(g s).re) atBot (𝓝 0))
    (hhB:Tendsto (fun s=>(h s).re) atBot (𝓝 0))
    (hgR:Tendsto (fun s=>(g s).re) atTop atTop)
    (hhR:Tendsto (fun s=>(h s).re) atTop atTop)
    {a b c e:ℝ}
    (hg0:Tendsto (fun s=>(g s).im) atBot (𝓝 a))
    (hh0:Tendsto (fun s=>(h s).im) atBot (𝓝 b))
    (hg1:Tendsto (fun s=>(g s).im) atTop (𝓝 c))
    (hh1:Tendsto (fun s=>(h s).im) atTop (𝓝 e))
    (hce:c < e):a≤b:=by
  let G:=squeeze∘g
  let H:=squeeze∘h
  have hCont (f:ℝ→ℂ)(hf:Continuous f)(hP:∀s,0<(f s).re):Continuous (squeeze∘f):=by
    unfold squeeze Function.comp
    exact (continuous_ofReal.comp ((continuous_re.comp hf).log (fun s=>(hP s).ne'))).add
      ((continuous_ofReal.comp (continuous_im.comp hf)).mul continuous_const)
  have hBot (f:ℝ→ℂ)(hP:∀s,0<(f s).re)(hB:Tendsto (fun s=>(f s).re) atBot (𝓝 0)):
      Tendsto (fun s=>((squeeze∘f) s).re) atBot atBot:=by
    have h:=Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨hB,Eventually.of_forall hP⟩)
    simpa [squeeze,Function.comp_def] using h
  have hTop (f:ℝ→ℂ)(hR:Tendsto (fun s=>(f s).re) atTop atTop):
      Tendsto (fun s=>((squeeze∘f) s).re) atTop atTop:=by
    simpa [squeeze,Function.comp_def] using Real.tendsto_log_atTop.comp hR
  have hD:Dis G H:=fun s t he=>hDis s t (squeeze_inj (hPosg s) (hPosh t) he)
  apply actual_proper_arc_ends_order ⟨hCont g hg hPosg,hBot g hPosg hgB⟩
    ⟨hCont h hh hPosh,hBot h hPosh hhB⟩ hD (hTop g hgR) (hTop h hhR)
  · simpa [G,squeeze,Function.comp_def] using hg0
  · simpa [H,squeeze,Function.comp_def] using hh0
  · simpa [G,squeeze,Function.comp_def] using hg1
  · simpa [H,squeeze,Function.comp_def] using hh1
  · exact hce

end GeneralMultibrot.ActualAKLSExteriorArcOrder

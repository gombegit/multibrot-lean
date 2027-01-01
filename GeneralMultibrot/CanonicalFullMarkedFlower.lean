/-
Private general-degree Multibrot. A genuinely chosen fully marked
canonical flower rectangle with both full forward and inverse ideal
limits. This strengthens the ordinary radial-only Rec path API and
provides exact within-rectangle compact-end approach for all physical
vertical leaf labels. No Julia boundary extension is used.
-/
module
public import GeneralMultibrot.CanonicalBoundaryQUFull
public import GeneralMultibrot.CanonicalTrimmedSideIncidence

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Real ENNReal
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalQuadIntegral
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
set_option maxHeartbeats 1800000

structure FullMarkedFlower {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(a:Arc P h) where
  M:MarkedFlower H a
  lowForward:∀x∈Ioo 0 M.R.W,∃u:ℝ,Tendsto M.R.Φ (𝓝[Bx M.R.W] (x:ℂ)) (𝓝 (u:ℂ))
  highForward:∀x∈Ioo 0 M.R.W,∃u∈a.J,Tendsto M.R.Φ (𝓝[Bx M.R.W] ((x:ℂ)+I)) (𝓝 ((u:ℂ)+h a.e*I))

/-- Genuine full forward marked quadrilateral, retaining the exact
real endpoint maps and central one-turn incidence. -/
theorem exists_full_marked_flower {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(a:Arc P h):Nonempty (FullMarkedFlower H a):=by
  obtain ⟨lo,hi,hlt,hJ⟩:=H.Jv_Ioo a.L a.N
  obtain ⟨W,Φ,Ψ,p,q,Bfull⟩:=boundary_quadMap_full (h a.e) lo hi (H.pos _) hlt
  let B:=Bfull.base
  let R:Rec a:=⟨lo,hi,W,Φ,Ψ,hlt,hJ,B.quad⟩
  obtain ⟨r,rc,ra,rm,rl⟩:=actual_far_boundary H a
  have rm':MapsTo r univ (Ioo lo hi):=fun x hx=>hJ ▸ rm hx
  let u:ℝ→ℝ:=q∘r
  have uA:StrictAnti u:=fun x y hxy=>B.q_mono (rm' (mem_univ _)) (rm' (mem_univ _)) (ra hxy)
  have uL:∀x:ℝ,Tendsto (fun z=>R.Ψ (a.T' z)) (𝓝[S (h a.f)] (x:ℂ)) (𝓝 ((u x:ℂ)+I)):=
    fun x=>(B.q_limit _ (rm' (mem_univ x))).comp (rl x)
  have hLT:∀x y:ℝ,p x∈Ioo 1 (R.W-1)→p y∈Ioo 1 (R.W-1)→|x-y|<1:=by
    apply trimmed_endpoint_diam H R a.e (Q:=id) (mapsTo_id _) (injOn_id _) (fun _ _=>rfl)
      (τ:=0) (Or.inl B.p_mono.monotone)
    simpa using B.p_limit
  have hUT:∀x y:ℝ,u x∈Ioo 1 (R.W-1)→u y∈Ioo 1 (R.W-1)→|x-y|<1:=
    trimmed_endpoint_diam H R a.f a.L.m'
      (fun z hz w hw he=>by rw [←a.L.r _ hz,←a.L.r _ hw,he])
      (a.L.symm.c) (τ:=1) (Or.inr uA.antitone) (by simpa using uL)
  let M:MarkedFlower H a:=⟨R,p,u,B.p_mono,uA,B.p_cont,B.q_cont.comp rc,B.p_maps,B.q_maps.comp rm',B.p_limit,uL,hLT,hUT⟩
  refine ⟨⟨M,Bfull.lowForward,?_⟩⟩
  intro x hx
  obtain ⟨v,hv,hvl⟩:=Bfull.highForward x hx
  exact ⟨v,by change v∈Jv (h a.e) (h a.f) a.T;rw [hJ];exact hv,hvl⟩

/-- Within the actual full rectangle, the physical projection
approaches the designated compact low end along EVERY approach to an
interior bottom ideal coordinate, not only the chosen vertical leaf. -/
theorem full_marked_physical_low {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{a:Arc P h}(D:FullMarkedFlower H a){x:ℝ}(hx:x∈Ioo 0 D.M.R.W)
    {O:Set ℂ}(hO:O∈N a.e):
    (P a.e∘D.M.R.Φ) ⁻¹'O∈𝓝[Bx D.M.R.W] (x:ℂ):=by
  obtain ⟨u,hu⟩:=D.lowForward x hx
  obtain ⟨ε,hε,hLow⟩:=(H.af a.e).low O hO
  have hIm:Tendsto (fun z=>(D.M.R.Φ z).im) (𝓝[Bx D.M.R.W] (x:ℂ)) (𝓝 0):=by
    simpa [Function.comp_def] using continuous_im.continuousAt.tendsto.comp hu
  filter_upwards [self_mem_nhdsWithin,hIm.eventually_lt_const hε] with z hz hzi
  exact hLow _ (D.M.R.q.m hz) hzi

/-- Actual width-one trimmed physical rectangle inherits the complete
within-chart compact-end approach. This is the precise hPoint used
in ActualRectangleEndCoherence and ActualFineRectangleEndCount. -/
theorem full_marked_trimmed_physical_low {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{a:Arc P h}(D:FullMarkedFlower H a)
    {x:ℝ}(hx:x∈Ioo 0 (max 0 (D.M.R.W-2))) {O:Set ℂ}(hO:O∈N a.e):
    (fun z=>P a.e (D.M.R.Φ (z+1))) ⁻¹'O∈𝓝[Bx (max 0 (D.M.R.W-2))] (x:ℂ):=by
  let X:=max 0 (D.M.R.W-2)
  have hp:0<D.M.R.W-2:=by by_contra hn;exact (not_lt.mpr hx.1.le) ((max_eq_left (not_lt.mp hn)) ▸ hx.2)
  have hX:X=D.M.R.W-2:=max_eq_right hp.le
  have hMap:MapsTo (fun z:ℂ=>z+1) (Bx X) (Bx D.M.R.W):=by
    intro z hz
    change (z+1).re∈Ioo 0 D.M.R.W∧(z+1).im∈Ioo 0 1
    have hr:=hz.1.2;rw [hX] at hr
    refine ⟨⟨by simp;linarith [hz.1.1],by simp;linarith [hr]⟩,by simpa using hz.2⟩
  have hx1:x+1∈Ioo 0 D.M.R.W:=by
    have h:=hx.2;change x<X at h;rw [hX] at h
    exact ⟨by linarith [hx.1],by linarith⟩
  have hT:Tendsto (fun z:ℂ=>z+1) (𝓝[Bx X] (x:ℂ)) (𝓝[Bx D.M.R.W] ((x+1:ℝ):ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,by filter_upwards [self_mem_nhdsWithin] with z hz using hMap hz⟩
    have hc:Continuous (fun z:ℂ=>z+1):=continuous_id.add continuous_const
    simpa only [ofReal_add,ofReal_one] using hc.continuousAt (x:=(x:ℂ)).tendsto.mono_left nhdsWithin_le_nhds
  exact hT (full_marked_physical_low D hx1 hO)


/-- The full upper ideal approach lands in the true marked far end,
using its actual cover transition and exact outer strip boundary. -/
theorem full_marked_physical_high {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{a:Arc P h}(D:FullMarkedFlower H a){x:ℝ}(hx:x∈Ioo 0 D.M.R.W)
    {O:Set ℂ}(hO:O∈N a.f):
    (P a.e∘D.M.R.Φ) ⁻¹'O∈𝓝[Bx D.M.R.W] ((x:ℂ)+I):=by
  obtain ⟨u,hu,huL⟩:=D.highForward x hx
  obtain ⟨_,_,_,_,C⟩:=H.cf a.L a.N
  obtain ⟨v,hv⟩:=C.lim_up a.L.m hu
  have hL:Tendsto D.M.R.Φ (𝓝[Bx D.M.R.W] ((x:ℂ)+I)) (𝓝[S (h a.e)] ((u:ℂ)+h a.e*I)):=
    tendsto_nhdsWithin_iff.mpr ⟨huL,by filter_upwards [self_mem_nhdsWithin] with z hz using D.M.R.q.m hz⟩
  have hT:Tendsto (a.T∘D.M.R.Φ) (𝓝[Bx D.M.R.W] ((x:ℂ)+I)) (𝓝 (v:ℂ)):=hv.comp hL
  have hIm:Tendsto (fun z=>(a.T (D.M.R.Φ z)).im) (𝓝[Bx D.M.R.W] ((x:ℂ)+I)) (𝓝 0):=by
    simpa [Function.comp_def] using continuous_im.continuousAt.tendsto.comp hT
  obtain ⟨ε,hε,hLow⟩:=(H.af a.f).low O hO
  filter_upwards [self_mem_nhdsWithin,hIm.eventually_lt_const hε] with z hz hzi
  change P a.e (D.M.R.Φ z)∈O
  rw [←a.L.c _ (D.M.R.q.m hz)]
  exact hLow _ (a.L.m (D.M.R.q.m hz)) hzi

/-- Whole within-trim far-end approach under the actual marked chart. -/
theorem full_marked_trimmed_physical_high {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{a:Arc P h}(D:FullMarkedFlower H a)
    {x:ℝ}(hx:x∈Ioo 0 (max 0 (D.M.R.W-2))) {O:Set ℂ}(hO:O∈N a.f):
    (fun z=>P a.e (D.M.R.Φ (z+1))) ⁻¹'O∈𝓝[Bx (max 0 (D.M.R.W-2))] ((x:ℂ)+I):=by
  let X:=max 0 (D.M.R.W-2)
  have hp:0<D.M.R.W-2:=by by_contra hn;exact (not_lt.mpr hx.1.le) ((max_eq_left (not_lt.mp hn)) ▸ hx.2)
  have hX:X=D.M.R.W-2:=max_eq_right hp.le
  have hMap:MapsTo (fun z:ℂ=>z+1) (Bx X) (Bx D.M.R.W):=by
    intro z hz
    change (z+1).re∈Ioo 0 D.M.R.W∧(z+1).im∈Ioo 0 1
    have hr:=hz.1.2;rw [hX] at hr
    refine ⟨⟨by simp;linarith [hz.1.1],by simp;linarith [hr]⟩,by simpa using hz.2⟩
  have hx1:x+1∈Ioo 0 D.M.R.W:=by
    have h:=hx.2;change x<X at h;rw [hX] at h
    exact ⟨by linarith [hx.1],by linarith⟩
  have hT:Tendsto (fun z:ℂ=>z+1) (𝓝[Bx X] ((x:ℂ)+I)) (𝓝[Bx D.M.R.W] (((x+1:ℝ):ℂ)+I)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,by filter_upwards [self_mem_nhdsWithin] with z hz using hMap hz⟩
    have hc:Continuous (fun z:ℂ=>z+1):=continuous_id.add continuous_const
    have e:((x:ℂ)+I)+1=((x+1:ℝ):ℂ)+I:=by push_cast;ring
    simpa only [e] using hc.continuousAt (x:=((x:ℂ)+I)).tendsto.mono_left nhdsWithin_le_nhds
  exact hT (full_marked_physical_high D hx1 hO)

end GeneralMultibrot.CanonicalIdeal

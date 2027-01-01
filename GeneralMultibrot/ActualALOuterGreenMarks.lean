/- Every real lower mark of the actual chosen outer universal
cover has its genuine physical Green-cap landing, and every
real physical cap angle occurs. No boundary local connectivity
or arbitrary identification of phase is used.
Recovered source awaiting fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALOuterGreenReflection
public import GeneralMultibrot.CanonicalPeripheralInverseEnd
public import GeneralMultibrot.ActualRayStripPullback

@[expose] public section
open Set Filter Topology Complex Function
open scoped Real
open GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot GeneralMultibrot.ExteriorCovering
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 1800000

theorem actual_AL_outer_mark_physical_limit {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {H:ℝ}(hH:0<H){P:ℂ→ℂ}{h:ℝ}(A:OuterGreenMark hd c H P h)(x:ℝ):
    Tendsto P (𝓝[S h] (x:ℂ)) (𝓝 (physicalStrip hd c (H,A.b x))) :=by
  let f:ℂ→ℂ:=fun z=>exp ((H:ℂ)+2*π*I*A.G z)
  let χ:=globalChi d hd c
  have hfc:Continuous f:=continuous_exp.comp (continuous_const.add (continuous_const.mul A.Gc))
  have hfx:f (x:ℂ)=stripExp (H,A.b x):=by dsimp[f,stripExp,stripComplex];rw [A.ax];congr 1;apply Complex.ext <;> simp <;> ring
  have hχ:ContinuousAt χ (f (x:ℂ)):=by
    have hC:ContinuousOn χ {w:ℂ|Real.exp (greenPotential d c 0)<‖w‖}:=
      (globalChart d hd).chi_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hw=>hw)
    refine hC.continuousAt ((isOpen_lt continuous_const continuous_norm).mem_nhds ?_)
    change Real.exp (greenPotential d c 0)<‖f (x:ℂ)‖
    rw [hfx,greenPotential_zero_of_mem hd hc,stripExp_norm,Real.exp_lt_exp]
    exact hH
  have hLim:Tendsto (χ∘f) (𝓝[S h] (x:ℂ)) (𝓝 (physicalStrip hd c (H,A.b x))):=by
    rw [physicalStrip,←hfx]
    exact hχ.tendsto.comp (hfc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  refine hLim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,(continuous_im.continuousAt.tendsto.eventually (gt_mem_nhds
    (show (x:ℂ).im<A.ρ by simpa using A.pos))).filter_mono (show 𝓝[S h] (x:ℂ)≤𝓝 (x:ℂ) from nhdsWithin_le_nhds)]
    with z hz hzi
  have hz':z∈S A.ρ:=⟨hz.1,hzi⟩
  change χ (exp ((H:ℂ)+2*π*I*A.G z))=P z
  rw [A.Eq hz']
  exact (A.phys z hz').symm

theorem actual_AL_outer_mark_radial_landing {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {H:ℝ}(hH:0<H){P:ℂ→ℂ}{h:ℝ}(A:OuterGreenMark hd c H P h)(x:ℝ):
    Tendsto (fun t:ℝ=>P ((x:ℂ)+t*I)) (𝓝[>] (0:ℝ)) (𝓝 (physicalStrip hd c (H,A.b x))):=by
  have hpos:0<h:=A.pos.trans A.lt
  have ht:Tendsto (fun t:ℝ=>(x:ℂ)+t*I) (𝓝[>] (0:ℝ)) (𝓝[S h] (x:ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((by fun_prop:Continuous (fun t:ℝ=>(x:ℂ)+t*I)).tendsto 0).mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsGT hpos] with t ht
      simpa [S] using ht
  exact (actual_AL_outer_mark_physical_limit hd hc hH A x).comp ht

theorem actual_AL_outer_physical_cap_mark {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {H:ℝ}(hH:0<H){P:ℂ→ℂ}{h:ℝ}(A:OuterGreenMark hd c H P h)
    {z:ℂ}(hz:greenPotential d c z=H):
    ∃x:ℝ,physicalStrip hd c (H,A.b x)=z∧
      Tendsto P (𝓝[S h] (x:ℂ)) (𝓝 z):=by
  have hpos:0<greenPotential d c z:=hz.symm ▸ hH
  obtain ⟨⟨s,θ⟩,hs,hsG,hsz⟩:=physicalStrip_onto hd hc hpos
  have he:s=H:=hsG.trans hz
  subst s
  obtain ⟨x,hx⟩:=actual_periodic_real_cover_surjective A.ep A.bc A.bp θ
  have hp:physicalStrip hd c (H,A.b x)=z:=hx.symm ▸ hsz
  exact ⟨x,hp,hp ▸ actual_AL_outer_mark_physical_limit hd hc hH A x⟩

end GeneralMultibrot.ActualALMeasuredSelection

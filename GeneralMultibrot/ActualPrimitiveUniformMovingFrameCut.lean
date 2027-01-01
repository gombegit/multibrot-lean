/- Uniform target-chart cutoff for actual moving mated frames.
No smooth motion of the Riemann coordinates is assumed: normalized
QC compactness gives a strict limiting Green sublevel, and Montel
on its compact subsets prevents target disk coordinates on the
inner source from tending to the unit circle. -/
module
public import GeneralMultibrot.CompactFilter
public import GeneralMultibrot.ActualPrimitiveMovingAnchorsQCUltrafilter
public import GeneralMultibrot.ActualPrimitiveMatedTanProperFrame
public import GeneralMultibrot.RayNormalFamily
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveMovingAnchorsQCUltrafilter
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.PolynomialCovering (criticalIter_zero)
namespace GeneralMultibrot.ActualPrimitiveUniformMovingFrameCut
set_option autoImplicit false
set_option maxHeartbeats 350000

theorem actual_uniform_moving_mated_frame_cut {d:ℕ}(hd:2≤d)
    {X:Set ℂ}{q:ℕ→Tan d X}(L:∀j,Frame d (fn (q j)))
    {y:ℕ→ℂ}{y₀:ℂ}(hy:∀j,y j∈multibrotSet d)(hyLim:Tendsto y atTop (𝓝 y₀))
    (hy₀:y₀≠0)(hyN:∀j,y j≠0)
    {x:ℕ→ℂ}{x₀:ℂ}(hx:∀j,x j≠0)(hxLim:Tendsto x atTop (𝓝 x₀))(hx₀:x₀≠0)
    (hxQ:∀j,fn (q j) 0=x j)
    {H:ℕ→ℂ≃ₜℂ}{Δ:ℝ}(hH:∀j,IsQCGeometric (H j) Δ)
    (hH0:∀j,H j 0=0)(hMark:∀j,H j (x j)=y j)
    {r:ℝ}(hr:0<r)
    (hU:∀j,(L j).U={z:ℂ|greenPotential d (y j) (H j z)<r})
    (hV:∀j,(L j).V={z:ℂ|greenPotential d (y j) (H j z)<(d:ℝ)*r})
    {C:Set ℂ}(hC:IsCompact C)(hCU:∀j,closure (L j).U⊆C):
    ∃ρ:ℝ,0≤ρ∧ρ<1∧∀ᶠ j in atTop,∀z∈closure (L j).U,‖(L j).target.ψ z‖≤ρ:=by
  by_contra! hBad
  have hBadN(n:ℕ):∃j≥n,∃z∈closure (L j).U,1-1/((n:ℝ)+1)<‖(L j).target.ψ z‖:=by
    let ρ:ℝ:=1-1/((n:ℝ)+1)
    have hρ:0≤ρ:=sub_nonneg.2 ((div_le_one (by positivity)).2 (by linarith only [Nat.cast_nonneg (α:=ℝ) n]))
    have hρ1:ρ<1:=sub_lt_self _ (by positivity)
    have hf:=hBad ρ hρ hρ1
    obtain ⟨j,hj,hjn⟩:=(hf.and_eventually (eventually_ge_atTop n)).exists
    exact ⟨j,hjn,hj⟩
  choose j hj z hz hNorm using hBadN
  have hjLim:Tendsto j atTop atTop:=tendsto_atTop_mono hj tendsto_id
  obtain ⟨l,hl⟩:=Filter.exists_ultrafilter_le (atTop:Filter ℕ)
  have hyL:Tendsto (y∘j) l (𝓝 y₀):=(hyLim.comp hjLim).mono_left hl
  have hxL:Tendsto (x∘j) l (𝓝 x₀):=(hxLim.comp hjLim).mono_left hl
  obtain ⟨H₀,hH₀,hH₀0,hHMark,hHJ,hHInv⟩:=actual_moving_anchors_QC_ultrafilter l
    (fun n=>hH (j n)) (fun n=>hH0 (j n)) (x∘j) (y∘j)
    (fun n=>hx (j n)) (fun n=>hyN (j n)) (fun n=>hMark (j n)) hx₀ hy₀ hxL hyL
  obtain ⟨z₀,hz₀,hzL⟩:=hC.ultrafilter_le_nhds (l.map z)
    (le_principal_iff.2 (mem_map.2 (Eventually.of_forall fun n=>hCU _ (hz n))))
  have hYM:y₀∈multibrotSet d:=(isClosed_multibrotSet d).mem_of_tendsto hyL (Eventually.of_forall fun n=>hy (j n))
  have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hrd:r<(d:ℝ)*r:=by nlinarith
  let s:ℝ:=(r+(d:ℝ)*r)/2
  have hrs:r<s:=by dsimp[s];linarith
  have hsd:s<(d:ℝ)*r:=by dsimp[s];linarith
  have hs:0<s:=hr.trans hrs
  let W:Set ℂ:={z:ℂ|greenPotential d y₀ (H₀ z)<s}
  obtain ⟨hW,hWs,hWb,hWc,hWcl,hWzero⟩:=GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice.actual_mated_open_cap hd hYM H₀.symm hs
  have hLimit(z':ℂ):Tendsto (fun v:ℕ × ℂ=>greenPotential d (y (j v.1)) (H (j v.1) v.2))
      (l×ˢ𝓝 z') (𝓝 (greenPotential d y₀ (H₀ z'))):=by
    have hf:Tendsto (@Prod.fst ℕ ℂ) ((l:Filter ℕ)×ˢ𝓝 z') l:=tendsto_fst
    have hp:=(hyL.comp hf).prodMk_nhds (hHJ z')
    have hg:=((continuous_greenPotential d hd).tendsto (y₀,H₀ z')).comp hp
    exact hg
  have hZGreen:greenPotential d y₀ (H₀ z₀)≤r:=by
    have hzT:Tendsto z l (𝓝 z₀):=hzL
    have hT:=(hLimit z₀).comp (tendsto_id.prodMk hzT)
    apply le_of_tendsto' hT
    intro n
    have hCl:closure (L (j n)).U⊆{z:ℂ|greenPotential d (y (j n)) (H (j n) z)≤r}:=by
      rw[hU]
      have hc : Continuous (fun v : ℂ => greenPotential d (y (j n)) (H (j n) v)) := by
        have cc : Continuous (fun _ : ℂ => y (j n)) := continuous_const
        have pair := cc.prodMk (H (j n)).continuous
        have lim := (continuous_greenPotential d hd).comp pair
        exact lim
      exact closure_minimal (by intro v hv;exact (show greenPotential d (y (j n)) (H (j n) v)<r from hv).le) (isClosed_le hc continuous_const)
    exact hCl (hz n)
  have hzW:z₀∈W:=hZGreen.trans_lt hrs
  have hxW:x₀∈W:=by
    change greenPotential d y₀ (H₀ x₀)<s
    rw[hHMark,greenPotential_zero_of_mem_filled hd
      (by
        rw[mem_filledJuliaSet_iff_green hd]
        nth_rw 2 [←criticalIter_zero (by omega:d>0) y₀]
        rw[greenPotential_step d hd,greenPotential_zero_of_mem hd hYM,mul_zero])]
    exact hs
  have hWroom(D:Set ℂ)(hD:IsCompact D)(hDW:D⊆W):∀ᶠ n in l,D⊆(L (j n)).V:=by
    change ∀ᶠ n in l,∀z∈D,z∈(L (j n)).V
    apply GeneralMultibrot.eventually_forall_on_compact hD
    intro v hv
    have hE:∀ᶠ u:ℕ × ℂ in l×ˢ𝓝 v,greenPotential d (y (j u.1)) (H (j u.1) u.2)<(d:ℝ)*r:=
      (hLimit v).eventually (Iio_mem_nhds ((hDW hv).trans hsd))
    exact hE.mono (fun u hu=>by rw[hV];exact hu)
  let f(n:ℕ):ℂ→ℂ:=(L (j n)).target.ψ
  obtain ⟨g,hg,hConv⟩:=GeneralMultibrot.RayNormalFamily.montel (𝒰:=l) (F:=f) hW (by
    intro v hv
    obtain ⟨δ,hδ,hSub⟩:=Metric.isOpen_iff.1 hW v hv
    let t:=δ/2
    have ht:0<t:=half_pos hδ
    have hFit:=hWroom (closedBall v t) (isCompact_closedBall _ _)
      ((closedBall_subset_ball (by dsimp[t];linarith)).trans hSub)
    refine ⟨t,ht,1,?_⟩
    filter_upwards[hFit] with n hn
    have hb':ball v t⊆(L (j n)).V:=ball_subset_closedBall.trans hn
    exact ⟨(L (j n)).target.ψd.mono hb',
      fun w hw=>(mem_ball_zero_iff.1 ((L (j n)).target.ψb.mapsTo (hb' hw))).le⟩)
  have hgB(v:ℂ)(hv:v∈W):‖g v‖≤1:=by
    have hNear:=hWroom {v} isCompact_singleton (singleton_subset_iff.2 hv)
    exact le_of_tendsto (hConv.tendsto_at hv).norm
      (hNear.mono fun n hn=>(mem_ball_zero_iff.1 ((L (j n)).target.ψb.mapsTo (hn (mem_singleton v)))).le)
  have hxWithin:Tendsto (x∘j) l (𝓝[W] x₀):=
    tendsto_nhdsWithin_iff.2 ⟨hxL,hxL.eventually_mem (hW.mem_nhds hxW)⟩
  have hzWithin:Tendsto z l (𝓝[W] z₀):=
    tendsto_nhdsWithin_iff.2 ⟨hzL,(show Tendsto z l (𝓝 z₀) from hzL).eventually_mem (hW.mem_nhds hzW)⟩
  have hGX:=hConv.tendsto_comp (hg.continuousOn x₀ hxW) hxW hxWithin
  have hg0:g x₀=0:=tendsto_nhds_unique hGX
    (tendsto_const_nhds.congr fun n=>by dsimp[f];rw[←hxQ,(L (j n)).target.ψ0])
  have hGZ:=hConv.tendsto_comp (hg.continuousOn z₀ hzW) hzW hzWithin
  have hOne:Tendsto (fun n:ℕ=>1-1/((n:ℝ)+1)) l (𝓝 1):=by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hl)
  have hGLower:1≤‖g z₀‖:=le_of_tendsto_of_tendsto hOne hGZ.norm
    (Eventually.of_forall fun n=>(hNorm n).le)
  have hMax:IsMaxOn (norm∘g) W z₀:=fun v hv=>(hgB v hv).trans hGLower
  have hConst:=Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hWs.isPathConnected.isConnected.isPreconnected hW hg hzW hMax
  have he:g x₀=g z₀:=hConst hxW
  rw[←he,hg0,norm_zero] at hGLower
  norm_num at hGLower
end GeneralMultibrot.ActualPrimitiveUniformMovingFrameCut

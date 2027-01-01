/- Moving connected target models need only frontal lower
semicontinuity, not lower semicontinuity of filled interiors.
Two uniformly normalized global QC charts of the SAME moving core
have limits whose composition sends the whole limiting filled
set into the limiting target fill (full-hull argument). This
gives a uniform small physical cap across moving boundary mates. -/
module
public import GeneralMultibrot.ActualPrimitiveModelFrontierLowerLimit
public import GeneralMultibrot.ActualPrimitiveMovingAnchorsQCUltrafilter
public import GeneralMultibrot.ActualPrimitiveWeakGreenTrap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveModelFrontierLowerLimit
open GeneralMultibrot.ActualPrimitiveMovingAnchorsQCUltrafilter
open GeneralMultibrot.ActualPrimitiveWeakGreenTrap
open GeneralMultibrot.LittleCycleFullness (unbounded_compl_of_bounded)
namespace GeneralMultibrot.ActualPrimitiveMovingBaseCapUniformity
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem actual_same_moving_core_limit_full_inclusion {ι:Type*}(l:Ultrafilter ι)
    {d:ℕ}(hd:2≤d){a b:ι→ℂ}{a₀ b₀:ℂ}
    (ha:∀j,a j∈multibrotSet d)(hb:∀j,b j∈multibrotSet d)
    (haLim:Tendsto a l (𝓝 a₀))(hbLim:Tendsto b l (𝓝 b₀))
    {K:ι→Set ℂ}{H G:ι→ℂ≃ₜℂ}{H₀ G₀:ℂ≃ₜℂ}
    (hHMap:∀j,H j ''K j=filledJuliaSet d (a j))
    (hGMap:∀j,G j ''K j=filledJuliaSet d (b j))
    (hHInv:∀z:ℂ,Tendsto (fun u:ι × ℂ=>(H u.1).symm u.2) (l×ˢ𝓝 z) (𝓝 (H₀.symm z)))
    (hG:∀z:ℂ,Tendsto (fun u:ι × ℂ=>G u.1 u.2) (l×ˢ𝓝 z) (𝓝 (G₀ z))):
    G₀ ''(H₀.symm ''filledJuliaSet d a₀)⊆filledJuliaSet d b₀:=by
  let S(j:ι):ℂ≃ₜℂ:=(H j).symm.trans (G j)
  let S₀:ℂ≃ₜℂ:=H₀.symm.trans G₀
  have hJoint(z:ℂ):Tendsto (fun u:ι × ℂ=>S u.1 u.2) (l×ˢ𝓝 z) (𝓝 (S₀ z)):=
    (hG (H₀.symm z)).comp (tendsto_fst.prodMk (hHInv z))
  have hMap(j:ι):S j ''filledJuliaSet d (a j)=filledJuliaSet d (b j):=by
    rw[←hHMap j]
    change ((⇑(G j))∘(⇑(H j).symm)) '' ((H j) ''K j)=_
    simpa only[image_image,Function.comp_apply,(H j).symm_apply_apply] using hGMap j
  have hFront:∀z∈frontier (filledJuliaSet d a₀),S₀ z∈filledJuliaSet d b₀:=by
    intro z hz
    by_contra hOut
    have hPos:0<greenPotential d b₀ (S₀ z):=
      lt_of_le_of_ne (greenPotential_nonneg d hd b₀ _) (Ne.symm fun he=>hOut ((mem_filledJuliaSet_iff_green hd).2 he))
    have ht:=((continuous_greenPotential d hd).tendsto (b₀,S₀ z)).comp
      ((hbLim.comp tendsto_fst).prodMk_nhds (hJoint z))
    have hEv:∀ᶠ u : ι × ℂ in (l ×ˢ 𝓝 z),0<greenPotential d (b u.1) (S u.1 u.2):=
      ht.eventually (Ioi_mem_nhds hPos)
    obtain ⟨A,hA,B,hB,hAB⟩:=eventually_prod_iff.1 hEv
    obtain ⟨r,hr,hRB⟩:=Metric.mem_nhds_iff.1 hB
    have hNear:=actual_model_frontier_near_filled l hd ha haLim hz hr
    have hFalse:∀ᶠ j in (l:Filter ι),False:=by
      filter_upwards[hA,hNear] with j hj hn
      obtain ⟨w,hw,hwr⟩:=hn
      have hBad : 0 < greenPotential d (b j) (S j w) := hAB (x:=j) hj (y:=w) (hRB hwr)
      have hK:S j w∈filledJuliaSet d (b j):=hMap j ▸ mem_image_of_mem _ hw
      rw[greenPotential_zero_of_mem_filled hd hK] at hBad
      exact lt_irrefl _ hBad
    exact (inferInstance:NeBot (l:Filter ι)).ne (eventually_false_iff_eq_bot.1 hFalse)
  let K₀:=S₀ ''filledJuliaSet d a₀
  have hK₀:IsCompact K₀:=(isCompact_filledJuliaSet hd a₀).image S₀.continuous
  have hB₀:frontier K₀⊆filledJuliaSet d b₀:=by
    rw[show frontier K₀=S₀ ''frontier (filledJuliaSet d a₀) from (S₀.image_frontier _).symm]
    rintro _ ⟨z,hz,rfl⟩
    exact hFront z hz
  have hHull:K₀⊆TauCeti.filledHull (frontier K₀):=
    TauCeti.subset_filledHull_of_frontier_subset hK₀.isBounded (Subset.rfl)
  have hF:TauCeti.filledHull (filledJuliaSet d b₀)=filledJuliaSet d b₀:=
    TauCeti.filledHull_eq_self (filledJuliaSet_compl_connected hd b₀).isPreconnected
      (unbounded_compl_of_bounded (isCompact_filledJuliaSet hd b₀).isBounded)
  have hSub:K₀⊆filledJuliaSet d b₀:=hHull.trans ((TauCeti.filledHull_mono hB₀).trans hF.le)
  change G₀ ''(H₀.symm ''filledJuliaSet d a₀)⊆_
  rw[image_image]
  exact hSub

/-- Fix one compact physical Banach closure C. Base models approach
a nonzero boundary label, with uniform QC and nonzero physical
critical anchors. All possible competing limit charts have the
same core and equally nonzero model anchor norm (rotation orbit).
A positive physical Green threshold works simultaneously for all
large j and ALL these competing charts. -/
theorem actual_uniform_moving_base_multiplier_cap {d:ℕ}(hd:2≤d)
    {a:ℕ→ℂ}{a₀:ℂ}(ha:∀j,a j∈multibrotSet d)
    (haLim:Tendsto a atTop (𝓝 a₀))(ha₀:a₀≠0)(haN:∀j,a j≠0)
    {x:ℕ→ℂ}{x₀:ℂ}(hx:∀j,x j≠0)(hxLim:Tendsto x atTop (𝓝 x₀))(hx₀:x₀≠0)
    {K:ℕ→Set ℂ}{H:ℕ→ℂ≃ₜℂ}{D₁ D₂:ℝ}
    (hH:∀j,IsQCGeometric (H j) D₁)(hH0:∀j,H j 0=0)(hMark:∀j,H j (x j)=a j)
    (hMap:∀j,H j ''K j=filledJuliaSet d (a j))
    {C:Set ℂ}(hC:IsCompact C){ξ:ℝ}(hξ:0<ξ):
    ∃e>0,∀ᶠ j in atTop,∀b∈multibrotSet d,‖b‖=‖a j‖→
      ∀G:ℂ≃ₜℂ,IsQCGeometric G D₂→G 0=0→G (x j)=b→
        G ''K j=filledJuliaSet d b→∀z∈C,
        greenPotential d (a j) (H j z)≤e→ greenPotential d b (G z)<ξ:=by
  by_contra! hBad
  have hBadN(n:ℕ):∃j≥n,∃b∈multibrotSet d,‖b‖=‖a j‖∧
      ∃G:ℂ≃ₜℂ,IsQCGeometric G D₂∧G 0=0∧G (x j)=b∧
        G ''K j=filledJuliaSet d b∧∃z∈C,
          greenPotential d (a j) (H j z)≤1/((n:ℝ)+1)∧ξ≤greenPotential d b (G z):=by
    have hf:=hBad (1/((n:ℝ)+1)) (by positivity)
    obtain ⟨j,hj,hjB⟩:=(hf.and_eventually (eventually_ge_atTop n)).exists
    exact ⟨j,hjB,hj⟩
  choose j hj b hb hbn G hG hG0 hGM hGMap z hz hZG hBadG using hBadN
  have hjLim:Tendsto j atTop atTop:=tendsto_atTop_mono hj tendsto_id
  obtain ⟨l,hl⟩:=Filter.exists_ultrafilter_le (atTop:Filter ℕ)
  have haL:Tendsto (a∘j) l (𝓝 a₀):=(haLim.comp hjLim).mono_left hl
  have hxL:Tendsto (x∘j) l (𝓝 x₀):=(hxLim.comp hjLim).mono_left hl
  obtain ⟨b₀,hb₀,hbL'⟩:=(isCompact_multibrotSet_of_two_le hd).ultrafilter_le_nhds (l.map b)
    (le_principal_iff.2 (mem_map.2 (Eventually.of_forall hb)))
  have hbL : Tendsto b l (𝓝 b₀) := hbL'
  have hbNorm:‖b₀‖=‖a₀‖:=tendsto_nhds_unique hbL.norm
    (haL.norm.congr fun n=>(hbn n).symm)
  have hbN:b₀≠0:=norm_ne_zero_iff.1 (by rw[hbNorm];exact norm_ne_zero_iff.2 ha₀)
  have hbN'(n:ℕ):b n≠0:=norm_ne_zero_iff.1 (by rw[hbn n];exact norm_ne_zero_iff.2 (haN _))
  obtain ⟨H₀,hH₀,hH₀0,hHMark,hHJ,hHInv⟩:=actual_moving_anchors_QC_ultrafilter l
    (fun n=>hH (j n)) (fun n=>hH0 (j n)) (x∘j) (a∘j)
    (fun n=>hx (j n)) (fun n=>haN (j n)) (fun n=>hMark (j n)) hx₀ ha₀ hxL haL
  obtain ⟨G₀,hG₀,hG₀0,hGMark,hGJ,hGInv⟩:=actual_moving_anchors_QC_ultrafilter l
    hG hG0 (x∘j) b (fun n=>hx (j n)) hbN' hGM hx₀ hbN hxL hbL
  obtain ⟨z₀,hz₀,hzL⟩:=hC.ultrafilter_le_nhds (l.map z)
    (le_principal_iff.2 (mem_map.2 (Eventually.of_forall hz)))
  have hSrc:Tendsto (fun n=>H (j n) (z n)) l (𝓝 (H₀ z₀)):=
    (hHJ z₀).comp (tendsto_id.prodMk hzL)
  have hSrcG:=((continuous_greenPotential d hd).tendsto (a₀,H₀ z₀)).comp (haL.prodMk_nhds hSrc)
  have hSmall:Tendsto (fun n:ℕ=>1/((n:ℝ)+1)) l (𝓝 0):=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hl
  have hZero:greenPotential d a₀ (H₀ z₀)=0:=le_antisymm
    (le_of_tendsto_of_tendsto hSrcG hSmall (Eventually.of_forall hZG))
    (greenPotential_nonneg d hd a₀ _)
  have hCore:=actual_same_moving_core_limit_full_inclusion l hd
    (fun n=>ha (j n)) hb haL hbL (fun n=>hMap (j n)) hGMap hHInv hGJ
  have hIn:H₀ z₀∈filledJuliaSet d a₀:=(mem_filledJuliaSet_iff_green hd).2 hZero
  have hIm:G₀ z₀∈filledJuliaSet d b₀:=hCore
    (mem_image_of_mem _ ⟨H₀ z₀,hIn,H₀.symm_apply_apply z₀⟩)
  have hTar:Tendsto (fun n=>G n (z n)) l (𝓝 (G₀ z₀)):=
    (hGJ z₀).comp (tendsto_id.prodMk hzL)
  have hTarG:=((continuous_greenPotential d hd).tendsto (b₀,G₀ z₀)).comp (hbL.prodMk_nhds hTar)
  have hB:ξ≤greenPotential d b₀ (G₀ z₀):=ge_of_tendsto' hTarG hBadG
  rw[greenPotential_zero_of_mem_filled hd hIm] at hB
  exact (not_lt_of_ge hB) hξ
end GeneralMultibrot.ActualPrimitiveMovingBaseCapUniformity

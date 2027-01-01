/- The true regular target horizontal level has enough total
physical hyperbolic length. Every canonical source crossing has
a genuine intermediate physical preimage, and one of the exact
finite holomorphic sheet arcs covers it. The actual disk ball
width estimate therefore gives the uniform inverse-modulus bound.
-/
module
public import GeneralMultibrot.ActualDrachArcWidth
public import GeneralMultibrot.ActualDrachSmoothLiftArc
public import GeneralMultibrot.ActualDrachPhysicalSeparator
public import GeneralMultibrot.ActualDrachFiniteHeightSplit

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped ENNReal Real
namespace GeneralMultibrot.ActualDrachBandLengthLower
open GeneralMultibrot.ActualDrachArcWidth GeneralMultibrot.ActualDrachCoveringNumerics
open GeneralMultibrot.ActualDrachSmoothLiftArc GeneralMultibrot.ActualDiskArcBallCover
open GeneralMultibrot.ActualDrachPhysicalSeparator GeneralMultibrot.ActualDrachFiniteHeightSplit
open GeneralMultibrot.ActualFiniteStripBandLifts
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualAnalyticRingLevel
open GeneralMultibrot.ActualPhysicalAnnularWidth
open GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.UnboundedCuspTheory (lam)
set_option maxHeartbeats 3500000

/-- Genuinely marked canonical source columns have true physical
inner and outer end filters. -/
theorem actual_column_crossing {U A:Set ℂ}(hU:TauCeti.IsJordanDomain U)
    (hAA:closure A⊆U)(S₀:RingCoordinates U (closure A))(M:MarkedRingHeight S₀)
    (x:ℝ):
    let g:ℝ→ℂ:=fun t=>S₀.P ((x:ℂ)+((S₀.h*t:ℝ):ℂ)*I)
    ContinuousOn g (Ioo (0:ℝ) 1)∧
      Tendsto g (𝓝[>] (0:ℝ)) (𝓝ˢ (closure A))∧
      Tendsto g (𝓝[<] (1:ℝ)) (𝓝ˢ (frontier U)):=by
  let h:=S₀.h
  have hh:0<h:=S₀.chart.af.h_pos
  let w:ℝ→ℂ:=fun t=>(x:ℂ)+((h*t:ℝ):ℂ)*I
  let g:=S₀.P∘w
  have hw:MapsTo w (Ioo (0:ℝ) 1) (S h):=by
    intro t ht
    change 0<(w t).im∧(w t).im<h
    simp only [w,add_im,ofReal_im,mul_im,ofReal_re,I_re,I_im,mul_zero,mul_one,zero_mul,add_zero,zero_add]
    exact ⟨mul_pos hh ht.1,by nlinarith [mul_pos hh (sub_pos.mpr ht.2)]⟩
  have hg:ContinuousOn g (Ioo (0:ℝ) 1):=S₀.chart.af.diff.continuousOn.comp (by fun_prop) hw
  have hG:MapsTo g (Ioo (0:ℝ) 1) (U\closure A):=S₀.chart.af.maps.comp hw
  have hEq:∀t∈Ioo (0:ℝ) 1,M.u (g t)=t:=by
    intro t ht
    dsimp [g]
    rw [M.strip _ (hw ht)]
    simp [w,h,hh.ne']
  have hE0:∀ᶠt:ℝ in 𝓝[>] (0:ℝ),t∈Ioo (0:ℝ) 1:=Ioo_mem_nhdsGT one_pos
  have hE1:∀ᶠt:ℝ in 𝓝[<] (1:ℝ),t∈Ioo (0:ℝ) 1:=Ioo_mem_nhdsLT one_pos
  have hM0:Tendsto (M.u∘g) (𝓝[>] (0:ℝ)) (𝓝 0):=
    (tendsto_id.mono_left nhdsWithin_le_nhds).congr' (hE0.mono fun t ht=>(hEq t ht).symm)
  have hM1:Tendsto (M.u∘g) (𝓝[<] (1:ℝ)) (𝓝 1):=
    (tendsto_id.mono_left nhdsWithin_le_nhds).congr' (hE1.mono fun t ht=>(hEq t ht).symm)
  exact ⟨hg,
    (physical_inner_height_limit_iff hU.isOpen hU.isCompact_closure hAA M.cont M.low M.high M.middle
      (hE0.mono hG)).1 hM0,
    (physical_outer_height_limit_iff hU.isOpen hU.isCompact_closure hAA M.cont M.low M.high M.middle
      (hE1.mono hG)).1 hM1⟩

/-- True regular horizontal level length, after the verified actual
finite strip lift family. The degree bound enters only through
the smallness needed to absorb the additive number of lifted arcs. -/
theorem actual_regular_band_length_lower {U A' A B' B Y:Set ℂ}
    (hU:TauCeti.IsJordanDomain U)(hA':TauCeti.IsJordanDomain A')
    (hB':TauCeti.IsJordanDomain B')
    (hAA':closure A⊆A')(hA'U:closure A'⊆U)(hBB':closure B⊆B')
    (S₀:RingCoordinates U (closure A))(MS:MarkedRingHeight S₀)
    (T₀:RingCoordinates B' (closure B))(MT:MarkedRingHeight T₀)
    {F:ℂ→ℂ}(hF:Continuous F)(hMap':F '' A'=B')
    (hProp':∀K:Set ℂ,IsCompact K→K⊆B'→IsCompact (A'∩F⁻¹'K))
    (hMap:F '' A=B)
    {p q:ℝ}(hp:0≤p)(hq:q≤T₀.h)
    (hTY:MapsTo T₀.P (extendedBand p q) Y)
    {e D:ℕ}(hD:0<D)(heD:e≤D){φ:Fin e→ℂ→ℂ}
    (hφ:∀i,DifferentiableOn ℂ (φ i) (extendedBand p q))
    (hφM:∀i,MapsTo (φ i) (extendedBand p q) (A'∩F⁻¹'Y))
    (hφF:∀i,∀w∈extendedBand p q,F (φ i w)=T₀.P w)
    (hCover:(⋃i,φ i '' fundamentalBand p q)=(A'∩F⁻¹'Y)∩F⁻¹'(T₀.P '' fundamentalBand p q))
    {L:ℝ}(hL:0<L)(hψ:∀v:ℝ,‖deriv Real.smoothTransition v‖≤L)
    (hSmall:S₀.h<1/(2*widthConstant L*(D:ℝ))):
    ∀y∈Ioo p q,ENNReal.ofReal (lengthConstant L/S₀.h)≤
      ∑i:Fin e,∫⁻t in Ico (0:ℝ) 1,
        ENNReal.ofReal (lam U (φ i ((t:ℂ)+(y:ℂ)*I)))*‖deriv (φ i) ((t:ℂ)+(y:ℂ)*I)‖ₑ:=by
  intro y hy
  obtain ⟨a,ha⟩:=hU.nonempty
  obtain ⟨R⟩:=actual_disk_coordinates hU.isOpen hU.isSimplyConnected hU.isBounded ha
  let γ:Fin e→ℝ→ℂ:=fun i t=>R.ψ (φ i ((t:ℂ)+(y:ℂ)*I))
  have hG:∀i,SmoothDiskArc (γ i):=fun i=>(actual_horizontal_lift_arc hU.isOpen R hy (hφ i)
    (fun w hw=>hA'U (subset_closure (hφM i hw).1))).1
  have hLγ:∀i,ENNReal.ofReal (arcLength (γ i))=
      ∫⁻t in Ico (0:ℝ) 1,ENNReal.ofReal (lam U (φ i ((t:ℂ)+(y:ℂ)*I)))*
        ‖deriv (φ i) ((t:ℂ)+(y:ℂ)*I)‖ₑ:=fun i=>
    (actual_horizontal_lift_arc hU.isOpen R hy (hφ i) (fun w hw=>hA'U (subset_closure (hφM i hw).1))).2
  have hS:S₀.h>0:=S₀.chart.af.h_pos
  have hT:T₀.h>0:=T₀.chart.af.h_pos
  have hy0:0<y:=hp.trans_lt hy.1
  have hyT:y<T₀.h:=hy.2.trans_le hq
  have hA:closure A⊆U:=hAA'.trans (subset_closure.trans hA'U)
  have hMeet:∀x∈Ico (0:ℝ) 1,∃v∈Ioo (0:ℝ) S₀.h,∃i,∃t∈Icc (0:ℝ) 1,
      R.ψ (S₀.P ((x:ℂ)+(v:ℂ)*I))=γ i t:=by
    intro x hx
    let g:ℝ→ℂ:=fun t=>S₀.P ((x:ℂ)+((S₀.h*t:ℝ):ℂ)*I)
    have ⟨gc,g0,g1⟩:=actual_column_crossing hU hA S₀ MS x
    obtain ⟨t,ht,htA,htVal⟩:=actual_crossing_meets_level hU hA' hB' hAA' hA'U MT hF hMap' hProp' hMap
      gc g0 g1 (div_pos hy0 hT) ((div_lt_one hT).2 hyT)
    have hBand:F (g t)∈physicalBand MT p q:=by
      change T₀.h*MT.u (F (g t))∈Ioo p q
      change MT.u (F (g t))=y/T₀.h at htVal
      rw [htVal,mul_comm,div_mul_cancel₀ _ hT.ne']
      exact hy
    have hImg:F (g t)∈T₀.P '' fundamentalBand p q:=
      physicalBand_eq_image MT hp hq hBB' ▸ hBand
    have hY:F (g t)∈Y:=by obtain ⟨w,hw,he⟩:=hImg;rw [←he];exact hTY (fundamentalBand_sub p q hw)
    have hX:g t∈(A'∩F⁻¹'Y)∩F⁻¹'(T₀.P '' fundamentalBand p q):=⟨⟨htA,hY⟩,hImg⟩
    have hI:g t∈⋃i,φ i '' fundamentalBand p q:=hCover.symm ▸ hX
    -- Exact preimage sheet label is obtained from the physical union equality.
    obtain ⟨i,w,hw,hW⟩:=mem_iUnion.1 hI
    have hwR:=fundamentalBand_sub p q hw
    have hwS:=extendedBand_strip hp hq hwR
    have hEq:T₀.P w=F (g t):=by rw [←hφF i w hwR,hW]
    have hIm:w.im=y:=by
      have H:=MT.strip w hwS
      rw [hEq,htVal] at H
      have HH:=congrArg (fun v:ℝ=>v*T₀.h) H
      simpa only [div_mul_cancel₀ _ hT.ne'] using HH.symm
    have hwRe:w.re∈Icc (0:ℝ) 1:=Ico_subset_Icc_self hw.1
    refine ⟨S₀.h*t,⟨mul_pos hS ht.1,by nlinarith [mul_pos hS (sub_pos.mpr ht.2)]⟩,i,w.re,hwRe,?_⟩
    change R.ψ (g t)=R.ψ (φ i ((w.re:ℂ)+(y:ℂ)*I))
    rw [←hIm,Complex.re_add_im,hW]
  have hWidth:=actual_arc_separator_width hU ha R S₀ MS hG hL hψ hMeet
  have hLen:=lower_level_length hL hS hD heD hSmall hWidth
  have H:=ENNReal.ofReal_le_ofReal hLen
  rw [ENNReal.ofReal_sum_of_nonneg (fun i hi=>arcLength_nonneg (γ i))] at H
  simpa only [hLγ] using H

end GeneralMultibrot.ActualDrachBandLengthLower

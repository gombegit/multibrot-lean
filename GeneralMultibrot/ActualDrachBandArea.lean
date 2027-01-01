/- Integrated actual Drach lower bound on the physical hyperbolic
area of the preimage of the lower half target collar. The only
removed heights are the images of finitely many true critical
values; on each remaining interval use actual finite sheet lifts,
the genuine separator length lower bound, and exact Fubini.
-/
module
public import GeneralMultibrot.ActualDrachBandLengthLower
public import GeneralMultibrot.ActualDynamicalPunctureArea
public import GeneralMultibrot.ActualStripBandLengthArea

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped ENNReal Real
namespace GeneralMultibrot.ActualDrachBandArea
open GeneralMultibrot
open GeneralMultibrot.ActualDrachBandLengthLower GeneralMultibrot.ActualDrachCoveringNumerics
open GeneralMultibrot.ActualDrachFiniteHeightSplit
open GeneralMultibrot.ActualFiniteStripBandLifts GeneralMultibrot.ActualStripBandLengthArea
open GeneralMultibrot.ActualDynamicalPunctureArea GeneralMultibrot.ActualHyperbolicCoverArea
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualAnalyticRingLevel
open GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.UnboundedCuspTheory (lam lam_nonneg Cov)
set_option maxHeartbeats 5000000

/-- The full actual lower-half collar preimage area estimate for
a proper polynomial iterate, with true finite branch-value count.
No estimate for arbitrary symbolic rectangles is assumed. -/
theorem actual_drach_lower_half_area {d n D D₀:ℕ}(hd:2≤d)(c:ℂ)(hD:0<D)(hD₀:D₀≤D)
    {U A' A B' B:Set ℂ}
    (hU:TauCeti.IsJordanDomain U)(hA':TauCeti.IsJordanDomain A')
    (hB':TauCeti.IsJordanDomain B')
    (hAA':closure A⊆A')(hA'U:closure A'⊆U)(hBB':closure B⊆B')
    (S₀:RingCoordinates U (closure A))(MS:MarkedRingHeight S₀)
    (T₀:RingCoordinates B' (closure B))(MT:MarkedRingHeight T₀)
    (hMap':((criticalIter d c)^[n]) '' A'=B')
    (hProp':∀K:Set ℂ,IsCompact K→K⊆B'→IsCompact (A'∩((criticalIter d c)^[n])⁻¹'K))
    (hMap:((criticalIter d c)^[n]) '' A=B)
    (Q:Finset ℂ)(hQ:∀z∈A',deriv ((criticalIter d c)^[n]) z=0→(criticalIter d c)^[n] z∈Q)
    (hFib:∀w∈B',Nonempty ({z:ℂ//z∈A'∧(criticalIter d c)^[n] z=w}↪Fin D₀))
    {L:ℝ}(hL:0<L)(hψ:∀v:ℝ,‖deriv Real.smoothTransition v‖≤L)
    (hSmall:S₀.h<1/(2*widthConstant L*(D:ℝ))):
    (ENNReal.ofReal (lengthConstant L/S₀.h))^2*ENNReal.ofReal (T₀.h/2)≤
      (D₀:ℝ≥0∞)*(∫⁻z in A'∩((criticalIter d c)^[n])⁻¹'(physicalBand MT 0 (T₀.h/2)),
        ENNReal.ofReal (lam U z^2)):=by
  classical
  let F:=(criticalIter d c)^[n]
  have hFC:Continuous F:=(LittleCycleDynamics.iterate_holo d c n).continuous
  let Y:=B'\(Q:Set ℂ)
  let X:=A'∩F⁻¹'Y
  let C:=actual_proper_iterate_regular_cover hd c hA'.isOpen hB'.isOpen hProp' Q hQ
  have hC:Cov F X Y:=C
  let H:ℝ→ℝ→ℝ≥0∞:=fun p q=>∫⁻z in A'∩F⁻¹'(physicalBand MT p q),ENNReal.ofReal (lam U z^2)
  let Qh:Finset ℝ:=Q.image (fun w=>T₀.h*MT.u w)
  let l:=ENNReal.ofReal (lengthConstant L/S₀.h)
  have hT:0<T₀.h:=T₀.chart.af.h_pos
  let ρ:ℂ→ℝ≥0∞:=U.indicator (fun w=>ENNReal.ofReal (lam U w))
  have hρ:Measurable ρ:=by
    have hA:ContinuousOn (fun w=>ENNReal.ofReal (lam U w)) U:=
      ENNReal.continuous_ofReal.comp_continuousOn (actual_lam_continuousOn hU.isOpen hU.isBounded hU.isConnected)
    have he:ρ=U.piecewise (fun w=>ENNReal.ofReal (lam U w)) (fun _=>0):=by funext w;by_cases hw:w∈U <;> simp [ρ,hw]
    rw [he]
    exact hA.measurable_piecewise continuousOn_const hU.isOpen.measurableSet
  have hρU(w:ℂ)(hw:w∈U):ρ w=ENNReal.ofReal (lam U w):=by simp [ρ,hw]
  have hFibX:∀w∈Y,Nonempty ({z:ℂ//z∈X∧F z=w}↪Fin D₀):=by
    intro w hw
    obtain ⟨e⟩:=hFib w hw.1
    let j:{z:ℂ//z∈X∧F z=w}↪{z:ℂ//z∈A'∧F z=w}:=
      ⟨fun z=>⟨z,z.2.1.1,z.2.2⟩,fun x y he=>Subtype.ext (congrArg (fun a:{z:ℂ//z∈A'∧F z=w}=>a.val) he)⟩
    exact ⟨j.trans e⟩
  have hClean:∀p q:ℝ,0≤p→p<q→q≤T₀.h/2→Disjoint (Ioo p q) (Qh:Set ℝ)→
      l^2*ENNReal.ofReal (q-p)≤(D₀:ℝ≥0∞)*H p q:=by
    intro p q hp hpq hq hDis
    have hqT:q≤T₀.h:=hq.trans (by linarith)
    have hTY:MapsTo T₀.P (extendedBand p q) Y:=by
      intro w hw
      have hwS:=extendedBand_strip hp hqT hw
      refine ⟨(T₀.chart.af.maps hwS).1,?_⟩
      intro hn
      have hMem:T₀.h*MT.u (T₀.P w)∈(Qh:Set ℝ):=Finset.mem_image.2 ⟨T₀.P w,hn,rfl⟩
      rw [MT.strip w hwS,mul_comm,div_mul_cancel₀ _ hT.ne'] at hMem
      exact Set.disjoint_left.1 hDis hw.2 hMem
    obtain ⟨e,heD₀,φ,hφ,hφM,hφF,hφDer,hφI,hφdis,hCover⟩:=
      actual_finite_strip_band_lifts T₀ hC hp hpq hqT hTY hFibX
    have hLength:∀y∈Ioo p q,l≤∑i:Fin e,∫⁻t in Ico (0:ℝ) 1,
        ρ (φ i ((t:ℂ)+(y:ℂ)*I))*‖deriv (φ i) ((t:ℂ)+(y:ℂ)*I)‖ₑ:=by
      intro y hy
      have Hlen:=actual_regular_band_length_lower hU hA' hB' hAA' hA'U hBB' S₀ MS T₀ MT hFC hMap' hProp'
        hMap hp hqT hTY hD (heD₀.trans hD₀) hφ hφM hφF hCover hL hψ hSmall y hy
      refine Hlen.trans_eq ?_
      apply Finset.sum_congr rfl
      intro i hi
      apply setLIntegral_congr_fun measurableSet_Ico
      intro t ht
      have hw:((t:ℂ)+(y:ℂ)*I)∈fundamentalBand p q:=by
        change ((t:ℂ)+(y:ℂ)*I).re∈Ico (0:ℝ) 1 ∧ ((t:ℂ)+(y:ℂ)*I).im∈Ioo p q
        exact ⟨by simpa [add_re,mul_re] using ht,by simpa [add_im,mul_im] using hy⟩
      have hUφ:φ i ((t:ℂ)+(y:ℂ)*I)∈U:=hA'U (subset_closure
        (hφM i (fundamentalBand_sub p q hw)).1)
      change ENNReal.ofReal (lam U (φ i ((t:ℂ)+(y:ℂ)*I)))*‖deriv (φ i) ((t:ℂ)+(y:ℂ)*I)‖ₑ=
        ρ (φ i ((t:ℂ)+(y:ℂ)*I))*‖deriv (φ i) ((t:ℂ)+(y:ℂ)*I)‖ₑ
      rw [hρU _ hUφ]
    have hArea:=actual_strip_band_area_lower hpq hφ hφI hφdis hρ hLength
    have hPBand:physicalBand MT p q=T₀.P '' fundamentalBand p q:=
      physicalBand_eq_image MT hp hqT hBB'
    have hBandY:physicalBand MT p q⊆Y:=by
      rw [hPBand]
      rintro _ ⟨w,hw,rfl⟩
      exact hTY (fundamentalBand_sub p q hw)
    have hSet:(⋃i,φ i '' fundamentalBand p q)=A'∩F⁻¹'(physicalBand MT p q):=by
      rw [hCover,←hPBand]
      ext z
      constructor
      · intro hz
        exact ⟨hz.1.1,hz.2⟩
      · intro hz
        exact ⟨⟨hz.1,hBandY hz.2⟩,hz.2⟩
    have hIntegral:(∫⁻z in ⋃i,φ i '' fundamentalBand p q,(ρ z)^2)=H p q:=by
      rw [hSet]
      apply setLIntegral_congr_fun (hA'.isOpen.inter ((physicalBand_open MT p q).preimage hFC)).measurableSet
      intro z hz
      change (ρ z)^2=ENNReal.ofReal (lam U z^2)
      rw [hρU z (hA'U (subset_closure hz.1)),←ENNReal.ofReal_pow (lam_nonneg _ _)]
    rw [hIntegral] at hArea
    let s:=ENNReal.ofReal (q-p)
    have hs0:s≠0:=ne_of_gt (ENNReal.ofReal_pos.2 (sub_pos.mpr hpq))
    have hsT:s≠∞:=ENNReal.ofReal_ne_top
    change (l*s)^2≤((e:ℝ≥0∞)*s)*H p q at hArea
    have hM:=mul_le_mul_of_nonneg_left hArea (show 0≤s⁻¹ from bot_le)
    have hecast:(e:ℝ≥0∞)≤D₀:=by exact_mod_cast heD₀
    calc
      _=s⁻¹*(l*s)^2:=by
        calc _=(s⁻¹*s)*(l^2*s):=by rw [ENNReal.inv_mul_cancel hs0 hsT,one_mul]
             _=_:=by simp only [pow_two];ac_rfl
      _≤s⁻¹*((e:ℝ≥0∞)*s*H p q):=hM
      _=(e:ℝ≥0∞)*H p q:=by
        calc _=(s⁻¹*s)*((e:ℝ≥0∞)*H p q):=by ac_rfl
             _=_:=by rw [ENNReal.inv_mul_cancel hs0 hsT,one_mul]
      _≤_:=mul_le_mul_of_nonneg_right hecast bot_le
  have hMerge:∀p t q:ℝ,0≤p→p<t→t<q→q≤T₀.h/2→H p t+H t q≤H p q:=by
    intro p t q hp hpt htq hq
    have H':=physicalBand_area_merge (ρ:=fun z=>ENNReal.ofReal (lam U z)) MT hA'.isOpen hFC hpt htq
    simpa only [H,←ENNReal.ofReal_pow (lam_nonneg _ _)] using H' 
  -- The literal nonnegative physical band integral is additive
  -- enough for the finite-height deletion induction.
  have Hmain:=finite_clean_interval_area (Q:=Qh) (H:=H) (C:=l^2) (D:=(D₀:ℝ≥0∞))
    hMerge hClean 0 (T₀.h/2) le_rfl (half_pos hT) le_rfl
  simpa [H,l] using Hmain

end GeneralMultibrot.ActualDrachBandArea

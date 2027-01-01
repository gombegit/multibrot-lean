/- The inverse of a genuine lower-end positive-deck holomorphic
immersion on one UNIFORM low strip. Use the checked Harnack height
bounds, compact relative preimages and proper local covering.
The branch is pinned to the entire sufficiently low source strip;
it is not an arbitrary inverse component. -/
module
public import GeneralMultibrot.ActualPrimitiveStripGain
public import GeneralMultibrot.ActualFilledFineCover
public import GeneralMultibrot.ActualB8CommonCrossDisk
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.ActualPrimitiveStripGain
open GeneralMultibrot.ActualFilledFineCover
open GeneralMultibrot.UnboundedPunctureCharts (lift_eq)
namespace GeneralMultibrot.ActualPhaseAB10
set_option maxHeartbeats 7000000

/-- Uniform two-sided low height comparison for exact positive
deck one, in horizontal coordinates. -/
theorem actual_positive_end_harnack {m a:ℝ}(ha:0<a)(haM:4*a≤m)
    {T:ℂ→ℂ}{k:ℝ}(Td:DifferentiableOn ℂ T (S m))(Tm:MapsTo T (S m) (S k))
    (Tp:∀z∈S m,T (z+1)=T z+1)
    (Tlow:∀ε>0,∃δ>0,∀z∈S m,z.im<δ→(T z).im<ε):
    ∀z:ℂ,0<z.im→z.im≤a→
      Real.exp (-(2/a))*z.im≤(T z).im∧(T z).im≤Real.exp (2/a)*z.im:=by
  let G:=fun z:ℂ=>-I*T (I*z)
  have hInt:∀z∈S m,∀n:ℤ,T (z+n)=T z+n:=by
    intro z hz n
    simpa using actual_peripheral_lift_int_shift (e:=1)
      (fun z hz=>by simpa using Tp z hz) z hz n
  have H:EndMap G m:=by
    refine ⟨(Td.comp (by fun_prop) rotate_to_horizontal).const_mul _,?_,?_,?_⟩
    · intro z hz n
      have he:I*(z+(n:ℂ)*I)=I*z+(-n:ℤ):=by push_cast;linear_combination (n:ℂ)*I_sq
      dsimp[G]
      rw[he,hInt (I*z) (rotate_to_horizontal hz) (-n)]
      push_cast
      ring
    · intro z hz
      exact (rotate_to_vertical (Tm (rotate_to_horizontal hz))).1
    · intro ε hε
      obtain ⟨δ,hδ,H⟩:=Tlow ε hε
      exact ⟨δ,hδ,fun z hz hlt=>by simpa[G,mul_re,mul_im] using H (I*z) (rotate_to_horizontal hz) (by simpa[mul_im] using hlt)⟩
  intro z hz0 hz1
  have hZ:(-I*z).re=z.im:=by simp[mul_re]
  have hI:I*(-I*z)=z:=by linear_combination (-z)*I_sq
  have hKey:=end_harnack H ha haM (z:=-I*z) (by rwa[hZ]) (by rwa[hZ])
  change Real.exp (-(2/a))*(-I*z).re≤(-I*T (I*(-I*z))).re∧
    (-I*T (I*(-I*z))).re≤Real.exp (2/a)*(-I*z).re at hKey
  rwa[hZ,hI,show (-I*T z).re=(T z).im by simp[mul_re]] at hKey

/-- Properness of the low restriction with explicit linear lower
and upper heights. The proof bounds both actual coordinates of the
preimage of EVERY compact target, using the same integer deck. -/
theorem actual_low_strip_compact_preimage {h η ε a b:ℝ}
    (ha:0<a)(hb:0<b)(hη:0<η)(hηh:η<h)(hε:0<ε)(hεa:ε≤a*η/2)
    {T:ℂ→ℂ}(Td:DifferentiableOn ℂ T (S h))
    (Tp:∀z∈S h,T (z+1)=T z+1)
    (hHeight:∀z∈S η,a*z.im≤(T z).im∧(T z).im≤b*z.im)
    {L:Set ℂ}(hL:IsCompact L)(hLS:L⊆S ε):
    IsCompact (S η∩T ⁻¹' L):=by
  classical
  by_cases hne:L.Nonempty
  · obtain ⟨u,hu,hMin⟩:=hL.exists_isMinOn hne continuous_im.continuousOn
    obtain ⟨v,hv,hMax⟩:=hL.exists_isMaxOn hne continuous_im.continuousOn
    let α:=u.im/b
    let β:=v.im/a
    have hα:0<α:=div_pos (hLS hu).1 hb
    have hβ:0<β:=div_pos (hLS hv).1 ha
    have hβη:β<η/2:=by
      apply (div_lt_iff₀ ha).2
      nlinarith [(hLS hv).2,hεa]
    have hBounds(z:ℂ)(hz:z∈S η∩T ⁻¹' L):α≤z.im∧z.im≤β:=by
      have H:=hHeight z hz.1
      have h₁:u.im≤(T z).im:=hMin hz.2
      have h₂:(T z).im≤v.im:=hMax hz.2
      exact ⟨(div_le_iff₀ hb).2 (by rw[mul_comm];exact h₁.trans H.2), (le_div_iff₀ ha).2 (by rw[mul_comm];exact H.1.trans h₂)⟩
    let C₀:Set ℂ:=Icc (0:ℝ) 1 ×ℂ Icc α (η/2)
    have hC₀:IsCompact C₀:=isCompact_Icc.reProdIm isCompact_Icc
    have hC₀S:C₀⊆S h:=fun z hz=>⟨hα.trans_le hz.2.1,by linarith [hz.2.2]⟩
    have hDcont:ContinuousOn (fun z=>T z-z) C₀:=(Td.continuousOn.sub continuousOn_id).mono hC₀S
    obtain ⟨R,hR⟩:=(hC₀.image_of_continuousOn hDcont).isBounded.exists_norm_le
    obtain ⟨R',hR'⟩:=hL.isBounded.exists_norm_le
    have hInt:∀z∈S h,∀n:ℤ,T (z+n)=T z+n:=by
      intro z hz n
      simpa using actual_peripheral_lift_int_shift (e:=1) (fun z hz=>by simpa using Tp z hz) z hz n
    let Rb:=|R|+|R'|+1
    have hBnd(z:ℂ)(hz:z∈S η∩T ⁻¹' L):‖z‖≤Rb:=by
      let n:ℤ:=⌊z.re⌋
      let y:=z-(n:ℂ)
      have hyn: y∈C₀:=by
        have hB:=hBounds z hz
        change y.re∈Icc (0:ℝ) 1∧y.im∈Icc α (η/2)
        constructor
        · rw[show y.re=z.re-(n:ℝ) by simp[y]]
          exact ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
        · simpa [y] using ⟨hB.1,hB.2.trans hβη.le⟩
      have hZS:z∈S h:=S_mono hηh.le hz.1
      have hSub:T y=T z-n:=by
        simpa[y,sub_eq_add_neg] using hInt z hZS (-n)
      have hD:=hR _ (mem_image_of_mem _ hyn)
      change ‖T y-y‖≤R at hD
      rw[hSub,show T z-(n:ℂ)-y=T z-z by dsimp[y];ring] at hD
      have hsum:=norm_sub_le (T z) (T z-z)
      rw[sub_sub_cancel] at hsum
      exact hsum.trans (by dsimp[Rb];linarith [hR' (T z) hz.2,le_abs_self R,le_abs_self R'])
    let C:Set ℂ:=closedBall 0 Rb∩im ⁻¹' Icc α (η/2)
    have hCc:IsCompact C:=(isCompact_closedBall (0:ℂ) Rb).inter_right (isClosed_Icc.preimage continuous_im)
    have hCS:C⊆S η:=fun z hz=>⟨hα.trans_le hz.2.1,by linarith [hz.2.2]⟩
    have hEq:S η∩T ⁻¹' L=C∩T ⁻¹' L:=by
      ext z
      constructor
      · intro hz
        have H:=hBounds z hz
        exact ⟨⟨mem_closedBall_zero_iff.2 (hBnd z hz),⟨H.1,H.2.trans hβη.le⟩⟩,hz.2⟩
      · intro hz
        exact ⟨hCS hz.1,hz.2⟩
    haveI:CompactSpace C:=isCompact_iff_compactSpace.1 hCc
    have hTc:Continuous (C.domRestrict T):=continuousOn_iff_continuous_domRestrict.1
      (Td.continuousOn.mono (hCS.trans (S_mono hηh.le)))
    have hComp:IsCompact ((C.domRestrict T) ⁻¹' L):=(hL.isClosed.preimage hTc).isCompact
    have hImg:((↑):C→ℂ) '' ((C.domRestrict T) ⁻¹' L)=C∩T ⁻¹' L:=by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩;exact ⟨x.2,hx⟩
      · intro hz;exact ⟨⟨z,hz.1⟩,hz.2,rfl⟩
    rw[hEq,←hImg]
    exact hComp.image continuous_subtype_val
  · have h:L=∅:=not_nonempty_iff_eq_empty.1 hne
    simp[h]

/-- A genuine degree-one low strip immersion has a single calibrated
holomorphic right inverse over a uniform target strip. Its
left-inverse identity holds on a whole uniform lower source strip.
This is derived by actual proper covering and lift uniqueness. -/
theorem actual_uniform_positive_end_inverse {m:ℝ}(hm:0<m):
    ∃η ε ζ a b:ℝ,0<η∧η<m∧0<ε∧0<ζ∧ζ<η∧0<a∧0<b∧
      ∀{h k:ℝ}(hh:m≤h){T:ℂ→ℂ}
      (Td:DifferentiableOn ℂ T (S h))(Tm:MapsTo T (S h) (S k))
      (Tp:∀z∈S h,T (z+1)=T z+1)
      (Tlow:∀ε'>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<ε')
      (Treg:∀z∈S h,deriv T z≠0),
      ε<k∧∃J:ℂ→ℂ,DifferentiableOn ℂ J (S ε)∧MapsTo J (S ε) (S η)∧
        (∀w∈S ε,T (J w)=w)∧(∀w∈S ε,J (w+1)=J w+1)∧
        (∀w∈S ε,a*(J w).im≤w.im∧w.im≤b*(J w).im)∧
        (∀z∈S ζ,T z∈S ε∧J (T z)=z):=by
  let η:=m/4
  have hη:0<η:=by positivity
  have hηm:η<m:=by dsimp[η];linarith
  let a:=Real.exp (-(2/η))
  let b:=Real.exp (2/η)
  have ha:0<a:=Real.exp_pos _
  have hb:0<b:=Real.exp_pos _
  have hPos:0<2/η:=by positivity
  have ha1:a<1:=Real.exp_lt_one_iff.2 (neg_neg_of_pos hPos)
  have hb1:1<b:=Real.one_lt_exp_iff.2 hPos
  let ε:=a*η/4
  have hε:0<ε:=by positivity
  let ζ:=ε/(2*b)
  have hζ:0<ζ:=by positivity
  have hζη:ζ<η:=by
    dsimp[ζ,ε]
    apply (div_lt_iff₀ (by positivity:0<2*b)).2
    nlinarith [mul_lt_mul_of_pos_right ha1 hη,mul_lt_mul_of_pos_left hb1 hη]
  refine ⟨η,ε,ζ,a,b,hη,hηm,hε,hζ,hζη,ha,hb,?_⟩
  intro h k hh T Td Tm Tp Tlow Treg
  have hηh:η<h:=hηm.trans_le hh
  have hη4:4*η≤h:=by dsimp[η];linarith
  have hHeight(z:ℂ)(hz:z∈S η):a*z.im≤(T z).im∧(T z).im≤b*z.im:=
    actual_positive_end_harnack hη hη4 Td Tm Tp Tlow z hz.1 hz.2.le
  have hεk:ε<k:=by
    let z:ℂ:=(η:ℂ)*I
    have hz:z∈S h:=by simp[z,S,hη,hηh]
    have H:=actual_positive_end_harnack hη hη4 Td Tm Tp Tlow z (by simp[z,hη]) (by simp[z])
    have H':a*η≤(T z).im:=by simpa[z,a] using H.1
    exact (show ε<a*η by dsimp[ε];nlinarith [mul_pos ha hη]).trans (H'.trans_lt (Tm hz).2)
  refine ⟨hεk,?_⟩
  let U:=S η∩T ⁻¹' S ε
  have hU:IsOpen U:=(Td.continuousOn.mono (S_mono hηh.le)).isOpen_inter_preimage (isOpen_S _) (isOpen_S _)
  have hMap:MapsTo T U (S ε):=fun z hz=>hz.2
  have hD:DifferentiableOn ℂ T U:=Td.mono (inter_subset_left.trans (S_mono hηh.le))
  let f:U→S ε:=hMap.restrict
  have hLoc:IsLocalHomeomorph f:=local_homeo_of_nonzero_deriv hU (isOpen_S _) hD hMap
    (fun z hz=>Treg z (S_mono hηh.le hz.1))
  have hProper:IsProperMap f:=by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨(continuousOn_iff_continuous_domRestrict.1 hD.continuousOn).subtype_mk _,?_⟩
    intro L hL
    let L':Set ℂ:=((↑):S ε→ℂ) '' L
    have hL':IsCompact L':=hL.image continuous_subtype_val
    have hLS:L'⊆S ε:=by rintro _ ⟨x,hx,rfl⟩;exact x.2
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    have he:((↑):U→ℂ) '' (f ⁻¹' L)=S η∩T ⁻¹' L':=by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩;exact ⟨x.2.1,f x,hx,rfl⟩
      · rintro ⟨hz,y,hy,hEq⟩
        let x:U:=⟨z,hz,show T z∈S ε from hEq ▸ y.2⟩
        exact ⟨x,show f x∈L from (show y=f x from Subtype.ext hEq) ▸ hy,rfl⟩
    rw[he]
    exact actual_low_strip_compact_preimage ha hb hη hηh hε (by dsimp[ε];nlinarith [mul_pos ha hη])
      Td Tp hHeight hL' hLS
  have hFinite:∀y∈(univ:Set (S ε)),(f ⁻¹' {y}).Finite:=by
    intro y hy
    refine (hProper.isCompact_preimage (isCompact_singleton (x:=y))).finite
      (IsDiscrete.of_openPartialHomeomorph f subset_rfl (fun x hx=>?_))
    obtain ⟨φ,hφ,h⟩:=hLoc x
    exact ⟨φ,hφ,h.symm⟩
  have hCover:IsCoveringMap f:=by
    rw[isCoveringMap_iff_isCoveringMapOn_univ]
    exact hProper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn hFinite
      ((isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hLoc).mono (subset_univ _))
  have hCov:Cov T U (S ε):=⟨hU,hD,IsCoveringMapOn.of_isCoveringMap_subtype (isOpen_S _)
    (fun z=>hMap z.2) hCover⟩
  have hSmall:MapsTo T (S ζ) (S ε):=by
    intro z hz
    have hzη:z∈S η:=S_mono hζη.le hz
    refine ⟨(Tm (S_mono hηh.le hzη)).1,?_⟩
    have H: b*z.im<b*ζ:=mul_lt_mul_of_pos_left hz.2 hb
    have e:b*ζ=ε/2:=by dsimp[ζ];field_simp
    rw[e] at H
    exact (hHeight z hzη).2.trans_lt (H.trans (half_lt_self hε))
  let z₀:ℂ:=(ζ/2:ℝ)*I
  have hz₀:z₀∈S ζ:=by simp[z₀,S,hζ]
  have hzU:z₀∈U:=⟨S_mono hζη.le hz₀,hSmall hz₀⟩
  obtain ⟨J,hJd,hJm,hJT,hJ0⟩:=hCov.lift (isOpen_S ε) (convex_S ε)
    differentiableOn_id (mapsTo_id _) (hSmall hz₀) hzU (show T z₀=id (T z₀) from rfl)
  have hLeft:∀z∈S ζ,J (T z)=z:=lift_eq (q:=T) (convex_S ζ).isPreconnected
    (hJd.continuousOn.comp (Td.continuousOn.mono (S_mono (hζη.trans hηh).le)) hSmall) continuousOn_id
    (fun z hz=>by
      obtain ⟨V,hV,hzV,_,hVi⟩:=hCov.exists_injOn (hJm (hSmall hz)) (by rw[hJT _ (hSmall hz)];exact hSmall hz)
      exact ⟨V,hV,hzV,hVi⟩)
    (fun z hz=>hJT _ (hSmall hz)) hz₀ hJ0
  have hShift:∀w∈S ε,J (w+1)=J w+1:=by
    have hWp:MapsTo (fun w:ℂ=>w+1) (S ε) (S ε):=fun w hw=>by simpa only[Int.cast_one] using add_mem hw (1:ℤ)
    have hJU:∀w∈S ε,J w+1∈U:=by
      intro w hw
      have H:=hJm hw
      refine ⟨by simpa only[Int.cast_one] using add_mem H.1 (1:ℤ),?_⟩
      change T (J w+1)∈S ε
      rw[Tp _ (S_mono hηh.le H.1),hJT w hw]
      exact hWp hw
    have hBase:T z₀+1=T (z₀+1):=(Tp _ (S_mono (hζη.trans hηh).le hz₀)).symm
    have hz₁:z₀+1∈S ζ:=by simpa only[Int.cast_one] using add_mem hz₀ (1:ℤ)
    apply lift_eq (q:=T) (f:=fun w=>J (w+1)) (g:=fun w=>J w+1) (convex_S ε).isPreconnected
      (hJd.continuousOn.comp (by fun_prop) hWp) (hJd.continuousOn.add_const _)
      (fun w hw=>by obtain ⟨V,hV,hWV,_,hVi⟩:=hCov.exists_injOn (hJm (hWp hw)) (by rw[hJT _ (hWp hw)];exact hWp hw);exact ⟨V,hV,hWV,hVi⟩)
      (fun w hw=>by rw[hJT _ (hWp hw),Tp _ (S_mono hηh.le (hJm hw).1),hJT w hw]; rfl)
      (hSmall hz₀)
    change J (T z₀+1)=J (T z₀)+1
    rw[hBase,hLeft _ hz₁,hJ0]
  refine ⟨J,hJd,hJm.mono_right inter_subset_left,hJT,hShift,?_,fun z hz=>⟨hSmall hz,hLeft z hz⟩⟩
  intro w hw
  have H:=hHeight (J w) (hJm hw).1
  rwa[hJT w hw] at H

end GeneralMultibrot.ActualPhaseAB10

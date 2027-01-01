/-
Private general-degree Multibrot AL5.1.3. A genuine holomorphic strip
lift that preserves its actual lower ideal end uniformly and has an
integer peripheral deck shift necessarily has POSITIVE index. In
particular zero is excluded directly from strict positivity of the
averaged real part, even without a global inverse.
-/
module
public import GeneralMultibrot.CanonicalActualPeripheralCoverLift
public import GeneralMultibrot.CanonicalActualAnnularChart

@[expose] public section
open Set Filter Topology Complex Function Metric
open scoped Real
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualLowEndPositiveDeck
set_option maxHeartbeats 1200000

/-- Modulus positivity by the averaged real part on vertical strips.
Uniform approach to the lower boundary and strict interior positivity
force a positive affine slope. -/
theorem actual_uniform_lower_positive_degree {h k degree:ℝ}(hh:0<h){g:ℂ→ℂ}
    (gd:DifferentiableOn ℂ g (verticalStrip h))(gm:MapsTo g (verticalStrip h) (verticalStrip k))
    (gp:∀z∈verticalStrip h,g (z+I)=g z+(degree:ℂ)*I)
    (glow:∀η>0,∃δ>0,∀z∈verticalStrip h,z.re<δ→(g z).re<η):0<degree:=by
  let x:=h/2
  have hx:x∈Ioo 0 h:=⟨half_pos hh,half_lt_self hh⟩
  let f:ℝ→ℝ:=fun y=>(g ((x:ℂ)+y*I)).re
  have hf:ContinuousOn f (Icc 0 1):=continuous_re.comp_continuousOn (gd.continuousOn.comp (by fun_prop)
    (fun y _=>by simpa [verticalStrip] using hx))
  obtain ⟨q,hq,hMin⟩:=isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num: (0:ℝ)≤1)) hf
  let m:=f q
  have hm:0<m:=(gm (by simpa [verticalStrip] using hx : (x:ℂ)+q*I∈verticalStrip h)).1
  have hMX:m≤meanReal g x:=by
    have h:=intervalIntegral.integral_mono_on (a:=(0:ℝ)) (b:=1) (μ:=MeasureTheory.volume) zero_le_one
      intervalIntegrable_const (mean_real_integrable gd hx) (fun y hy=>hMin hy)
    simpa [m,f,meanReal] using h
  obtain ⟨δ,hδ,hLow⟩:=glow (m/2) (half_pos hm)
  let y:=min δ x/2
  have hmin:0<min δ x:=lt_min hδ hx.1
  have hy0:0<y:=half_pos hmin
  have hyx:y<x:=(half_lt_self hmin).trans_le (min_le_right _ _)
  have hyδ:y<δ:=(half_lt_self hmin).trans_le (min_le_left _ _)
  have hy:y∈Ioo 0 h:=⟨hy0,hyx.trans hx.2⟩
  have hMY:meanReal g y≤m/2:=by
    have h:=intervalIntegral.integral_mono_on (a:=(0:ℝ)) (b:=1) (μ:=MeasureTheory.volume) zero_le_one
      (mean_real_integrable gd hy) intervalIntegrable_const (fun t _=>
        (hLow ((y:ℂ)+t*I) (by simpa [verticalStrip] using hy) (by simpa using hyδ)).le)
    simpa [meanReal] using h
  have hShift:=mean_real_shift gd gp hy hx
  have hPos:0<meanReal g x-meanReal g y:=by linarith
  rw [hShift] at hPos
  exact pos_of_mul_pos_left hPos (sub_nonneg.mpr hyx.le)

/-- Horizontal marked strip index positivity. -/
theorem actual_horizontal_lower_positive_deck {h k:ℝ}(hh:0<h){T:ℂ→ℂ}{e:ℤ}
    (Td:DifferentiableOn ℂ T (S h))(Tm:MapsTo T (S h) (S k))
    (Tp:∀z∈S h,T (z+1)=T z+e)
    (Tlow:∀η>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<η):0<e:=by
  let g:ℂ→ℂ:=fun z=>-I*T (I*z)
  have gd:DifferentiableOn ℂ g (verticalStrip h):=(Td.comp (by fun_prop) rotate_to_horizontal).const_mul _
  have gm:MapsTo g (verticalStrip h) (verticalStrip k):=fun z hz=>rotate_to_vertical (Tm (rotate_to_horizontal hz))
  have gp:∀z∈verticalStrip h,g (z+I)=g z+((e:ℝ):ℂ)*I:=by
    intro z hz
    have hp:=Tp (I*z-1) (by simpa [S] using CanonicalIdeal.add_mem (rotate_to_horizontal hz) (-1:ℤ))
    have hEq:T (I*z-1)=T (I*z)-e:=by rw [sub_add_cancel] at hp;linear_combination -hp
    dsimp [g];rw [show I*(z+I)=I*z-1 by linear_combination I_sq,hEq]
    push_cast;ring
  have glow:∀η>0,∃δ>0,∀z∈verticalStrip h,z.re<δ→(g z).re<η:=by
    intro η hη
    obtain ⟨δ,hδ,hLow⟩:=Tlow η hη
    exact ⟨δ,hδ,fun z hz h=>by simpa [g] using hLow _ (rotate_to_horizontal hz) (by simpa using h)⟩
  exact_mod_cast actual_uniform_lower_positive_degree hh gd gm gp glow

end GeneralMultibrot.ActualLowEndPositiveDeck

/-
A canonical actual annulus is foliated by honest smooth crossing
curves of total width 1/h. The exact equality with the full
crossing path width follows from physical rectangle Jacobian lower
bound and the genuine pushed annular metric upper bound.
-/
module
public import GeneralMultibrot.ActualAnnularCrossWidth

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory Complex
open scoped ENNReal Real
open GeneralMultibrot GeneralMultibrot.AnnularTurnLift GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.BoundedLocalBranches (strip_open)
open GeneralMultibrot.RectangularTrimming (smoothCurve)
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.FoliatedRectangleFlow (Bx isOpen_Bx)
open GeneralMultibrot.CanonicalQuadCore (bx_pt)
open GeneralMultibrot.ActualAnnularCrossWidth
open GeneralMultibrot.ActualJordanRingHeight
namespace GeneralMultibrot.ActualAnnularCrossWidthExact
set_option maxHeartbeats 6500000

/-- Normalize a fundamental rectangle of width 1/h and height one
into the vertical universal strip of horizontal height h. -/
def normalize (h:ℝ)(z:ℂ):ℂ:=(-Complex.I)*(h:ℂ)*z

lemma normalize_maps {h:ℝ} (hh:0<h):MapsTo (normalize h) (Bx (1/h)) (verticalStrip h):=by
  intro z hz
  change 0<(normalize h z).re∧(normalize h z).re<h
  have hz' : 0<z.im∧z.im<1:=hz.2
  have he:(normalize h z).re=h*z.im:=by simp [normalize,mul_re,mul_im]
  rw [he]
  exact ⟨mul_pos hh hz'.1,by nlinarith [mul_pos hh (sub_pos.mpr hz'.2)]⟩

lemma normalize_im {h:ℝ} (z:ℂ):(normalize h z).im= -h*z.re:=by
  simp [normalize,mul_re,mul_im]

lemma normalize_diff (h:ℝ):Differentiable ℂ (normalize h):=by unfold normalize;fun_prop

/-- Exact physical width of the family with actual annular crossing
lifts. For a genuine complete one-hole chart, all its normalized
straight leaves occur; no artificial degree factor. -/
theorem actual_annular_cross_width_exact {h:ℝ} {Y:Set ℂ} {P:ℂ→ℂ}
    (A:AnnularStripCover h Y P)
    (hFib:∀z∈verticalStrip h,∀w∈verticalStrip h,P z=P w→∃n:ℤ,w=z+(n:ℂ)*Complex.I):
    width volume {γ:Curve Ipar ℂ|LiftedCross A γ}=(ENNReal.ofReal h)⁻¹:=by
  let Γ:Set (Curve Ipar ℂ):={γ|LiftedCross A γ}
  apply le_antisymm
  · exact actual_annular_cross_width_upper A Γ (fun _ h=>h)
  let a:=1/h
  let T:=normalize h
  let Q:=P∘T
  have ha:0<a:=one_div_pos.mpr A.pos
  have hT:MapsTo T (Bx a) (verticalStrip h):=normalize_maps A.pos
  have hTd:Differentiable ℂ T:=normalize_diff h
  have hQd:DifferentiableOn ℂ Q (Bx a):=A.holo.comp hTd.differentiableOn hT
  have hQi:InjOn Q (Bx a):=by
    intro z hz w hw he
    obtain ⟨n,hn⟩:=hFib (T z) (hT hz) (T w) (hT hw) he
    have hi: -(h*w.re)=-(h*z.re)+(n:ℝ):=by
      have hip:=congrArg Complex.im hn
      simpa [T,normalize_im,neg_mul] using hip
    have hzre:z.re∈Ioo 0 (1/h):=hz.1
    have hwre:w.re∈Ioo 0 (1/h):=hw.1
    have hz0:0<h*z.re:=mul_pos A.pos hzre.1
    have hw0:0<h*w.re:=mul_pos A.pos hwre.1
    have hz1:h*z.re<1:=by
      have h:= (lt_div_iff₀ A.pos).1 hzre.2
      simpa only [mul_comm] using h
    have hw1:h*w.re<1:=by
      have h:= (lt_div_iff₀ A.pos).1 hwre.2
      simpa only [mul_comm] using h
    have hn1:(-1:ℤ)<n:=by exact_mod_cast (show -(1:ℝ)<(n:ℝ) by linarith)
    have hn2:n<1:=by exact_mod_cast (show (n:ℝ)<1 by linarith)
    have hn0:n=0:=by omega
    have hTn:T w=T z:=by simpa [hn0] using hn
    have hc:(-Complex.I)*(h:ℂ)≠0:=mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by exact_mod_cast A.pos.ne')
    exact (mul_left_cancel₀ hc hTn).symm
  have hLeaves(x:ℝ)(hx:x∈Ioo 0 a):
      smoothCurve (fun t:ℝ=>Q ((x:ℂ)+(t:ℂ)*Complex.I))
        (hQd.continuousOn.comp (by fun_prop) (fun y hy=>bx_pt hx hy))∈Γ:=by
    let f:ℝ→ℂ:=fun t=>T ((x:ℂ)+(t:ℂ)*Complex.I)
    have fd:DifferentiableOn ℝ f Ipar:=(hTd.restrictScalars ℝ).differentiableOn.comp
      (by fun_prop) (mapsTo_univ _ _)
    have fm:MapsTo f Ipar (verticalStrip h):=fun y hy=>hT (bx_pt hx hy)
    have he(t:ℝ):(f t).re=h*t:=by dsimp [f,T,normalize];simp [mul_re,mul_im]
    have h0:Tendsto (fun t=>(f t).re) (𝓝[>] 0) (𝓝 0):=by
      simp only [he]
      have hc:Continuous (fun t:ℝ=>h*t):=continuous_const.mul continuous_id
      have h0':Tendsto (fun t:ℝ=>h*t) (𝓝 (0:ℝ)) (𝓝 (h*0)):=hc.continuousAt.tendsto
      simpa only [mul_zero] using h0'.mono_left (nhdsWithin_le_nhds:𝓝[>] (0:ℝ)≤𝓝 0)
    have h1:Tendsto (fun t=>(f t).re) (𝓝[<] 1) (𝓝 h):=by
      simp only [he]
      have hc:Continuous (fun t:ℝ=>h*t):=continuous_const.mul continuous_id
      have h1':Tendsto (fun t:ℝ=>h*t) (𝓝 (1:ℝ)) (𝓝 (h*1)):=hc.continuousAt.tendsto
      simpa only [mul_one] using h1'.mono_left (nhdsWithin_le_nhds:𝓝[<] (1:ℝ)≤𝓝 1)
    exact ⟨f,fd,fm,rfl,h0,h1⟩
  have hh:=actual_embedded_vertical_width_lower ha hQd hQi Γ hLeaves
  rw [show ENNReal.ofReal a=(ENNReal.ofReal h)⁻¹ by
    dsimp [a];rw [ENNReal.ofReal_div_of_pos A.pos,ENNReal.ofReal_one,one_div]] at hh
  exact hh

/-- Canonical ring height equals the reciprocal of the exact actual
smooth crossing width in its whole one-hole conformal coordinate. -/
theorem actual_jordan_ring_width_eq {U V:Set ℂ} (hU:TauCeti.IsJordanDomain U)
    (hV:TauCeti.IsJordanDomain V) (hNest:closure V⊆U):
    ∃(P:ℂ→ℂ)(A:AnnularStripCover (jordanRingHeight hU hV hNest) (U\closure V) P),
      width volume {γ:Curve Ipar ℂ|LiftedCross A γ}=(ENNReal.ofReal (jordanRingHeight hU hV hNest))⁻¹:=by
  let C:=Classical.choice (actual_jordan_ring_coordinates_exists hU hV hNest)
  obtain ⟨P,A,_,hf,_⟩:=C.vertical_view hU.isOpen hV.isCompact_closure
  exact ⟨P,A,actual_annular_cross_width_exact A hf⟩

end GeneralMultibrot.ActualAnnularCrossWidthExact

/- The middle line of each genuine lifted annular end bounds a
hyperbolically convex side. Intersections of these true sides are
convex for literal disk geodesics (the Klein-functional proof used
here is valid for every actual strip chart, orientation, and degree). -/
module
public import GeneralMultibrot.ActualDiskKleinHalfplane
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot
open GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.CanonicalQuadCore
namespace GeneralMultibrot.ActualCircleEnergySeparation
set_option maxHeartbeats 2000000

theorem actual_aut_left_half_geodesic {φ φ':ℂ→ ℂ}(A:Aut φ φ')
    {a b:ℂ}(ha:‖a‖<1)(hb:‖b‖<1)(hA:(φ a).re≤0)(hB:(φ b).re≤0):
    ∀t∈Icc (0:ℝ) 1,(φ (mob a ((t:ℂ)*mob (-a) b))).re≤0:=by
  obtain ⟨ω,hω,hF⟩:=A.formula
  let w:=φ 0
  have hw:‖w‖<1:=mem_ball_zero_iff.1 (A.maps (mem_ball_self one_pos))
  let β:ℂ:=(1+(conj w)^2)*ω
  have hFormula:∀z:ℂ,‖z‖<1→ φ z=mob w (ω*z):=by
    intro z hz
    have hz':‖ω*z‖<1:=by rw [norm_mul,hω,one_mul];exact hz
    exact (eq_div_iff (mob_den hw hz')).2 (hF z (mem_ball_zero_iff.2 hz))
  have hSign:∀z:ℂ,‖z‖<1→ ((φ z).re≤0↔kleinFunctional (-w.re) (-β) z≥0):=by
    intro z hz
    have hv:‖ω*z‖<1:=by rw [norm_mul,hω,one_mul];exact hz
    have hD:0<Complex.normSq (1+conj w*(ω*z)):=by
      rw [Complex.normSq_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.2 (mob_den hw hv))
    have H:=actual_mob_halfplane_functional hw hω hz
    rw [←hFormula z hz] at H
    have hn:kleinFunctional (-w.re) (-β) z= -kleinFunctional w.re β z:=by
      simp [kleinFunctional,neg_mul];ring
    rw [hn,←H]
    constructor
    · intro h
      exact neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg h hD.le)
    · intro h
      exact nonpos_of_mul_nonpos_left (neg_nonneg.1 h) hD
  have hKa:0≤kleinFunctional (-w.re) (-β) a:=(hSign a ha).1 hA
  have hKb:0≤kleinFunctional (-w.re) (-β) b:=(hSign b hb).1 hB
  intro t ht
  have hv:=UnboundedDiskMetric.mob_neg_lt ha hb
  have hT:‖(t:ℂ)*mob (-a) b‖<1:=by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hv
  exact (hSign _ (norm_mob_lt ha hT)).2 (actual_klein_halfplane_geodesic ha hb hKa hKb t ht)

theorem actual_cs_lower_half_iff {h:ℝ}(hh:0<h){z:ℂ}(hz:z∈S h):
    0<(cs h z).re↔z∈S (h/2):=by
  refine ⟨?_,cs_re hh⟩
  intro hR
  let u:=cs h z
  have hu:‖u‖<1:=mem_ball_zero_iff.1 (cs_mem hh hz)
  have hPos:0<(wd u).im:=wd_im hu
  have hRe:0<(wd u).re:=by
    change 0<u.re at hR
    rw [wd_re]
    apply div_pos (by positivity)
    rw [Complex.normSq_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.2 (sub_I_ne hu))
  have hArg:arg (wd u)<π/2:=by
    have H:=abs_arg_lt_pi_div_two_iff.2 (Or.inl hRe)
    exact (le_abs_self _).trans_lt H
  have hIm:=ds_im (h:=h) u
  rw [ds_cs hh hz] at hIm
  refine ⟨hz.1,?_⟩
  rw [hIm]
  calc
    _<h/π*(π/2):=mul_lt_mul_of_pos_left hArg (by positivity)
    _=h/2:=by field_simp

theorem actual_strip_upper_side_geodesic {h:ℝ}(hh:0<h){T T':ℂ→ ℂ}
    (hTd:DifferentiableOn ℂ T (ball 0 1))(hTm:MapsTo T (ball 0 1) (S h))
    (hT'd:DifferentiableOn ℂ T' (S h))(hT'm:MapsTo T' (S h) (ball 0 1))
    (hL:∀z∈ball (0:ℂ) 1,T' (T z)=z)(hR:∀z∈S h,T (T' z)=z)
    {a b:ℂ}(ha:‖a‖<1)(hb:‖b‖<1)
    (hA:T a∉S (h/2))(hB:T b∉S (h/2)):
    ∀t∈Icc (0:ℝ) 1,T (mob a ((t:ℂ)*mob (-a) b))∉S (h/2):=by
  let φ:=cs h∘T
  let φ':=T'∘ds h
  have A:Aut φ φ':=by
    refine ⟨(cs_diff hh).comp hTd hTm,(fun z hz=>cs_mem hh (hTm hz)),
      hT'd.comp (ds_diff h) (fun z hz=>ds_mem hh hz),(fun z hz=>hT'm (ds_mem hh hz)),?_,?_⟩
    · intro z hz
      change T' (ds h (cs h (T z)))=z
      rw [ds_cs hh (hTm hz),hL z hz]
    · intro z hz
      change cs h (T (T' (ds h z)))=z
      rw [hR _ (ds_mem hh hz),cs_ds hh hz]
  have hPA:(φ a).re≤0:=not_lt.1 (fun H=>hA ((actual_cs_lower_half_iff hh (hTm (mem_ball_zero_iff.2 ha))).1 H))
  have hPB:(φ b).re≤0:=not_lt.1 (fun H=>hB ((actual_cs_lower_half_iff hh (hTm (mem_ball_zero_iff.2 hb))).1 H))
  intro t ht H
  exact (not_lt.2 (actual_aut_left_half_geodesic A ha hb hPA hPB t ht)) (cs_re hh H)

end GeneralMultibrot.ActualCircleEnergySeparation

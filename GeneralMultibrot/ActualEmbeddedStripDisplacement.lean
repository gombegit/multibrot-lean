/- An actual marked strip embedded into another genuine strip
with winding one has a quantitative inverse bound on horizontal
middle coordinates. No false global surjectivity of this inclusion. -/
module
public import GeneralMultibrot.ActualUniformMarkedRoundsStep
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2600000

theorem actual_embedded_strip_displacement {m H D:ℝ}(hm:0<m)(hH:0<H)(hD:0≤D):
    ∃C:ℝ,0≤C∧∀{h k:ℝ}(hmh:m≤h)(hk:0<k)(hkH:k≤H)
      {P Q:ℂ→ℂ}(E:ActualLiftedEnd P Q k){Λ:ℂ→ℂ}
      (hΛd:DifferentiableOn ℂ Λ (S h))(hΛm:MapsTo Λ (S h) (S k))
      (hΛp:∀z∈S h,Λ (z+1)=Λ z+1)
      {x y:ℂ}(hx:x.im=h/2)(hy:y.im=h/2)
      (hDist:dd (E.T' (Λ x)) (E.T' (Λ y))≤D),
      |x.re-y.re|≤C:=by
  obtain ⟨B,hB,hMid⟩:=actual_lifted_deck_near_axis hH (show 0≤π/m by positivity)
  let C:=H/π*(D+2*B+π/m)+1
  refine ⟨C,by dsimp[C];positivity,?_⟩
  intro h k hmh hk hkH P Q E Λ hΛd hΛm hΛp x y hx hy hDist
  have hh:=hm.trans_le hmh
  have hxS:x∈S h:=⟨by rw[hx];positivity,by rw[hx];linarith⟩
  have hyS:y∈S h:=⟨by rw[hy];positivity,by rw[hy];linarith⟩
  have hx1:x+1∈S h:=by simpa only[Int.cast_one] using add_mem hxS (1:ℤ)
  have hx1Im:(x+1).im=h/2:=by simpa using hx
  have hStep:=actual_lifted_strip_map_distance hh hk E hΛd hΛm hxS hx1
  have hSD:=actual_strip_axis_distance hm hmh hx hx1Im
  have hEq:x.re-(x+1).re= -1:=by simp
  rw[hEq,abs_neg,abs_one,mul_one] at hSD
  rw[hΛp _ hxS] at hStep
  obtain ⟨v,hv,hvIm,hNear⟩:=hMid hk hkH E (hΛm hxS) (hStep.trans hSD)
  let n:ℤ:=⌊y.re-x.re⌋
  let s:ℂ:=y-(n:ℂ)
  have hs:s∈S h:=by simpa[s,sub_eq_add_neg] using add_mem hyS (-n)
  have hsIm:s.im=h/2:=by simp[s,sub_im,hy]
  have hNr:n≤y.re-x.re:=Int.floor_le _
  have hNhi:y.re-x.re<n+1:=Int.lt_floor_add_one _
  have hsRe:s.re=y.re-n:=by simp[s,sub_re]
  have hsNear:|x.re-s.re|≤1:=by rw[hsRe,abs_le];constructor <;> linarith
  have hnNear:|(n:ℝ)-(y.re-x.re)|≤1:=by rw[abs_le];constructor <;> linarith
  have hxs:=actual_lifted_strip_map_distance hh hk E hΛd hΛm hxS hs
  have hxsS:=actual_strip_axis_distance hm hmh hx hsIm
  have hxs':dd (E.T' (Λ x)) (E.T' (Λ s))≤π/m:=
    hxs.trans (hxsS.trans (div_le_div_of_nonneg_right
      (by simpa using mul_le_mul_of_nonneg_left hsNear Real.pi_pos.le) hm.le))
  have hTrans:=actual_peripheral_lift_int_shift (T:=Λ) (e:=1)
    (fun z hz=>by simpa using hΛp z hz) s hs n
  have hΛy:Λ y=Λ s+n:=by
    rw[show y=s+(n:ℂ) from by dsimp[s];ring,hTrans]
    simp
  have hvn:v+n∈S k:=add_mem hv n
  have hvnIm:(v+n).im=k/2:=by simpa using hvIm
  have hsN:dd (E.T' (Λ s+n)) (E.T' (Λ x+n))≤π/m:=by
    rw[actual_lifted_strip_translate_isometry hk E (hΛm hs) (hΛm hxS) n,dd_comm]
    exact hxs'
  have hxN:dd (E.T' (Λ x+n)) (E.T' (v+n))≤B:=by
    rw[actual_lifted_strip_translate_isometry hk E (hΛm hxS) hv n]
    exact hNear
  have hT1:=dd_tri (mem_ball_zero_iff.1 (E.maps' hv)) (mem_ball_zero_iff.1 (E.maps' (hΛm hxS)))
    (mem_ball_zero_iff.1 (E.maps' (hΛm hyS)))
  rw[dd_comm (E.T' v) (E.T' (Λ x))] at hT1
  have hT2:=dd_tri (mem_ball_zero_iff.1 (E.maps' hv)) (mem_ball_zero_iff.1 (E.maps' (hΛm hyS)))
    (mem_ball_zero_iff.1 (E.maps' (add_mem (hΛm hxS) n)))
  rw[hΛy] at hT1 hT2
  have hT3:=dd_tri (mem_ball_zero_iff.1 (E.maps' hv)) (mem_ball_zero_iff.1 (E.maps' (add_mem (hΛm hxS) n)))
    (mem_ball_zero_iff.1 (E.maps' hvn))
  have hVV:dd (E.T' v) (E.T' (v+n))≤D+2*B+π/m:=by
    rw[hΛy] at hDist
    linarith
  rw[actual_lifted_axis_distance_exact hk E hvIm hvnIm] at hVV
  have hRe:v.re-(v+n).re= -(n:ℝ):=by simp
  rw[hRe,abs_neg] at hVV
  have hN:|(n:ℝ)|≤H/π*(D+2*B+π/m):=by
    have H₁:π*|(n:ℝ)|≤(D+2*B+π/m)*k:=(div_le_iff₀ hk).1 hVV
    have H₂:=H₁.trans (mul_le_mul_of_nonneg_left hkH (by positivity :0≤D+2*B+π/m))
    have H₃:|(n:ℝ)|≤((D+2*B+π/m)*H)/π:=(le_div_iff₀ Real.pi_pos).2 (by simpa only[mul_comm] using H₂)
    convert H₃ using 1 <;> ring
  dsimp[C]
  rw[abs_le] at hN hnNear ⊢
  constructor <;> linarith

end GeneralMultibrot.ActualNormalizedFilledEnd

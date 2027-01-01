/- The genuine connected thick physical middle has uniformly bounded
hyperbolic diameter, with a bound from literal universal cover lifts.
This also places the omitted witness near every lift of any point,
not only the particular base lift selected by the construction. -/
module
public import GeneralMultibrot.ActualThickCoreLift
public import GeneralMultibrot.UnboundedDiskMetric
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.UnboundedCuspTheory
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_thick_core_hyperbolic_near {R μ:ℝ}(hR:0≤R)(hμ:0<μ):
    ∃D:ℝ,0≤D∧∀{K V:Set ℂ}{P:ℂ→ℂ}(hP:UnboundedCuspTheory.Univ V P)
      (hK:IsPreconnected K){p q:ℂ},p∈K → q∈K →
      ∀s:ℝ,0<s → K⊆closedBall p (R*s)→
      (∀z∈K,ball z (μ*s)⊆V) →
      ∀u:ℂ,‖u‖<1 → P u=p →
      ∃v:ℂ,‖v‖<1∧P v=q∧dd u v≤D:=by
  obtain ⟨a,ha,ha1,H⟩:=actual_thick_core_cover_omission_radius hR hμ
  have haN:‖(a:ℂ)‖<1:=by simpa [Complex.norm_real,abs_of_pos ha] using ha1
  let D:=dd 0 (a:ℂ)
  refine ⟨D,dd_nonneg (by simp) haN,?_⟩
  intro K V P hP hK p q hp hq s hs hKball hBall u hu huP
  let Q:=fun z=>P (mob u z)
  have hQ:=univ_mob hP hu
  have hQc:GeneralMultibrot.CanonicalHyperbolic.Univ V Q:=
    ⟨hQ.diff,hQ.maps,hQ.deriv_ne,hQ.lift⟩
  have he:mob u 0=u:=by simp [mob]
  have hQ0:Q 0=p:=by rw [show Q 0=P (mob u 0) from rfl,he,huP]
  obtain ⟨w,hw,hwQ,hwa⟩:=H hQc hK hp hq hQ0 s hs hKball hBall
  have hwN:=mem_ball_zero_iff.1 hw
  let v:=mob u w
  have hv:‖v‖<1:=norm_mob_lt hu hwN
  have hD:dd 0 w≤D:=by
    apply dd_le_dd (show ‖(0:ℂ)‖<1 by simp) haN
    simpa only [pd_zero,Complex.norm_real,Real.norm_of_nonneg ha.le] using hwa
  refine ⟨v,hv,hwQ,?_⟩
  have H:=dd_mob_mob hu (show ‖(0:ℂ)‖<1 by simp) hwN
  rw [he] at H
  exact H.trans_le hD

end GeneralMultibrot.ActualCircleEnergySeparation

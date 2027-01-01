/- Actual uniform metric pin for two independently near disk lifts
of the same physical one-period strip. Horizontal deck relabeling
moves by at most ONE at the common midpoint. This is a metric
comparison ONLY; the relative physical ray class is retained for
later exact synchronized-class correction. Unverified. -/
module
public import GeneralMultibrot.ActualStripExactAxisDistance
public import GeneralMultibrot.ActualLiftedEndStrip
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2000000
local notation "𝔻" => ball (0:ℂ) 1

theorem actual_common_middle_by_integer_relabel {P Q:ℂ→ℂ}{h m C C':ℝ}
    (hm:0 < m)(hmh:m≤h)(L:ActualLiftedEnd P Q h)
    {l:ℂ→ℂ}(hld:DifferentiableOn ℂ l (S h))(hlm:MapsTo l (S h) 𝔻)
    {w v:ℂ}(hw:w∈S h)(hv:v∈S h)(hwi:w.im=h/2)(hvi:v.im=h/2)
    (hC:dd 0 (L.T' w)≤C)(hC':dd 0 (l v)≤C'):
    ∃j:ℤ,w+(j:ℂ)∈S h∧dd 0 (l (w+j))≤C'+π/m:=by
  let j:ℤ:=⌊v.re-w.re⌋
  have hj₀:(j:ℝ)≤v.re-w.re:=Int.floor_le _
  have hj₁:v.re-w.re < (j:ℝ)+1:=Int.lt_floor_add_one _
  let z:=w+(j:ℂ)
  have hz:z∈S h:=add_mem hw j
  have hzi:z.im=h/2:=by simp[z,hwi]
  have hR:|v.re-z.re|≤1:=by
    have H:z.re=w.re+(j:ℝ):=by simp[z]
    rw[H,abs_of_nonneg (by linarith)]
    linarith
  let F:=l ∘ L.T
  have hFd:DifferentiableOn ℂ F 𝔻:=hld.comp L.diff L.maps
  have hFm:MapsTo F 𝔻 𝔻:=hlm.comp L.maps
  have hM:=dd_map hFd hFm (mem_ball_zero_iff.1 (L.maps' hv)) (mem_ball_zero_iff.1 (L.maps' hz))
  change dd (l (L.T (L.T' v))) (l (L.T (L.T' z))) ≤ dd (L.T' v) (L.T' z) at hM
  rw[L.right _ hv,L.right _ hz,actual_lifted_axis_distance_exact (hm.trans_le hmh) L hvi hzi] at hM
  have hM':dd (l v) (l z)≤π/m:=hM.trans (le_trans
    (div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left hR Real.pi_pos.le) (hm.trans_le hmh).le)
    (div_le_div_of_nonneg_left Real.pi_pos.le hm hmh))
  exact ⟨j,hz,(dd_tri (by simp) (mem_ball_zero_iff.1 (hlm hv)) (mem_ball_zero_iff.1 (hlm hz))).trans
    (by linarith)⟩

end GeneralMultibrot.ActualNormalizedFilledEnd

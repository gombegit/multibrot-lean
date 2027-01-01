/- A genuine physically marked annular end has logarithmic increment
exactly -2πi about EVERY point of its compact hole. This gives the
integer, rather than only a nonzero winding, for outer access cycles. -/
module
public import GeneralMultibrot.ActualFunnelHorizontalWinding
public import GeneralMultibrot.ActualJordanRingHeight
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.BoundedLocalBranches
open GeneralMultibrot.ExteriorWinding
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1600000

theorem actual_ring_marked_log {K Y:Set ℂ}{P φ θ:ℂ→ℂ}{h:ℝ}
    (hY:Y⊆Kᶜ)(E:ExteriorPair K φ θ)
    (A:UniversalEnd Y (𝓝ˢ K) θ P h){a:ℂ}(ha:a∈K):
    ∃l:ℂ→ℂ,DifferentiableOn ℂ l (S h)∧
      (∀z∈S h,exp (l z)=P z-a)∧
      (∀z∈S h,l (z+1)=l z-2*π*I):=by
  obtain ⟨lam,hLam,hInf⟩:=E.phi_norm
  obtain ⟨M,hMd,hMe,hMp⟩:=exterior_log_increment E.phi_diff
    (fun z hz H=>E.phi_maps hz (H ▸ ha)) hLam hInf
  obtain ⟨l,hld,hle,hlp⟩:=A.log_mark
  have hMap:MapsTo l (S h) half:=by
    intro z hz
    have H:=E.theta_maps (hY (A.af.maps hz))
    change 1<‖θ (P z)‖ at H
    rwa[←hle z hz,norm_exp,Real.one_lt_exp_iff] at H
  refine ⟨M∘l,hMd.comp hld hMap,?_,?_⟩
  · intro z hz
    change exp (M (l z))=P z-a
    rw[hMe _ (hMap hz),hle _ hz,E.right _ (hY (A.af.maps hz))]
  · intro z hz
    change M (l (z+1))=M (l z)-2*π*I
    rw[hlp _ hz]
    have hLow:l z-2*π*I∈half:=by
      rw[←hlp _ hz]
      exact hMap (by simpa using add_mem hz 1)
    have H:=hMp _ hLow
    rw[show l z-2*π*I+2*π*I=l z by ring] at H
    linear_combination -H

theorem actual_marked_log_integer_shift {h:ℝ}{l:ℂ→ℂ}
    (hShift:∀z∈S h,l (z+1)=l z-2*π*I):
    ∀(n:ℤ),∀z∈S h,l (z+n)=l z-(n:ℂ)*(2*π*I):=by
  intro n
  induction n using Int.induction_on with
  | zero=>intro z hz;simp
  | succ n ih=>
    intro z hz
    have H:=hShift (z+(n:ℂ)) (add_mem hz (n:ℤ))
    have H₁:=ih z hz
    push_cast at H₁
    rw[H₁] at H
    push_cast
    rw[←add_assoc,H]
    ring
  | pred n ih=>
    intro z hz
    let w:=z-1
    have hw:w∈S h:=by simpa[w,sub_eq_add_neg] using add_mem hz (-1)
    have H:=ih w hw
    push_cast at H
    have hW:=hShift w hw
    have hEq:w+1=z:=by dsimp[w];ring
    rw[hEq] at hW
    push_cast
    have he:z+(-(n:ℂ)-1)=w+(-(n:ℂ)):=by dsimp[w];ring
    rw[he,H]
    linear_combination -hW

end GeneralMultibrot.ActualNormalizedFilledEnd

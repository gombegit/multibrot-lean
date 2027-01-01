/- The critical little fill is exactly the full first preimage of
its own critical-value fill. This follows from the actual component
containing zero and the one critical polynomial step, not from
global univalence or an abstract degree count. -/
module
public import GeneralMultibrot.ActualPairedSatelliteState
@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState
namespace GeneralMultibrot.ActualPrimitiveCriticalFillRotation
set_option maxHeartbeats 1600000

theorem actual_little_fill_rotation {d p:ℕ}(hd:2≤d)(hp:0<p)
    {c:ℂ}(T:TrackedReturn d hd c p){ξ:ℂ}(hξ:ξ^d=1)
    {z:ℂ}(hz:z∈littleFill T.L):ξ*z∈littleFill T.L:=by
  let f:=criticalIter d c
  let F:=f^[p]
  have hF:∀w:ℂ,F (ξ*w)=F w:=by
    intro w
    have hf:f (ξ*w)=f w:=by
      change (ξ*w)^d+c=w^d+c
      rw[mul_pow,hξ,one_mul]
    change f^[p] (ξ*w)=f^[p] w
    rw[show p=(p-1)+1 by omega,iterate_succ_apply,iterate_succ_apply,hf]
  have hU:∀w∈T.L.U,ξ*w∈T.L.U:=by
    have hConn:IsPreconnected T.L.U:=T.hU.symm ▸ isPreconnected_connectedComponentIn
    have hR:IsPreconnected ((fun w:ℂ=>ξ*w) ''T.L.U):=
      hConn.image _ (by fun_prop)
    have h0:(0:ℂ)∈(fun w:ℂ=>ξ*w) ''T.L.U:=
      ⟨0,littleFill_subset_U T.L T.h0,by simp⟩
    have hPre:(fun w:ℂ=>ξ*w) ''T.L.U⊆F⁻¹'T.L.V:=by
      rintro _ ⟨w,hw,rfl⟩
      change F (ξ*w)∈T.L.V
      rw[hF]
      exact T.L.maps hw
    intro w hw
    exact T.hU.symm ▸ hR.subset_connectedComponentIn h0 hPre (mem_image_of_mem _ hw)
  intro j
  cases j with
  | zero=>simpa using hU z (littleFill_subset_U T.L hz)
  | succ j=>
    change F^[j+1] (ξ*z)∈T.L.U
    rw[iterate_succ_apply,hF]
    simpa only[iterate_succ_apply] using hz (j+1)

theorem actual_critical_value_preimage_little_fill {d p:ℕ}(hd:2≤d)(hp:0<p)
    {c:ℂ}(T:TrackedReturn d hd c p):
    (criticalIter d c)⁻¹'((criticalIter d c) ''littleFill T.L)=littleFill T.L:=by
  ext z;constructor
  · rintro ⟨x,hx,hxz⟩
    have he:x^d=z^d:=by
      change x^d+c=z^d+c at hxz
      exact add_right_cancel hxz
    by_cases hx0:x=0
    · have hz0:z=0:=by
        apply eq_zero_of_pow_eq_zero (n:=d)
        simpa [hx0,zero_pow (by omega: d≠0)] using he.symm
      exact hz0.symm ▸ T.h0
    · let ξ:=z/x
      have hξ:ξ^d=1:=by dsimp[ξ];rw[div_pow,←he,div_self (pow_ne_zero _ hx0)]
      have hzE:ξ*x=z:=div_mul_cancel₀ _ hx0
      exact hzE ▸ actual_little_fill_rotation hd hp T hξ hx
  · intro hz
    exact ⟨z,hz,rfl⟩

end GeneralMultibrot.ActualPrimitiveCriticalFillRotation

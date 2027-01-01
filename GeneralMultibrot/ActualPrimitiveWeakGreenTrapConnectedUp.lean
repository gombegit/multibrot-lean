/- Arbitrarily NARROW model traps from the true local hybrid
conjugacy of the normalized limit. All chart caps now fit any
prescribed open room around the compact model core. No assumption
of a small original recovered frame. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveWeakGreenTrap
public import GeneralMultibrot.ActualPrimitiveWeakModelChart
public import GeneralMultibrot.ActualGenericPuzzleJordan
public import GeneralMultibrot.ExternalRaySegmentShrink
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology TauCeti
open scoped Classical
open GeneralMultibrot
open GeneralMultibrot.ExternalRaySegmentShrink
open GeneralMultibrot.ActualGenericPuzzleJordan
open GeneralMultibrot.ActualPrimitiveWeakFrameTrap
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveWeakGreenTrap
namespace GeneralMultibrot.ActualPrimitiveWeakGreenTrapConnectedUp
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- A locally conjugate normalized model yields three nested
Green caps with closure in ANY fixed desired room O. A fourth
slightly larger cap Up is also in O, for the actual chart's
strict return bound. -/
theorem actual_narrow_hybrid_fixed_traps_with_connected_up {d:ℕ}(hd:2≤d){g:ℂ→ℂ}{a:ℂ}
    (ha:a∈multibrotSet d)(J:ℂ≃ₜℂ)
    {K O N:Set ℂ}(hJ:J ''K=filledJuliaSet d a)(hK0:0∈K)(hg0:g 0∈K)
    (hO:IsOpen O)(hKO:K⊆O)(hON:O⊆N)
    (hConj:∀z∈N,J (g z)=criticalIter d a (J z)):
    ∃Q W H Up:Set ℂ,
      IsOpen Q∧IsCompact (closure Q)∧IsJordanCurve (frontier Q)∧closure Q⊆O∧
      IsOpen W∧IsCompact (closure W)∧closure W⊆O∧closure W⊆Q∧
      IsOpen H∧IsPreconnected H∧IsCompact (closure H)∧closure H⊆W∧
      K⊆H∧0∈H∧g 0∈H∧MapsTo g (closure H) Q∧
      MapsTo g (frontier W) (closure Q)ᶜ∧
      IsOpen Up∧IsPreconnected Up∧IsCompact (closure Up)∧closure Q⊆Up∧closure Up⊆O:=by
  obtain ⟨s,hs,hFit⟩:=actual_green_small_closed_cap hd J hJ hO hKO
  let q:=s/2
  let w:=(q+q/(d:ℝ))/2
  let h:=q/(2*(d:ℝ))
  have hd2:2≤(d:ℝ):=by exact_mod_cast hd
  have hdpos:0<(d:ℝ):=by linarith
  have hq:0<q:=half_pos hs
  have hqD:0<q/(d:ℝ):=div_pos hq hdpos
  have hqD_lt:q/(d:ℝ)<q:=(div_lt_iff₀ hdpos).2 (by nlinarith)
  have hh:0<h:=div_pos hq (by positivity)
  have hw:0<w:=by dsimp[w];linarith
  have hwq:w<q:=by dsimp[w];linarith
  have hhw:h<w:=by
    have he:h=(q/(d:ℝ))/2:=by dsimp[h];field_simp <;> ring
    rw[he]
    dsimp[w]
    linarith
  have hhd:(d:ℝ)*h<q:=by
    have he:(d:ℝ)*h=q/2:=by dsimp[h];field_simp <;> ring
    rw[he];exact half_lt_self hq
  have hwd:q<(d:ℝ)*w:=by
    have he:(d:ℝ)*w=((d:ℝ)*q+q)/2:=by dsimp[w];field_simp <;> ring
    rw[he]
    nlinarith
  have hqs:q<s:=half_lt_self hs
  let Q:=cap d a J q
  let W:=cap d a J w
  let H:=cap d a J h
  let Up:=cap d a J s
  obtain ⟨hQo,hQco,hQc,hQJ,hQle,hQfr⟩:=actual_green_cap_geometry hd ha J hq
  obtain ⟨hWo,hWco,hWc,hWJ,hWle,hWfr⟩:=actual_green_cap_geometry hd ha J hw
  obtain ⟨hHo,hHco,hHc,hHJ,hHle,hHfr⟩:=actual_green_cap_geometry hd ha J hh
  obtain ⟨hUo,hUco,hUc,hUJ,hUle,hUfr⟩:=actual_green_cap_geometry hd ha J hs
  have hQO:closure Q⊆O:=fun z hz=>hFit ((hQle hz).trans hqs.le)
  have hWQ:closure W⊆Q:=fun z hz=>(hWle hz).trans_lt hwq
  have hWO:closure W⊆O:=hWQ.trans (subset_closure.trans hQO)
  have hHW:closure H⊆W:=fun z hz=>(hHle hz).trans_lt hhw
  have hKH:K⊆H:=by
    intro z hz
    change height d a J z<h
    have hZ:J z∈filledJuliaSet d a:=hJ ▸ mem_image_of_mem J hz
    change greenPotential d a (J z)<h
    rw[greenPotential_zero_of_mem_filled hd hZ]
    exact hh
  have hStep:∀z∈O,height d a J (g z)=(d:ℝ)*height d a J z:=by
    intro z hz
    unfold height
    rw[hConj z (hON hz),greenPotential_step d hd]
  have hMap:MapsTo g (closure H) Q:=by
    intro z hz
    change height d a J (g z)<q
    rw[hStep z (hWO (subset_closure (hHW hz)))]
    exact (mul_le_mul_of_nonneg_left (hHle hz) hdpos.le).trans_lt hhd
  have hAvoid:MapsTo g (frontier W) (closure Q)ᶜ:=by
    intro z hz hBad
    have hZ:=hStep z (hWO (frontier_subset_closure hz))
    rw[hWfr hz] at hZ
    have he:=hQle hBad
    change height d a J (g z)≤q at he
    rw[hZ] at he
    exact (not_lt_of_ge he) hwd
  exact ⟨Q,W,H,Up,hQo,hQc,hQJ,hQO,hWo,hWc,hWO,hWQ,hHo,hHco,hHc,hHW,
    hKH,hKH hK0,hKH hg0,hMap,hAvoid,hUo,hUco,hUc,fun z hz=>(hQle hz).trans_lt hqs,hUle.trans hFit⟩

end GeneralMultibrot.ActualPrimitiveWeakGreenTrapConnectedUp

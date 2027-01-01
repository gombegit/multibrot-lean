/- Arbitrarily NARROW model traps from the true local hybrid
conjugacy of the normalized limit. All chart caps now fit any
prescribed open room around the compact model core. No assumption
of a small original recovered frame. SOURCE ONLY. -/
module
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
namespace GeneralMultibrot.ActualPrimitiveWeakGreenTrap
set_option autoImplicit false
set_option maxHeartbeats 4000000

def height (d:ℕ)(a:ℂ)(J:ℂ≃ₜℂ)(z:ℂ):ℝ:=greenPotential d a (J z)

def cap (d:ℕ)(a:ℂ)(J:ℂ≃ₜℂ)(r:ℝ):Set ℂ:={z|height d a J z<r}

theorem actual_green_height_continuous {d:ℕ}(hd:2≤d)(a:ℂ)(J:ℂ≃ₜℂ):
    Continuous (height d a J):=
  ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)).comp J.continuous

theorem actual_green_closed_cap_compact {d:ℕ}(hd:2≤d)(a:ℂ)(J:ℂ≃ₜℂ)(r:ℝ):
    IsCompact {z:ℂ|height d a J z≤r}:=by
  have hEq:{z:ℂ|height d a J z≤r}=J.symm ''{w:ℂ|greenPotential d a w≤r}:=by
    ext z
    constructor
    · intro hz
      exact ⟨J z,hz,J.symm_apply_apply z⟩
    · rintro ⟨w,hw,rfl⟩
      change greenPotential d a (J (J.symm w))≤r
      rwa[J.apply_symm_apply]
  rw[hEq]
  exact (compact_dynamical_green_sublevel hd a r).image J.symm.continuous

theorem actual_green_cap_geometry {d:ℕ}(hd:2≤d){a:ℂ}(ha:a∈multibrotSet d)
    (J:ℂ≃ₜℂ){r:ℝ}(hr:0<r):
    IsOpen (cap d a J r)∧IsPreconnected (cap d a J r)∧
      IsCompact (closure (cap d a J r))∧IsJordanCurve (frontier (cap d a J r))∧
      closure (cap d a J r)⊆{z|height d a J z≤r}∧
      frontier (cap d a J r)⊆{z|height d a J z=r}:=by
  let B:=cap d a J r
  let G:=height d a J
  have hG:=actual_green_height_continuous hd a J
  have hBo:IsOpen B:=isOpen_lt hG continuous_const
  have hCl:closure B⊆{z|G z≤r}:=closure_minimal
    (fun z hz=>show G z≤r from le_of_lt hz) (isClosed_le hG continuous_const)
  have hBc:IsCompact (closure B):=(actual_green_closed_cap_compact hd a J r).of_isClosed_subset
    isClosed_closure hCl
  let C:Set ℂ:={w|greenPotential d a w<r}
  have hCJ:=actual_green_cap_jordan hd ha hr
  have hEq:B=J.symm ''C:=by
    ext z
    constructor
    · intro hz;exact ⟨J z,hz,J.symm_apply_apply z⟩
    · rintro ⟨w,hw,rfl⟩
      change greenPotential d a (J (J.symm w))<r
      rwa[J.apply_symm_apply]
  have hBco:IsPreconnected B:=hEq.symm ▸
    hCJ.isConnected.isPreconnected.image _ J.symm.continuous.continuousOn
  have hBfr:frontier B=J.symm ''frontier C:=by
    rw[hEq]
    exact (J.symm.image_frontier C).symm
  have hBJ:IsJordanCurve (frontier B):=hBfr.symm ▸
    hCJ.isJordanCurve_frontier.image J.symm.continuous.continuousOn J.symm.injective.injOn
  have hFr:frontier B⊆{z|G z=r}:=by
    intro z hz
    rw[hBo.frontier_eq] at hz
    exact (hCl hz.1).antisymm (not_lt.1 hz.2)
  exact ⟨hBo,hBco,hBc,hBJ,hCl,hFr⟩

/-- Compact sublevels eventually fit any prescribed room around the
filled set. Proof uses a positive minimum on the compact complement
of the room, not a uniform Hölder assumption or local connectivity. -/
theorem actual_green_small_closed_cap {d:ℕ}(hd:2≤d){a:ℂ}
    (J:ℂ≃ₜℂ){K O:Set ℂ}(hJ:J ''K=filledJuliaSet d a)
    (hO:IsOpen O)(hKO:K⊆O):
    ∃r>0,{z|height d a J z≤r}⊆O:=by
  let G:=height d a J
  have hG:=actual_green_height_continuous hd a J
  let D:Set ℂ:={z|G z≤1}∩Oᶜ
  have hD:IsCompact D:=(actual_green_closed_cap_compact hd a J 1).inter_right hO.isClosed_compl
  have hPos:∀z∈D,0<G z:=by
    intro z hz
    have hnon:0≤G z:=greenPotential_nonneg d hd a (J z)
    by_contra! h
    have he:G z=0:=h.antisymm hnon
    have hzK:J z∈filledJuliaSet d a:=(mem_filledJuliaSet_iff_green hd).2 he
    rw[←hJ] at hzK
    obtain ⟨w,hw,hwz⟩:=hzK
    have hwEq:w=z:=J.injective hwz
    exact hz.2 (hKO (hwEq ▸ hw))
  by_cases hDn:D.Nonempty
  · obtain ⟨u,hu,hmin⟩:=hD.exists_isMinOn hDn hG.continuousOn
    let r:=min 1 (G u/2)
    have hr:0<r:=lt_min (by norm_num) (half_pos (hPos u hu))
    refine ⟨r,hr,?_⟩
    intro z hz
    by_contra hzO
    have hzD:z∈D:=⟨show G z≤1 from (show G z≤r from hz).trans (min_le_left _ _),hzO⟩
    have hn:=hmin hzD
    have hrLt:r<G u:=(min_le_right _ _).trans_lt (half_lt_self (hPos u hu))
    exact (not_lt_of_ge hn) (hz.trans_lt hrLt)
  · refine ⟨1,by norm_num,?_⟩
    intro z hz
    by_contra hzO
    exact hDn ⟨z,hz,hzO⟩

/-- A locally conjugate normalized model yields three nested
Green caps with closure in ANY fixed desired room O. A fourth
slightly larger cap Up is also in O, for the actual chart's
strict return bound. -/
theorem actual_narrow_hybrid_fixed_traps {d:ℕ}(hd:2≤d){g:ℂ→ℂ}{a:ℂ}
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
      IsOpen Up∧IsCompact (closure Up)∧closure Q⊆Up∧closure Up⊆O:=by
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
    change height d a J (g z) ≤ q at he
    rw[hZ] at he
    exact (not_lt_of_ge he) hwd
  exact ⟨Q,W,H,Up,hQo,hQc,hQJ,hQO,hWo,hWc,hWO,hWQ,hHo,hHco,hHc,hHW,
    hKH,hKH hK0,hKH hg0,hMap,hAvoid,hUo,hUc,fun z hz=>(hQle hz).trans_lt hqs,hUle.trans hFit⟩

end GeneralMultibrot.ActualPrimitiveWeakGreenTrap

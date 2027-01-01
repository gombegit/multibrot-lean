/- Smooth compact point interpolation with a flat inner patch. The
actual QC theorem comes from a small C¹ perturbation of identity;
the map is literally a translation near the transported marking. -/
module
public import GeneralMultibrot.RigidityLocalQC
public import GeneralMultibrot.ActualUniformGRTubingQC
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open NoWanderingDomains GeneralMultibrot.RigidityLocalQC
namespace GeneralMultibrot.ActualPrimitiveSmoothMarkedBump
set_option maxHeartbeats 3500000
set_option autoImplicit false

structure Cut (r:ℝ) where
  χ:ℂ→ℝ
  δ:ℝ
  δpos:0<δ
  δle:δ≤r/2
  cd:ContDiff ℝ 1 χ
  inner:∀z,‖z‖≤r/2→χ z=1
  outer:∀z,r≤‖z‖→χ z=0
  small:∀x y:ℂ,dist y x≤δ→∀z,‖fderiv ℝ (fun w=>χ (w-x) • (y-x)) z‖≤1/4

theorem actual_smooth_marked_cut {r:ℝ}(hr:0<r):Nonempty (Cut r):=by
  let χ₀:ContDiffBump (0:ℂ):=⟨r/2,r,by linarith,by linarith⟩
  let χ:ℂ→ℝ:=χ₀
  have hχ:ContDiff ℝ 1 χ:=χ₀.contDiff
  obtain ⟨C,hC⟩:=(hχ.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (χ₀.hasCompactSupport.fderiv ℝ)
  let A:=max 0 C+1
  have hA:0<A:=by dsimp[A];positivity
  have hB:∀z,‖fderiv ℝ χ z‖≤A:=fun z=>(hC z).trans (by dsimp[A];linarith[le_max_right 0 C])
  let δ:=min (r/2) (1/(4*A))
  have hδ:0<δ:=lt_min (half_pos hr) (by positivity)
  refine ⟨⟨χ,δ,hδ,min_le_left _ _,hχ,?_,?_,?_⟩⟩
  · intro z hz
    exact χ₀.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hz)
  · intro z hz
    exact χ₀.zero_of_le_dist (by simpa[χ₀,dist_eq_norm] using hz)
  · intro x y hNear z
    have hDiff:DifferentiableAt ℝ (fun w:ℂ=>χ (w-x)) z:=
      (hχ.differentiable (by norm_num)).differentiableAt.comp z (by fun_prop)
    rw[fderiv_smul_const hDiff]
    have he:fderiv ℝ (fun w:ℂ=>χ (w-x)) z=fderiv ℝ χ (z-x):=by
      simpa only[sub_eq_add_neg] using fderiv_comp_add_right (𝕜:=ℝ) (f:=χ) (-x) (x:=z)
    rw[he,ContinuousLinearMap.norm_smulRight_apply]
    calc
      _≤A*δ:=mul_le_mul (hB _) (by simpa[dist_eq_norm] using hNear) (norm_nonneg _) hA.le
      _≤A*(1/(4*A)):=mul_le_mul_of_nonneg_left (min_le_right _ _) hA.le
      _=1/4:=by field_simp

namespace Cut
variable {r:ℝ}(C:Cut r)

def bump (x y z:ℂ):ℂ:=z+C.χ (z-x) • (y-x)

theorem bump_cont:Continuous (fun q:(ℂ × ℂ) × ℂ=>C.bump q.1.1 q.1.2 q.2):=by
  unfold bump
  exact continuous_snd.add ((C.cd.continuous.comp
    (continuous_snd.sub (continuous_fst.comp continuous_fst))).smul
    ((continuous_snd.comp continuous_fst).sub (continuous_fst.comp continuous_fst)))

theorem bump_qc {x y:ℂ}(hNear:dist y x≤C.δ):
    ∃β:BeltramiCoeff,IsQCAnalytic (C.bump x y) β:=
  qc_smallPerturbation ((C.cd.comp (contDiff_id.sub contDiff_const)).smul contDiff_const) (C.small x y hNear)

theorem bump_off {x y z:ℂ}(h:r≤dist z x):C.bump x y z=z:=by
  simp[bump,C.outer _ (by simpa[dist_eq_norm] using h)]

theorem bump_center {x y:ℂ}(hr:0<r):C.bump x y x=y:=by
  simp[bump,C.inner 0 (by simpa using (half_pos hr).le)]

theorem bump_near_translation {x y:ℂ}(hr:0<r):
    C.bump x y =ᶠ[𝓝 x] fun z=>z+y-x:=by
  filter_upwards[ball_mem_nhds x (half_pos hr)] with z hz
  rw[bump,C.inner (z-x) (by exact (mem_ball_iff_norm.1 hz).le),one_smul]
  ring

theorem bump_near_identity {x y z:ℂ}(h:r<dist z x):
    C.bump x y=ᶠ[𝓝 z] id:=by
  filter_upwards[(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds h] with w hw
  exact C.bump_off (le_of_lt hw)

end Cut
end GeneralMultibrot.ActualPrimitiveSmoothMarkedBump

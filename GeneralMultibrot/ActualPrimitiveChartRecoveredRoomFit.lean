/- Source-only exact compact chart room after actual recovery.
The same moving normalized scale beta=A*Z converts the recovered
physical collar into inclusion of all fixed compact chart sets. -/
module
public import GeneralMultibrot.ActualPrimitiveRecoveredChartStrictReentry
public import GeneralMultibrot.ActualPrimitiveMovingScaleConvergence
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Pointwise
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveMovingScaleConvergence
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
namespace GeneralMultibrot.ActualPrimitiveChartRecoveredRoomFit
set_option maxHeartbeats 2500000

/-- A fixed compact subset of the actual chart center's normalized
central room remains inside the recovered SAME actual source
for all sufficiently large indices. The scale A is literal (not
a new frame choice); Z is the critical value used by recovery. -/
theorem actual_moving_chart_compact_fits_recovered_room
    {d:ℕ}{p:ℕ→ℕ}{c A Z:ℕ→ℂ}{β₀:ℂ}
    (hA:∀j,A j≠0)(hZ:∀j,Z j≠0)(hβ₀:β₀≠0)
    (hβ:Tendsto (fun j=>A j*Z j) atTop (𝓝 β₀))
    {K W:Set ℂ}(hW:IsCompact W){b:ℝ}
    (hWfit:MapsTo (fun z:ℂ=>z/β₀) W (thickening (b*Metric.diam K) K))
    (D:∀j,AdmissibleSource d (p j) (c j))
    (hRoom:∀ᶠ j in atTop,∀x∈(fun z:ℂ=>Z j*z) '' K,
      ball x (b*Metric.diam ((fun z:ℂ=>Z j*z) ''K))⊆(D j).E):
    ∀ᶠ j in atTop,∀z∈W,z/A j∈(D j).E:=by
  let β j:=A j*Z j
  have hβinv:Tendsto (fun j=>(β j)⁻¹) atTop (𝓝 β₀⁻¹):=hβ.inv₀ hβ₀
  have hMap:MapsTo (fun z:ℂ=>β₀⁻¹*z) W (thickening (b*Metric.diam K) K):=by
    intro z hz
    simpa only[div_eq_mul_inv,mul_comm z β₀⁻¹] using hWfit hz
  have hComp:=actual_moving_scale_compact_source hβinv isOpen_thickening hW hMap
  filter_upwards[hComp,hRoom] with j hj hRoomj z hz
  have hz':z/β j∈thickening (b*Metric.diam K) K:=by
    simpa only[div_eq_mul_inv,mul_comm z (β j)⁻¹] using hj hz
  obtain ⟨k,hk,hDist⟩:=Metric.mem_thickening_iff.1 hz'
  have hImage:Z j*k∈(fun z:ℂ=>Z j*z) '' K:=mem_image_of_mem _ hk
  have he:Z j*(z/β j)=z/A j:=by
    dsimp[β]
    field_simp [hA j,hZ j]
  have hD:Metric.diam ((fun z:ℂ=>Z j*z) ''K)=‖Z j‖*Metric.diam K:=by
    change Metric.diam (Z j • K)=_
    rw[diam_smul₀]
  have hMem:z/A j∈ball (Z j*k) (b*Metric.diam ((fun z:ℂ=>Z j*z) ''K)):=by
    rw[mem_ball,←he,dist_eq_norm,←mul_sub,norm_mul,hD,←dist_eq_norm]
    calc
      ‖Z j‖*dist (z/β j) k<‖Z j‖*(b*Metric.diam K):=
        mul_lt_mul_of_pos_left hDist (norm_pos_iff.2 (hZ j))
      _=b*(‖Z j‖*Metric.diam K):=by ring
  exact hRoomj _ hImage hMem

/-- The strict scaled return bound follows from actual recovered
target diameter and nonzero physical A,Z, together with any fixed
cap above the limiting normalized target-scale bound. -/
theorem actual_recovered_chart_cap_eventual {A Z:ℕ→ℂ}{β₀:ℂ}
    (hβ:Tendsto (fun j=>A j*Z j) atTop (𝓝 β₀))
    {K:Set ℂ}{C L:ℝ}(hL:‖β₀‖*(C*Metric.diam K)<L/2):
    ∀ᶠ j in atTop,
      ‖A j‖*(C*Metric.diam ((fun z:ℂ=>Z j*z) ''K))<L/2:=by
  have hT:Tendsto (fun j=>‖A j*Z j‖*(C*Metric.diam K)) atTop
      (𝓝 (‖β₀‖*(C*Metric.diam K))):=hβ.norm.mul_const _
  filter_upwards[hT.eventually_lt_const hL] with j hj
  have hD:Metric.diam ((fun z:ℂ=>Z j*z) ''K)=‖Z j‖*Metric.diam K:=by
    change Metric.diam (Z j • K)=_
    rw[diam_smul₀]
  rw[hD]
  calc
    ‖A j‖*(C*(‖Z j‖*Metric.diam K))=‖A j*Z j‖*(C*Metric.diam K):=by rw[norm_mul];ring
    _<L/2:=hj

end GeneralMultibrot.ActualPrimitiveChartRecoveredRoomFit

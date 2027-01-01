/- Actual local physical chart joint limit uses the same fixed
recentered target coordinates, not convergence of arbitrary chosen
global QC extensions of those charts. -/
module
public import GeneralMultibrot.ActualGRPhysicalGlobalHybrid
public import GeneralMultibrot.ActualPrimitivePositiveRayChartJointLimit
public import GeneralMultibrot.ActualGRFixedChartMotion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualGRFixedChartMotion GeneralMultibrot.ActualBasinBlaschke
open GeneralMultibrot.CriticalValueBlaschkeMotion GeneralMultibrot.ActualPrimitiveMatingJointLimits
namespace GeneralMultibrot.ActualPrimitivePhysicalChartLocalJoint
set_option maxHeartbeats 1800000

/-- Recentered physical inverse chart converges jointly to the
original reference chart on its true open target. -/
theorem actual_recentered_target_inverse_joint {d p:ℕ}{c₀:ℂ}{V:Set ℂ}(hV:IsOpen V)
    (D:DiskCoordinates V (orbitPoint d c₀ 0 p))
    {c:ℕ→ℂ}(hc:Tendsto c atTop (𝓝 c₀)){z:ℂ}(hz:z∈V):
    Joint (fun j=>movingTargetΨ D (c j)) D.ψ z:=by
  have hbase:orbitPoint d c₀ 0 p∈V:=by rw[←D.φ0];exact D.φb.mapsTo (mem_ball_self one_pos)
  let v:ℂ→ℂ:=fun c=>D.ψ (orbitPoint d c 0 p)
  have hv0:v c₀=0:=D.ψ0
  have hF:ContinuousAt (fun c:ℂ=>orbitPoint d c 0 p) c₀:=
    (continuous_orbitPoint_joint d p).continuousAt.comp (continuous_id.continuousAt.prodMk continuousAt_const)
  have hv:ContinuousAt v c₀:=
    (D.ψd.continuousOn.continuousAt (hV.mem_nhds hbase)).comp (f:=fun c:ℂ=>orbitPoint d c 0 p) hF
  have hZ:ContinuousAt D.ψ z:=D.ψd.continuousOn.continuousAt (hV.mem_nhds hz)
  have h₁:ContinuousAt (fun q:ℂ × ℂ=>v q.1) (c₀,z):=hv.comp (x:=(c₀,z)) (f:=Prod.fst) (g:=v) continuous_fst.continuousAt
  have h₂:ContinuousAt (fun q:ℂ × ℂ=>D.ψ q.2) (c₀,z):=hZ.comp (x:=(c₀,z)) (f:=Prod.snd) (g:=D.ψ) continuous_snd.continuousAt
  have hP:=m_continuousAt h₁ h₂ (by rw[hv0,norm_zero];norm_num) (mem_ball_zero_iff.1 (D.ψb.mapsTo hz))
  have hT:=hP.tendsto.comp ((hc.comp tendsto_fst).prodMk_nhds (show Tendsto (Prod.snd:ℕ × ℂ→ℂ) (atTop×ˢ𝓝 z) (𝓝 z) from tendsto_snd))
  change Tendsto (fun q:ℕ × ℂ=>movingTargetΨ D (c q.1) q.2) (atTop×ˢ𝓝 z) (𝓝 (movingTargetΨ D c₀ z)) at hT
  have he:movingTargetΨ D c₀ z=D.ψ z:=by
    unfold movingTargetΨ
    rw[D.ψ0]
    simp[ActualBasinBlaschke.m]
  rwa[he] at hT

/-- A joint limit of the actual normalized sewn charts transfers to
the actual physical charts on one common compactly interior
neighborhood, since they agree literally there. -/
theorem actual_physical_hybrid_chart_joint_on_common_room {d p:ℕ}{c₀:ℂ}{V O:Set ℂ}
    (hV:IsOpen V)(D:DiskCoordinates V (orbitPoint d c₀ 0 p))
    (hO:IsOpen O)(hOV:O⊆V){c:ℕ→ℂ}(hc:Tendsto c atTop (𝓝 c₀))
    {J S:ℕ→ℂ→ℂ}{S₀:ℂ→ℂ}(hS:∀w,Joint S S₀ w)
    {L:ℕ→Set ℂ}(hRoom:∀ᶠ j in atTop,O⊆L j)
    (hForm:∀j,EqOn (J j) (S j∘movingTargetΨ D (c j)) (L j)):
    ∀z∈O,Joint J (S₀∘D.ψ) z:=by
  intro z hz
  have hT:=actual_recentered_target_inverse_joint hV D hc (hOV hz)
  have hJoint: Tendsto (fun q:ℕ × ℂ=>S q.1 (movingTargetΨ D (c q.1) q.2))
      (atTop×ˢ𝓝 z) (𝓝 (S₀ (D.ψ z))):=(hS (D.ψ z)).at tendsto_fst hT
  apply hJoint.congr'
  filter_upwards[tendsto_fst.eventually hRoom,tendsto_snd.eventually (hO.mem_nhds hz)] with q hroom hq
  exact (hForm q.1 (hroom hq)).symm

end GeneralMultibrot.ActualPrimitivePhysicalChartLocalJoint

/- Actual moving source embeddings in the same fixed recentered
target converge on the unit disk, and every compact subset of the
genuine limiting physical source lies in the moving actual sources
eventually. No choice of a generic normalized cap. -/
module
public import GeneralMultibrot.ActualPrimitivePhysicalChartLocalJoint
public import GeneralMultibrot.ActualPrimitivePowerInverseRecovery
public import GeneralMultibrot.ActualPrimitiveMovingScaleConvergence
public import GeneralMultibrot.ActualGRMovingEmbedding
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualGRFixedChartMotion GeneralMultibrot.ActualBasinBlaschke
open GeneralMultibrot.CriticalValueBlaschkeMotion GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitivePowerInverseRecovery
namespace GeneralMultibrot.ActualPrimitiveMovingSourceCommonRoom
set_option maxHeartbeats 2300000

theorem actual_moving_target_forward_joint {d p:ℕ}{c₀:ℂ}{V:Set ℂ}(hV:IsOpen V)
    (D:DiskCoordinates V (orbitPoint d c₀ 0 p))
    {c:ℕ→ℂ}(hc:Tendsto c atTop (𝓝 c₀)){w:ℂ}(hw:w∈ball 0 1):
    Joint (fun j=>movingTargetΦ D (c j)) D.φ w:=by
  have hb:orbitPoint d c₀ 0 p∈V:=by rw[←D.φ0];exact D.φb.mapsTo (mem_ball_self one_pos)
  let v:ℂ→ℂ:=fun c=>D.ψ (orbitPoint d c 0 p)
  have hv0:v c₀=0:=D.ψ0
  have hv:ContinuousAt v c₀:=
    (D.ψd.continuousOn.continuousAt (hV.mem_nhds hb)).comp_of_eq
      ((continuous_orbitPoint_joint d p).continuousAt.comp (continuous_id.continuousAt.prodMk continuousAt_const)) rfl
  have hA:Tendsto (fun q:ℕ × ℂ=>-(v (c q.1))) (atTop×ˢ𝓝 w) (𝓝 (0:ℂ)):=by
    simpa only[hv0,neg_zero] using! (hv.tendsto.comp (hc.comp (show Tendsto (Prod.fst:ℕ × ℂ→ℕ) (atTop×ˢ𝓝 w) atTop from tendsto_fst))).neg
  have hB:Tendsto (fun q:ℕ × ℂ=>q.2) (atTop×ˢ𝓝 w) (𝓝 w):=tendsto_snd
  have he:ActualBasinBlaschke.m (0:ℂ) w=w:=by simp[ActualBasinBlaschke.m]
  have hM:Tendsto (fun q:ℕ × ℂ=>ActualBasinBlaschke.m (-(v (c q.1))) q.2) (atTop×ˢ𝓝 w) (𝓝 w):=by
    have hh:=m_continuousAt (continuous_fst.continuousAt (x:=((0:ℂ),w))) continuous_snd.continuousAt
      (by simp) (mem_ball_zero_iff.1 hw)
    simpa only[he] using! hh.tendsto.comp (hA.prodMk_nhds hB)
  exact (D.φd.continuousOn.continuousAt (isOpen_ball.mem_nhds hw)).tendsto.comp hM

theorem actual_moving_source_common_compact
    {d p:ℕ}{c₀:ℂ}{V:Set ℂ}(hV:IsOpen V)(D:DiskCoordinates V (orbitPoint d c₀ 0 p))
    {c:ℕ→ℂ}(hc:Tendsto c atTop (𝓝 c₀))
    (hf:∀j,orbitPoint d (c j) 0 p∈V)
    {m:ℕ→ℂ→ℂ}{m₀:ℂ→ℂ}
    (hm:∀j,DifferentiableOn ℂ (m j) (ball 0 1))(hmi:∀j,InjOn (m j) (ball 0 1))
    (hm₀:DifferentiableOn ℂ m₀ (ball 0 1))(hm₀i:InjOn m₀ (ball 0 1))
    (hMap:∀j,MapsTo (m j) (ball 0 1) (ball 0 1))(hMap₀:MapsTo m₀ (ball 0 1) (ball 0 1))
    (hConv:TendstoLocallyUniformlyOn m m₀ atTop (ball 0 1)):
    let f:=fun j=>(recenterDiskCoordinates D (hf j)).φ∘m j
    let f₀:=D.φ∘m₀
    TendstoLocallyUniformlyOn f f₀ atTop (ball 0 1)∧
      ∀K:Set ℂ,IsCompact K→K⊆f₀ ''ball 0 1→∀ᶠ j in atTop,K⊆f j ''ball 0 1:=by
  dsimp only
  let B:Set ℂ:=ball 0 1
  let f:=fun j=>(recenterDiskCoordinates D (hf j)).φ∘m j
  let f₀:=D.φ∘m₀
  have hfD(j:ℕ):DifferentiableOn ℂ (f j) B:=
    (recenterDiskCoordinates D (hf j)).φd.comp (hm j) (hMap j)
  have hfI(j:ℕ):InjOn (f j) B:=
    (recenterDiskCoordinates D (hf j)).φb.injOn.comp (hmi j) (hMap j)
  have hf₀D:DifferentiableOn ℂ f₀ B:=D.φd.comp hm₀ hMap₀
  have hf₀I:InjOn f₀ B:=D.φb.injOn.comp hm₀i hMap₀
  have hJoint(z:ℂ)(hz:z∈B):Joint f f₀ z:=by
    have hM:=GeneralMultibrot.ActualPrimitiveMovingScaleConvergence.actual_joint_of_locally_uniform_on_open
      isOpen_ball hm₀.continuousOn hConv z hz
    have hT:=actual_moving_target_forward_joint hV D hc (hMap₀ hz)
    exact hT.at tendsto_fst hM
  have hLocal:=actual_joint_local_on hf₀D.continuousOn hJoint
  refine ⟨hLocal,?_⟩
  intro K hK hSub
  let C:=invFunOn f₀ B ''K
  have hC:IsCompact C:=hK.image_of_continuousOn
    ((hf₀D.invFunOn isOpen_ball hf₀I).continuousOn.mono hSub)
  have hCB:C⊆B:=by rintro _ ⟨z,hz,rfl⟩;exact invFunOn_mem (hSub hz)
  have hContain:=actual_inverse_factor_compact_image isOpen_ball hC hCB hfD hfI hf₀D hf₀I hLocal
  have hEq:f₀ ''C=K:=by
    rw[image_image]
    exact (show EqOn (f₀∘invFunOn f₀ B) id K from fun z hz=>invFunOn_eq (hSub hz)).image_eq_self
  exact hContain.mono fun j hj=>hEq ▸ hj

end GeneralMultibrot.ActualPrimitiveMovingSourceCommonRoom

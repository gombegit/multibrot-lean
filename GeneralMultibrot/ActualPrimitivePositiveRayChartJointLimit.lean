/- Actual moving original mark, true model Böttcher coordinates, and
compact positive-height interval convergence. This only uses a
joint QC-chart limit on the original physical plane. It does not
claim that the limiting chart is hybrid. -/
module
public import GeneralMultibrot.ActualPrimitiveInvariantAccessPhaseStable
public import GeneralMultibrot.ActualPrimitiveMatingJointLimits
public import GeneralMultibrot.ActualPrimitiveBoundaryMatingLimit
public import GeneralMultibrot.ActualLogRayAnalytic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualLogRayAnalytic
open GeneralMultibrot.ActualPrimitiveInvariantAccessPhaseStable
namespace GeneralMultibrot.ActualPrimitivePositiveRayChartJointLimit
set_option maxHeartbeats 2700000

theorem actual_moving_mark_positive_ray_joint {d:ℕ}(hd:2≤d){c:ℕ→ℂ}{c₀:ℂ}
    (hc₀:c₀∈multibrotSet d)(hc:Tendsto c atTop (𝓝 c₀))
    {u:ℂ}(hu:‖u‖=1){s:ℝ}(hs:0<s):
    Tendsto (fun q:ℕ×ℝ=>rayPt (fun p=>globalChi d hd p.1 p.2) (c q.1) u q.2)
      (atTop×ˢ𝓝 s) (𝓝 (rayPt (fun p=>globalChi d hd p.1 p.2) c₀ u s)):=by
  have hDom:(c₀,(Real.exp s:ℂ)*u)∈dynamicalRound d:=ray_target hd hc₀ hu hs
  have hO:IsOpen (dynamicalRound d):=by
    unfold dynamicalRound
    exact isOpen_lt ((continuous_greenPotential d hd).comp (continuous_fst.prodMk continuous_const)).rexp continuous_snd.norm
  have hA:Tendsto (fun q:ℕ×ℝ=>c q.1) (atTop×ˢ𝓝 s) (𝓝 c₀):=hc.comp tendsto_fst
  have hB:Tendsto (fun q:ℕ×ℝ=>(Real.exp q.2:ℂ)*u) (atTop×ˢ𝓝 s) (𝓝 ((Real.exp s:ℂ)*u)):=
    (show Continuous (fun t:ℝ=>(Real.exp t:ℂ)*u) by fun_prop).continuousAt.tendsto.comp tendsto_snd
  exact ((globalChart d hd).chi_cont.continuousAt (hO.mem_nhds hDom)).tendsto.comp (hA.prodMk_nhds hB)

/-- The true Böttcher image of a moving positive-height physical ray
segment converges uniformly to the literal model image along a
subsequence for which the charts converge jointly. -/
theorem actual_moving_mark_model_phi_uniform {d:ℕ}(hd:2≤d)
    {c a:ℕ→ℂ}{c₀ a₀:ℂ}(hc₀:c₀∈multibrotSet d)(ha₀:a₀∈multibrotSet d)
    (hc:Tendsto c atTop (𝓝 c₀))(ha:Tendsto a atTop (𝓝 a₀))
    {J:ℕ→ℂ→ℂ}{J₀:ℂ→ℂ}(hJ₀:Continuous J₀)
    {u:ℂ}(hu:‖u‖=1){s t:ℝ}(hs:0<s)
    (hJ:∀h∈Icc s t,Joint J J₀ (rayPt (fun p=>globalChi d hd p.1 p.2) c₀ u h))
    (hExt:∀h∈Icc s t,J₀ (rayPt (fun p=>globalChi d hd p.1 p.2) c₀ u h)∉filledJuliaSet d a₀):
    TendstoUniformlyOn (fun j h=>globalPhi d hd (a j)
      (J j (rayPt (fun p=>globalChi d hd p.1 p.2) (c j) u h)))
      (fun h=>globalPhi d hd a₀ (J₀ (rayPt (fun p=>globalChi d hd p.1 p.2) c₀ u h)))
      atTop (Icc s t):=by
  let I:=Icc s t
  let R:=fun c h=>rayPt (fun p=>globalChi d hd p.1 p.2) c u h
  let F:=fun j h=>globalPhi d hd (a j) (J j (R (c j) h))
  let G:=fun h=>globalPhi d hd a₀ (J₀ (R c₀ h))
  have hDom(h:ℝ)(hh:h∈I):(a₀,J₀ (R c₀ h))∈dynamicalDomain d:=by
    change greenPotential d a₀ 0<greenPotential d a₀ (J₀ (R c₀ h))
    rw[greenPotential_zero_of_mem hd ha₀]
    exact greenPotential_pos_of_not_mem_filled hd (hExt h hh)
  have hPhi:ContinuousOn G I:=by
    have hRc:ContinuousOn (R c₀) (Ioi 0):=continuousOn_ray hd (globalChart d hd) hc₀ hu
    have hC:ContinuousOn (fun h=> (a₀,J₀ (R c₀ h))) I:=
      continuousOn_const.prodMk (hJ₀.comp_continuousOn (hRc.mono fun h hh=>hs.trans_le hh.1))
    exact (globalChart d hd).phi_cont.comp hC hDom
  have hJoint(h:ℝ)(hh:h∈I):Tendsto (fun q:ℕ×ℝ=>F q.1 q.2) (atTop×ˢ𝓝 h) (𝓝 (G h)):=by
    have hRay:=actual_moving_mark_positive_ray_joint hd hc₀ hc hu (hs.trans_le hh.1)
    have hJRay: Tendsto (fun q:ℕ×ℝ=>J q.1 (R (c q.1) q.2))
        (atTop×ˢ𝓝 h) (𝓝 (J₀ (R c₀ h))):=(hJ h hh).at tendsto_fst hRay
    have haPair:Tendsto (fun q:ℕ×ℝ=>a q.1) (atTop×ˢ𝓝 h) (𝓝 a₀):=ha.comp tendsto_fst
    have hPair:=haPair.prodMk_nhds hJRay
    exact ((globalChart d hd).phi_cont.continuousAt
      ((open_actual_dynamicalDomain hd).mem_nhds (hDom h hh))).tendsto.comp hPair
  change TendstoUniformlyOn F G atTop I
  rw[←tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro h hh
  have h₁:Tendsto (fun q:ℕ×ℝ=>G q.2) (atTop×ˢ𝓝[I] h) (𝓝 (G h)):=
    (hPhi h hh).tendsto.comp tendsto_snd
  have h₂ : Tendsto (fun q : ℕ × ℝ => F q.1 q.2) (atTop ×ˢ 𝓝[I] h) (𝓝 (G h)) := (hJoint h hh).mono_left (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
  exact (h₁.prodMk h₂).mono_right (nhds_prod_eq.symm.le.trans (nhds_le_uniformity _))

end GeneralMultibrot.ActualPrimitivePositiveRayChartJointLimit

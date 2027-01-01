/- Generic boundary arm and fixed PLY rotation obstruction at a
physical parabolic base endpoint. The boundary bumping argument
adapts MLC/SepA.lean (Kurik, pinned reference, Apache-2.0). -/
module
public import GeneralMultibrot.ContinuumBadSet
public import GeneralMultibrot.ActualGlobalPLY
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
open GeneralMultibrot
namespace GeneralMultibrot.ActualRootBoundaryArm

theorem actual_boundary_arm {K:Set ℂ}{r b:ℂ}{ε:ℝ}
    (hK:IsCompact K)(hC:IsPreconnected K)(hr:r∈K)(hb:b∈K)
    (hbr:b≠r)(hε:0<ε):
    ∃ E⊆K\{r},E⊆ball r ε∧IsPreconnected E∧r∈closure E:=by
  have hd:0<dist b r:=dist_pos.2 hbr
  obtain ⟨ρ,h0,hρε,hρb⟩:∃ρ:ℝ,0<ρ∧ρ<ε∧ρ≤dist b r:=
    ⟨min (ε/2) (dist b r),lt_min (by positivity) hd,
      (min_le_left _ _).trans_lt (by linarith),min_le_right _ _⟩
  obtain ⟨K₁,h1,h2,h3,h4,h5,c₀,h6,h7⟩:=WholeCopy.bump hK hC
    (u:=fun z:ℂ=>dist z r) (by fun_prop) hr hb (ρ:=ρ)
    (by simp [h0.le]) hρb
  refine ⟨connectedComponentIn (K₁\{r}) c₀,fun z hz=>?_,fun z hz=>?_,
    isPreconnected_connectedComponentIn,?_⟩
  · have h:=connectedComponentIn_subset _ _ hz
    exact ⟨h1 h.1,h.2⟩
  · exact (h5 z (connectedComponentIn_subset _ _ hz).1).trans_lt hρε
  · rw [Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨σ,s0,s1,s2⟩:∃σ:ℝ,0<σ∧σ<δ∧σ≤ρ:=
      ⟨min (δ/2) ρ,lt_min (by positivity) h0,
        (min_le_left _ _).trans_lt (by linarith),min_le_right _ _⟩
    obtain ⟨K₂,k1,-,k3,k4,k5,c₁,k6,k7⟩:=WholeCopy.bump h2 h3
      (u:=fun z:ℂ=> -dist z r) (by fun_prop) h6 h4 (ρ:= -σ)
      (by simp only [h7];linarith) (by simp only [dist_self];linarith)
    have hs:K₂⊆connectedComponentIn (K₁\{r}) c₀:=
      k3.subset_connectedComponentIn k4 fun z hz=>⟨k1 hz,fun h=>by
        have H:=k5 z hz
        simp only [mem_singleton_iff.1 h,dist_self] at H
        linarith⟩
    exact ⟨c₁,hs k6,by rw [dist_comm];linarith⟩

/-- A fixed nontrivial rational rotation logarithmic disk cannot
have multipliers approaching 1. No choice of logarithm at the
limit and no continuous branch of logarithm are needed. -/
theorem actual_fixed_rotation_PLY_obstruction {F:Filter ℂ}[F.NeBot]
    {m L:ℂ→ℂ}{η:ℂ}{C:ℝ}(hη:exp η≠1)
    (h1:∀ᶠc in F,exp (L c)=m c∧‖L c-η‖^2≤C*(L c).re)
    (hm:Tendsto m F (𝓝 1)):False:=by
  have hre:Tendsto (fun c=>C*(L c).re) F (𝓝 0):=by
    have h2:Tendsto (fun c=>C*Real.log ‖m c‖) F
        (𝓝 (C*Real.log ‖(1:ℂ)‖)):=(hm.norm.log (by simp)).const_mul C
    rw [norm_one,Real.log_one,mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [h1] with c hc
    rw [←hc.1,norm_exp,Real.log_exp]
  have hL:Tendsto L F (𝓝 η):=by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have H:Tendsto (fun c=>‖L c-η‖^2) F (𝓝 0):=
      squeeze_zero' (.of_forall fun _=>sq_nonneg _) (h1.mono fun c hc=>hc.2) hre
    have H':=H.sqrt
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using H'
  exact hη (tendsto_nhds_unique
    (((continuous_exp.tendsto _).comp hL).congr' (h1.mono fun c hc=>hc.1)) hm)

end GeneralMultibrot.ActualRootBoundaryArm

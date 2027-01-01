/- McMullen's connectedness principle specialized to a genuine
unicritical model in a compact full ambient carrier. The proof
uses the actual local dynamics only below a fixed strictly positive
Green height; no global straightening of the ambient carrier. -/
module
public import GeneralMultibrot.ActualPrimitiveModelPuncturedChart
public import GeneralMultibrot.ActualPrimitiveRoundSectorPropagation
public import GeneralMultibrot.ActualPuzzleHeightIndependence
public import GeneralMultibrot.UnboundedActualPeriodicAngle
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualPuzzleHeightIndependence
open GeneralMultibrot.UnboundedActualPeriodicAngle
open GeneralMultibrot.ActualPrimitiveDisconnectedIntersectionCap
open GeneralMultibrot.ActualPrimitiveModelPuncturedChart
open GeneralMultibrot.ActualPrimitiveRoundSectorPropagation
namespace GeneralMultibrot.ActualPrimitiveModelConnectednessPrinciple
set_option maxHeartbeats 3500000

theorem actual_model_connected_intersection {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {C L:Set ℂ}(hC:IsCompact C)(hCf:IsPreconnected Cᶜ)
    (hL:IsCompact L)(hLc:IsPreconnected L)(hLf:IsPreconnected Lᶜ)
    (hKC:filledJuliaSet d y⊆C)(hLC:L⊆C)
    (hFront:frontier (filledJuliaSet d y)⊆frontier C)
    {h:ℝ}(hh:0<h)
    (hDynamics:∀z∈C,greenPotential d y z<h→criticalIter d y z∈C):
    IsPreconnected (filledJuliaSet d y∩L):=by
  by_contra hBad
  let K:=filledJuliaSet d y
  let f:ℂ→ℂ:=fun w=>globalChi d hd y w⁻¹
  let ψ:ℂ→ℂ:=fun z=>(globalPhi d hd y z)⁻¹
  obtain ⟨hf,hi,hImg,hψ,hInv,hBound,δ,hδ,hAway⟩:=actual_model_inverse_disk_data hd hy hC
  have hK:IsCompact K:=isCompact_filledJuliaSet hd y
  have hKc:IsPreconnected K:=(connected_filledJulia_and_boundary hd hy).1.isPreconnected
  obtain ⟨ζ,ρ,hζ,hρ,hρhalf,hCap⟩:=actual_disconnected_intersection_round_cap
    hK hL hKc hLc hLf hC.isBounded hCf hKC hLC hBad
    hf hi hImg hψ hInv hBound hδ hAway
  obtain ⟨θ₀,hθ₀⟩:=exists_real_angle hζ
  let w:ℝ×ℝ→ℂ:=fun u=>(Real.exp (-u.1):ℂ)*phaseAngle u.2
  have hwC:Continuous w:=by unfold w phaseAngle;fun_prop
  have hw0:w (0,θ₀)=ζ:=by simp [w,hθ₀]
  obtain ⟨ε,hε,hδW⟩:=Metric.continuousAt_iff.1
    (hwC.continuousAt (x:=(0,θ₀))) ρ hρ
  let Q:ℝ→ℝ→ℂ:=fun t θ=>rayPt (fun p=>globalChi d hd p.1 p.2) y (phaseAngle (-θ)) t
  have hQ(t θ:ℝ):f (w (t,θ))=Q t θ:=by
    change globalChi d hd y (((Real.exp (-t):ℂ)*phaseAngle θ)⁻¹)=
      globalChi d hd y ((Real.exp t:ℂ)*phaseAngle (-θ))
    congr 1
    rw [mul_inv_rev,phaseAngle_neg,Real.exp_neg,Complex.ofReal_inv,inv_inv,mul_comm]
  have hG(t θ:ℝ)(ht:0<t):greenPotential d y (Q t θ)=t:=
    ray_green hd (globalChart d hd) hy (norm_phaseAngle _) ht
  have hPeriod(t θ:ℝ)(k:ℤ):Q t (θ+k)=Q t θ:=by
    change globalChi d hd y ((Real.exp t:ℂ)*phaseAngle (-(θ+(k:ℝ))))=
      globalChi d hd y ((Real.exp t:ℂ)*phaseAngle (-θ))
    rw [show -(θ+(k:ℝ))=-θ+((-k:ℤ):ℝ) by push_cast;ring,phaseAngle_add_int]
  have hStep(t θ:ℝ)(ht:0<t)(htH:t<h)(htC:Q t θ∈C):Q ((d:ℝ)*t) ((d:ℝ)*θ)∈C:=by
    have he:criticalIter d y (Q t θ)=Q ((d:ℝ)*t) ((d:ℝ)*θ):=by
      change criticalIter d y (rayPt (fun p=>globalChi d hd p.1 p.2) y (phaseAngle (-θ)) t)=_
      rw [map_ray hd (globalChart d hd) hy (norm_phaseAngle _) ht,←phaseAngle_pow]
      change rayPt (fun p=>globalChi d hd p.1 p.2) y (phaseAngle ((d:ℝ)*(-θ))) ((d:ℝ)*t)=
        rayPt (fun p=>globalChi d hd p.1 p.2) y (phaseAngle (-((d:ℝ)*θ))) ((d:ℝ)*t)
      rw [mul_neg]
    rw [←he]
    exact hDynamics _ htC ((hG t θ ht).symm ▸ htH)
  have hSector(t θ:ℝ)(ht:0<t)(htε:t<ε)(hθL:θ₀-ε<θ)(hθR:θ<θ₀+ε):Q t θ∈C:=by
    have hwDisk:w (t,θ)∈Disk:=by
      have hn:‖w (t,θ)‖=Real.exp (-t):=by
        simp [w,norm_phaseAngle,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Complex.norm_exp]
      refine ⟨mem_ball_zero_iff.2 (hn.trans_lt (Real.exp_lt_one_iff.2 (by linarith))),?_⟩
      exact norm_pos_iff.mp (hn.symm ▸ Real.exp_pos _)
    have hwBall:w (t,θ)∈ball ζ ρ:=by
      have he:dist ((t,θ):ℝ×ℝ) (0,θ₀)<ε:=by
        rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_pos ht]
        exact ⟨htε,abs_lt.2 ⟨by linarith,by linarith⟩⟩
      exact mem_ball.2 (hw0 ▸ hδW he)
    exact hQ t θ ▸ hCap ⟨w (t,θ),⟨hwDisk,hwBall⟩,rfl⟩
  have hFull:{z:ℂ|greenPotential d y z<h}⊆C:=by
    intro z hz
    by_cases hk:z∈K
    · exact hKC hk
    · have ht:=greenPotential_pos_of_not_mem_filled hd hk
      obtain ⟨θ,hθ⟩:=exists_real_angle (actualExternalPhase_norm hd hy ht)
      have he:Q (greenPotential d y z) (-θ)=z:=by
        change rayPt (fun p=>globalChi d hd p.1 p.2) y (phaseAngle (-(-θ))) (greenPotential d y z)=z
        rw [neg_neg,hθ]
        exact actualExternalPhase_recovers hd hy ht
      exact he ▸ actual_round_sector_propagation hd hh hε hε hPeriod hStep hSector ht hz (-θ)
  have hO:IsOpen {z:ℂ|greenPotential d y z<h}:=isOpen_lt
    ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const
  have hKI:K⊆interior C:=by
    intro z hz
    exact mem_interior.2 ⟨_,hFull,hO,by
      change greenPotential d y z<h;rw [greenPotential_zero_of_mem_filled hd hz];exact hh⟩
  have hKne:K.Nonempty:=(connected_filledJulia_and_boundary hd hy).1.nonempty
  have hKproper:K≠univ:=fun hh=>NormedSpace.unbounded_univ ℝ ℂ (hh ▸ hK.isBounded)
  obtain ⟨z,hz⟩:=nonempty_frontier_iff.mpr ⟨hKne,hKproper⟩
  exact (hFront hz).2 (hKI (hK.isClosed.closure_subset hz.1))

end GeneralMultibrot.ActualPrimitiveModelConnectednessPrinciple

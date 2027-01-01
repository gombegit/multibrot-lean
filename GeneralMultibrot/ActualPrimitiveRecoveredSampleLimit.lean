/- Compact actual near-class sample limit from the genuine original
normalized polynomial sequence. The limit has the literal virtual
hybrid compactum as its entire filled set. Escaping original samples
are permitted; no connected actual fill at the approximants. -/
module
public import GeneralMultibrot.ActualPrimitiveRecoverySampleData
public import GeneralMultibrot.ActualPrimitiveJetFreeFrameLimit
public import GeneralMultibrot.ActualPrimitiveJetFreeCoreFill
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveMeasuredRecoverySample
open GeneralMultibrot.ActualPrimitiveRecoveryFrameLimitCore
open GeneralMultibrot.ActualPrimitiveJetFreeFrameLimit
open GeneralMultibrot.ActualPrimitiveJetFreeCoreFill
namespace GeneralMultibrot.ActualPrimitiveRecoveredSampleLimit
set_option maxHeartbeats 2800000

theorem actual_recovered_samples_limit {ι:Type*}(l:Ultrafilter ι)
    {d:ℕ}(hd:2≤d){p:ι→ℕ}{c Z a₀:ι→ℂ}{K:Set ℂ}{b B ρ r:ℝ}
    (hb:0<b)(hρ:ρ<1)(hr:r<1)
    (hSamples:∀ᶠ j in l,Nonempty (Sample d (p j) (c j) (Z j) (a₀ j) K b B ρ r))
    {O:Set ℂ}{G:ℂ→ℂ}(hO:IsOpen O)(hG:ContinuousOn G O)(hKO:K⊆O)
    (hConv:TendstoLocallyUniformlyOn (fun j z=>(criticalIter d (c j))^[p j] (Z j*z)/Z j) G l O)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)(hK0:0∈K)
    {a:ℂ}{J:ℂ≃ₜℂ}(hJ0:J 0=0)(hJ:J ''K=filledJuliaSet d a)
    (hConj:∀z∈K,J (G z)=criticalIter d a (J z)):
    ∃P:ℂ→ℂ,∃L:RecoveryFrame d P,
      K⊆L.U∧K⊆L.source.φ ''closedBall (0:ℂ) r∧
      fill L=K∧EqOn P G (L.U∩O):=by
  classical
  let f:ι→ℂ→ℂ:=fun j=>if h:Nonempty (Sample d (p j) (c j) (Z j) (a₀ j) K b B ρ r)
    then (Classical.choice h).f else 0
  let g:ι→ℂ→ℂ:=fun j=>if h:Nonempty (Sample d (p j) (c j) (Z j) (a₀ j) K b B ρ r)
    then (Classical.choice h).g else 0
  let ω:ι→ℂ:=fun j=>if h:Nonempty (Sample d (p j) (c j) (Z j) (a₀ j) K b B ρ r)
    then (Classical.choice h).ω else 1
  have hf:∀ᶠ j in l,DifferentiableOn ℂ (f j) D∧InjOn (f j) D∧
      ‖f j 0‖≤1∧b≤‖deriv (f j) 0‖∧‖deriv (f j) 0‖≤B:=by
    filter_upwards[hSamples] with j hj
    dsimp[f];rw[dif_pos hj]
    exact ⟨(Classical.choice hj).fDiff,(Classical.choice hj).fInj,
      by rw[(Classical.choice hj).fZero,norm_zero];norm_num,
      (Classical.choice hj).fLo,(Classical.choice hj).fHi⟩
  have hg:∀ᶠ j in l,DifferentiableOn ℂ (g j) D∧InjOn (g j) D∧
      ‖g j 0‖≤1∧b≤‖deriv (g j) 0‖∧‖deriv (g j) 0‖≤B:=by
    filter_upwards[hSamples] with j hj
    dsimp[g];rw[dif_pos hj]
    exact ⟨(Classical.choice hj).gDiff,(Classical.choice hj).gInj,
      by rw[(Classical.choice hj).gOne,norm_one],(Classical.choice hj).gLo,(Classical.choice hj).gHi⟩
  have hNest:∀ᶠ j in l,f j ''D⊆g j ''closedBall (0:ℂ) ρ:=by
    filter_upwards[hSamples] with j hj
    simp only[f,g,dif_pos hj]
    exact (Classical.choice hj).nest
  have hZ:∀ᶠ j in l,f j 0=0:=by
    filter_upwards[hSamples] with j hj
    dsimp[f];rw[dif_pos hj];exact (Classical.choice hj).fZero
  have hPhase:∀ᶠ j in l,‖ω j‖=1:=by
    filter_upwards[hSamples] with j hj
    dsimp[ω];rw[dif_pos hj];exact (Classical.choice hj).phase
  have hPower:∀ᶠ j in l,∀w∈D,(criticalIter d (c j))^[p j] (Z j*f j w)/Z j=g j (ω j*w^d):=by
    filter_upwards[hSamples] with j hj
    simp only[f,g,ω,dif_pos hj]
    exact (Classical.choice hj).power
  have hCore:∀ᶠ j in l,∀x∈K,x∈f j ''closedBall (0:ℂ) r:=by
    filter_upwards[hSamples] with j hj
    dsimp[f];rw[dif_pos hj]
    exact (Classical.choice hj).core
  obtain ⟨P,L,hF,hT,hω,hKcap,hKU,hAgree⟩:=actual_recovered_jet_free_frame_limit l hd hb hρ hr
    hf hg hNest hZ hPhase hO hG hConv hPower
    (M:=fun _ x=>x) (fun x hx=>tendsto_const_nhds) hCore
  have hC:∀z∈K,J (P z)=criticalIter d a (J z):=by
    intro z hz
    rw[hAgree ⟨hKU hz,hKO hz⟩]
    exact hConj z hz
  exact ⟨P,L,hKU,hKcap,actual_frame_hybrid_core_fill hd L hK hKc hKf hKn hKU hK0 hJ0 hJ hC,hAgree⟩

end GeneralMultibrot.ActualPrimitiveRecoveredSampleLimit

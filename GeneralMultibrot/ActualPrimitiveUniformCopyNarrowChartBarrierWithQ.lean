/- Source-only actual fixed-model uniform chart construction.
Corrected height gives room constants BEFORE selecting Green caps;
all absolute-period exits use the resulting one fixed open chart,
cap and finite observation barrier. The true local hybrid
conjugacy of the normalized model is an explicit input. -/
module
public import GeneralMultibrot.ActualPrimitiveUniformNarrowChartBarrierWithQ
public import GeneralMultibrot.ActualPrimitiveCopyOOFrontierFirstExit
public import GeneralMultibrot.ActualPrimitiveOOFrontierFirstExit
public import GeneralMultibrot.ActualPrimitiveWeakGreenTrapConnectedUp
public import GeneralMultibrot.ActualPrimitiveWeakGreenTrap
public import GeneralMultibrot.ActualPrimitiveUniformFixedModelRoomRecovery
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology TauCeti
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveWeakGreenTrap
open GeneralMultibrot.ActualPrimitiveWeakGreenTrapConnectedUp
open GeneralMultibrot.ActualPrimitiveWeakFrameTrap
open GeneralMultibrot.ActualPrimitiveUniformFixedModelRoomRecovery
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveOOFrontierFirstExit
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveUniformNarrowChartBarrierWithQ
open GeneralMultibrot.ActualPrimitiveCopyOOFrontierFirstExit
open GeneralMultibrot.ActualPrimitiveCopyFixedModelRoomLaw
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
namespace GeneralMultibrot.ActualPrimitiveUniformCopyNarrowChartBarrierWithQ
set_option maxHeartbeats 5000000

theorem actual_uniform_copy_narrow_model_chart_barrier_with_Q
    {d:ℕ}(hd:2≤d)
    {K:Set ℂ}(hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)
    (hKn:K.Nontrivial)(hK0:(0:ℂ)∈K)(hK1:(1:ℂ)∈K)
    {G:ℂ→ℂ}(hβ:G 0≠0){a:ℂ}(ha:a∈multibrotSet d)
    (J:ℂ≃ₜℂ)(hJ0:J 0=0)
    (hJ:J ''((fun z:ℂ=>G 0*z) ''K)=filledJuliaSet d a)
    {N:Set ℂ}(hN:IsOpen N)(hKN:((fun z:ℂ=>G 0*z) ''K)⊆N)
    (hG:DifferentiableOn ℂ G N)(hConj:∀z∈N,J (G z)=criticalIter d a (J z))
    (Lseed:ℝ):
    ∃δ b B ρ r C:ℝ,0<δ∧0<C∧0<b∧0<B∧ρ<1∧r<1∧
      CopyUniformRoomLaw d hd K δ b B ρ r C∧
      ∃X:ModelChart G ((fun z:ℂ=>G 0*z) ''K) N,∃Up:Set ℂ,∃L:ℝ,
        0<L∧Lseed<L∧‖G 0‖*(C*Metric.diam K)<L/2∧
        IsOpen Up∧IsPreconnected Up∧IsCompact (closure Up)∧closure Up⊆N∧closure X.W⊆Up∧closure X.Q⊆N∧
        (MapsTo (fun z:ℂ=>z/G 0) (closure Up) (thickening (δ*Metric.diam K) K))∧
        (MapsTo (fun z:ℂ=>z/G 0) (closure X.Q) (thickening (δ*Metric.diam K) K))∧
        (MapsTo (fun z:ℂ=>z/G 0) (closure X.W) (thickening (δ*Metric.diam K) K))∧
        ∃ (q:ℕ→ℂ) (m:ℕ),
          (∀i,q i∈Up)∧(∀i,q i≠0)∧Tendsto q atTop (𝓝 0)∧
          ∀(n:ℕ)(hn:3≤n+1)(σ a c:ℂ),
            Nonempty (PrimitiveCopyMember (p:=n+1) hd a)→
            c∈frontier (X.openClass d (n+1) (coeffScale d n σ) L Up a)→
            ∃k<m+1,1/((m:ℝ)+1)≤‖actualReturn d n σ c (q k)-G (q k)‖:=by
  obtain ⟨δ,C,hδ,hC,hRooms⟩:=actual_degree_uniform_fixed_copy_model_room_law hd
  obtain ⟨b,B,ρ,r,hb,hB,hρ,hr,hLaw⟩:=hRooms hK hKc hKf hKn hK0
  let β:=G 0
  let M:=(fun z:ℂ=>β*z) ''K
  let O:=N∩(fun z:ℂ=>z/β)⁻¹'(thickening (δ*Metric.diam K) K)
  have hO:IsOpen O:=hN.inter (isOpen_thickening.preimage (continuous_id.div_const _))
  have hD:0<Metric.diam K:=Metric.diam_pos hKn hK.isBounded
  have hMO:M⊆O:=by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨hKN (mem_image_of_mem _ hz),?_⟩
    change β*z/β∈thickening (δ*Metric.diam K) K
    rw[show β*z/β=z by field_simp [show β≠0 from hβ]]
    exact self_subset_thickening (mul_pos hδ hD) K hz
  have hM0:(0:ℂ)∈M:=⟨0,hK0,by simp⟩
  have hG0:G 0∈M:=⟨1,hK1,by simp [β]⟩
  obtain ⟨X,Up,hUp,hUpco,hUpc,hUpO,hWUp,hQO,hWO⟩:=
    actual_narrow_model_chart_from_local_hybrid_with_Q hd ha J hJ hM0 hG0 hO hMO inter_subset_left hG hConj
  let L:=2*(‖β‖*(C*Metric.diam K)+max 1 (max 0 Lseed)+1)
  have hL:0<L:=by dsimp[L];positivity
  have hLseed:Lseed<L:=by dsimp[L];nlinarith [le_max_left (1:ℝ) (max 0 Lseed),le_max_right (1:ℝ) (max 0 Lseed), le_max_right (0:ℝ) Lseed,show 0≤‖β‖*(C*Metric.diam K) by positivity]
  have hCap:‖β‖*(C*Metric.diam K)<L/2:=by dsimp[L];linarith [le_max_left (1:ℝ) (max 0 Lseed)]
  have hUfit:MapsTo (fun z:ℂ=>z/β) (closure Up) (thickening (δ*Metric.diam K) K):=hUpO.trans inter_subset_right
  have hQfit:MapsTo (fun z:ℂ=>z/β) (closure X.Q) (thickening (δ*Metric.diam K) K):=hQO.trans inter_subset_right
  have hTfit:MapsTo (fun z:ℂ=>z/β) (closure X.W) (thickening (δ*Metric.diam K) K):=hWO.trans inter_subset_right
  have h0Up:(0:ℂ)∈Up:=hWUp (subset_closure (X.HW (subset_closure X.zero)))
  obtain ⟨t,ht,htUp⟩:=Metric.isOpen_iff.1 hUp 0 h0Up
  let q:ℕ→ℂ:=fun i=>((t/2:ℝ):ℂ)*(1/((i:ℂ)+1))
  have hqt:Tendsto q atTop (𝓝 0):=by
    simpa only[q,mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℂ)).const_mul ((t/2:ℝ):ℂ)
  have hq0(i:ℕ):q i≠0:=mul_ne_zero
    (by exact_mod_cast (show t/2≠0 by positivity))
    (div_ne_zero one_ne_zero (by exact_mod_cast (show i+1≠0 by omega)))
  have hq(i:ℕ):q i∈Up:=htUp (by
    unfold q
    rw[mem_ball_zero_iff,norm_mul,norm_div,norm_one,Complex.norm_real,
      Real.norm_of_nonneg (half_pos ht).le,show (i:ℂ)+1=((i+1:ℕ):ℂ) by push_cast <;> ring,Complex.norm_natCast]
    have hh:1/((i+1:ℕ):ℝ)≤1:=(div_le_one (by positivity)).2 (by exact_mod_cast (show 1≤ i+1 by omega))
    exact (mul_le_of_le_one_right (half_pos ht).le hh).trans_lt (half_lt_self ht))
  let Jz:ℂ≃ₜℂ:=(Homeomorph.mulLeft₀ β hβ).trans J
  have hJz0:Jz 0=0:=by change J (β*0)=0;rw[mul_zero,hJ0]
  have hJz:Jz ''K=filledJuliaSet d a:=by
    change (fun z:ℂ=>J (β*z)) ''K=_
    rw[←image_image J (fun z:ℂ=>β*z)]
    exact hJ
  have hConjz:∀z∈K,Jz (G (β*z)/β)=criticalIter d a (Jz z):=by
    intro z hz
    change J (β*(G (β*z)/β))=criticalIter d a (J (β*z))
    rw[show β*(G (β*z)/β)=G (β*z) by field_simp [show β≠0 from hβ]]
    exact hConj (β*z) (hKN (mem_image_of_mem _ hz))
  obtain ⟨m,hBarrier⟩:=actual_copy_model_chart_uniform_frontier_barrier hd hK hKc hK0 hLaw hβ X
    hUp hUpco hUpc hWUp (hG.mono (subset_closure.trans (hUpO.trans inter_subset_left)))
    hUfit hQfit hTfit hCap hJz0 hJz hConjz q hq hq0 hqt
  exact ⟨δ,b,B,ρ,r,C,hδ,hC,hb,hB,hρ,hr,hLaw,X,Up,L,hL,hLseed,hCap,
    hUp,hUpco,hUpc,hUpO.trans inter_subset_left,hWUp,hQO.trans inter_subset_left,hUfit,hQfit,hTfit,q,m,hq,hq0,hqt,hBarrier⟩

end GeneralMultibrot.ActualPrimitiveUniformCopyNarrowChartBarrierWithQ

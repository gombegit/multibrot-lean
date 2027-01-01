/- Equip each genuine compact boundary frame with the genuine fixed-model
corrected room law and finite frontier observation barrier. The original
initial chart cap is chosen on a compact source disk before invoking the
barrier, so the same chart contains cofinal actual original samples. -/
module
public import GeneralMultibrot.ActualPrimitiveOriginalFiniteAtlas
public import GeneralMultibrot.ActualPrimitiveUniformCopyNarrowChartBarrierWithQ
public import GeneralMultibrot.ActualJuliaConnectivity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveUniformCopyNarrowChartBarrierWithQ
open GeneralMultibrot.ActualPrimitiveCopyFixedModelRoomLaw
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitiveUniformFixedModelRoomRecovery
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveRegularBoundaryAtlasFrameLimit
namespace GeneralMultibrot.ActualPrimitiveNonzeroCopyFrameRoomChartFloor
set_option maxHeartbeats 4200000

theorem actual_nonzero_copy_frame_uniform_room_chart_floor {d:ℕ}(hd:2≤d)
    {G:ℂ→ℂ}(F:Frame d G){a:ℂ}(haM:a∈multibrotSet d)(ha0:a≠0)
    (J:ℂ≃ₜℂ)(hJ0:J 0=0)(hJ:J ''fill F=filledJuliaSet d a)
    {O:Set ℂ}(hO:IsOpen O)(hKO:fill F⊆O)(hOU:O⊆F.U)
    (hConj:∀z∈O,J (G z)=criticalIter d a (J z))
    (hG:DifferentiableOn ℂ G F.U)(Lfloor:ℝ)
    {r:ℝ}(hr:r∈Ioo (0:ℝ) 1)(hrK:fill F⊆F.source.φ ''closedBall (0:ℂ) r):
    ∃K N:Set ℂ,∃δ b B ρ r' C:ℝ, G 0≠0∧
      IsCompact K∧IsPreconnected K∧IsPreconnected Kᶜ∧K.Nontrivial∧(0:ℂ)∈K∧(1:ℂ)∈K∧
      ((fun z:ℂ=>G 0*z) ''K)=fill F∧IsOpen N∧fill F⊆N∧N⊆O∧
      0<δ∧0<C∧0<b∧0<B∧ρ<1∧r'<1∧CopyUniformRoomLaw d hd K δ b B ρ r' C∧
      ∃X:ModelChart G ((fun z:ℂ=>G 0*z) ''K) N,∃Up:Set ℂ,∃L:ℝ,
        0<L∧Lfloor<L∧‖G 0‖*(C*Metric.diam K)<L/2∧
        IsOpen Up∧IsPreconnected Up∧IsCompact (closure Up)∧closure Up⊆N∧closure X.W⊆Up∧closure X.Q⊆N∧
        (∀z∈closure Up,‖G z‖≤L/4)∧
        (MapsTo (fun z:ℂ=>z/G 0) (closure Up) (thickening (δ*Metric.diam K) K))∧
        (MapsTo (fun z:ℂ=>z/G 0) (closure X.Q) (thickening (δ*Metric.diam K) K))∧
        (MapsTo (fun z:ℂ=>z/G 0) (closure X.W) (thickening (δ*Metric.diam K) K))∧
        ∃ (q:ℕ→ℂ) (m:ℕ),
          (∀i,q i∈Up)∧(∀i,q i≠0)∧Tendsto q atTop (𝓝 0)∧
          ∀(n:ℕ)(hn:3≤n+1)(σ a c:ℂ),
            Nonempty (PrimitiveCopyMember (p:=n+1) hd a)→
            c∈frontier (X.openClass d (n+1) (coeffScale d n σ) L Up a)→
            ∃k<m+1,1/((m:ℝ)+1)≤‖actualReturn d n σ c (q k)-G (q k)‖:=by
  have hF0:(0:ℂ)∈fill F:=by
    obtain ⟨w,hw,he⟩:=hJ.symm ▸ (mem_multibrotSet_iff_zero_mem_filled d a).1 haM
    exact (J.injective (he.trans hJ0.symm)) ▸ hw
  have hFG:G 0∈fill F:=by
    intro k
    rw[←iterate_succ_apply]
    exact hF0 (k+1)
  have hJa:J (G 0)=a:=by rw[hConj 0 (hKO hF0),hJ0,criticalIter,zero_pow (by omega:d≠0),zero_add]
  have hβ:G 0≠0:=fun he=>ha0 (hJa.symm.trans (by rw[he,hJ0]))
  let T:=Homeomorph.mulLeft₀ (G 0) hβ
  let H:=T.trans J
  let K:=T.symm ''fill F
  have hT0:T 0=0:=by change G 0*0=0;simp
  have hT1:T 1=G 0:=by change G 0*1=G 0;simp
  have hFill:T ''K=fill F:=by
    unfold K
    rw [image_image]
    simp only [Homeomorph.apply_symm_apply, Set.image_id']
  have hHK:H ''K=filledJuliaSet d a:=by
    change (J∘T) ''K=_
    rw[image_comp,hFill,hJ]
  have hKmodel:K=H.symm ''filledJuliaSet d a:=by rw[←hHK,image_image];simp[Function.comp_def]
  have hK:IsCompact K:=by rw[hKmodel];exact (isCompact_filledJuliaSet hd a).image H.symm.continuous
  have hKc:IsPreconnected K:=by rw[hKmodel];exact (connected_filledJulia_and_boundary hd haM).1.isPreconnected.image _ H.symm.continuous.continuousOn
  have hKf:IsPreconnected Kᶜ:=by
    rw[hKmodel,←H.symm.image_compl]
    exact (filledJuliaSet_compl_connected hd a).isPreconnected.image _ H.symm.continuous.continuousOn
  have hK0:(0:ℂ)∈K:=⟨0,hF0,by apply T.injective;rw[T.apply_symm_apply,hT0]⟩
  have hK1:(1:ℂ)∈K:=⟨G 0,hFG,by rw[←hT1,T.symm_apply_apply]⟩
  have hKn:K.Nontrivial:=⟨0,hK0,1,hK1,zero_ne_one⟩
  have hFill':(fun z:ℂ=>G 0*z) ''K=fill F:=hFill
  let t:ℝ:=(r+1)/2
  have ht:r<t:=by dsimp[t];linarith[hr.2]
  have ht1:t<1:=by dsimp[t];linarith[hr.2]
  let N:=O∩F.source.φ ''ball (0:ℂ) t
  have hDisk:ball (0:ℂ) t⊆ball 0 1:=ball_subset_ball ht1.le
  have hNd:IsOpen (F.source.φ ''ball (0:ℂ) t):=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball (F.source.φd.mono hDisk) (F.source.φb.injOn.mono hDisk)
  have hN:IsOpen N:=hO.inter hNd
  have hKN:fill F⊆N:=fun z hz=>⟨hKO hz,image_mono (closedBall_subset_ball ht) (hrK hz)⟩
  have hCompactDisk:IsCompact (F.source.φ ''closedBall (0:ℂ) t):=
    (isCompact_closedBall _ _).image_of_continuousOn
      (F.source.φd.continuousOn.mono (closedBall_subset_ball ht1))
  have hDiskU:F.source.φ ''closedBall (0:ℂ) t⊆F.U:=fun z hz=>
    F.source.φb.image_eq ▸ image_mono (closedBall_subset_ball ht1) hz
  obtain ⟨M,hM⟩:=isBounded_iff_forall_norm_le.1
    (hCompactDisk.image_of_continuousOn (hG.continuousOn.mono hDiskU)).isBounded
  let seed:ℝ:=max Lfloor (4*(max M 0+1))
  have hKN':(fun z:ℂ=>G 0*z) ''K⊆N:=hFill'.symm ▸ hKN
  obtain ⟨δ,b,B,ρ,r',C,hδ,hC,hb,hB,hρ,hr',hLaw,X,Up,L,hL,hSeed,hCap,
    hUp,hUpc,hUpcomp,hUpN,hWUp,hQN,hUfit,hQfit,hTfit,q,m,hq,hq0,hqt,hBarrier⟩:=
    actual_uniform_copy_narrow_model_chart_barrier_with_Q hd hK hKc hKf hKn hK0 hK1 hβ haM
      J hJ0 (hFill'.symm ▸ hJ) hN hKN' (hG.mono (inter_subset_left.trans hOU))
      (fun z hz=>hConj z hz.1) seed
  have hGup:∀z∈closure Up,‖G z‖≤L/4:=by
    intro z hz
    have hzD:z∈F.source.φ ''closedBall (0:ℂ) t:=image_mono ball_subset_closedBall (hUpN hz).2
    have h:=hM _ (mem_image_of_mem G hzD)
    have hSeed':4*(max M 0+1)<L:=(le_max_right Lfloor (4*(max M 0+1))).trans_lt hSeed
    linarith[le_max_left M 0]
  exact ⟨K,N,δ,b,B,ρ,r',C,hβ,hK,hKc,hKf,hKn,hK0,hK1,hFill',hN,hKN,inter_subset_left,
    hδ,hC,hb,hB,hρ,hr',hLaw,X,Up,L,hL,(le_max_left Lfloor (4*(max M 0+1))).trans_lt hSeed,hCap,hUp,hUpc,hUpcomp,hUpN,hWUp,hQN,hGup,hUfit,hQfit,hTfit,q,m,hq,hq0,hqt,hBarrier⟩
end GeneralMultibrot.ActualPrimitiveNonzeroCopyFrameRoomChartFloor

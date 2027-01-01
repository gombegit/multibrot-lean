/- Exact raw-cap preimages in the single based peripheral strip.
The left and right inputs are the literal bounded integer B8
deck points. The actual full inverse sends each entire completed
input path to the previously chosen rank cap. Unverified recovery. -/
module
public import GeneralMultibrot.ActualB13RankedBandCapChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4200000
local notation "𝔻" => ball (0:ℂ) 1

theorem actual_ranked_cap_input_paths {d n:ℕ}(hd:2≤d){c a:ℂ}{α β H:ℝ}{Q W:Set ℂ}
    (R:RawRankCensus hd c n a α β H Q W)
    {p P:ℂ→ℂ}{h:ℝ}(L:ActualLiftedEnd p P h)
    {F G:ℂ→ℂ}{zret:ℝ×ℝ→ℂ}{m C:ℝ}
    (A:RankedBandLeftCaps R L F G zret m C)
    (B:RankedPhysicalCaps R L F G zret m C A)
    (hαβ:α<β)
    (hzC:ContinuousOn zret (Icc α β×ˢIoo (0:ℝ) 1))
    (hzM:MapsTo zret (Icc α β×ˢIoo (0:ℝ) 1) 𝔻)
    (hz0:Tendsto (fun t:ℝ=>zret (α,t)) (𝓝[>]0) (𝓝 0))
    (hG:ContinuousOn G 𝔻):
    ∃η:Fin d→ℝ→ℂ,
      (∀i,ContinuousOn (η i) (Icc 0 1))∧
      (∀i,MapsTo (η i) (Icc 0 1) 𝔻)∧
      (∀i,η i 0=L.T' (L.T 0+A.j i))∧
      (∀i,η i 1=L.T' (L.T 0+(B.closing+A.j i:ℤ)))∧
      (∀i,∀t∈Icc (0:ℝ) 1,G (η i t)=B.cap i t):=by
  let D:ℝ:=(d:ℝ)^n
  let last:Fin d:=⟨d-1,by omega⟩
  have hD:0<D:=by dsimp[D];positivity
  have hLast:last.val+1=d:=by dsimp[last];omega
  have hβL:Tendsto (fun t:ℝ=>zret (β,t)) (𝓝[>]0) (𝓝 (L.T' (L.T 0+B.closing))) :=by
    have H:=B.nextLimit last
    rw[show R.Vall last=β from R.last,B.nextExact,if_neg (by rw[hLast];exact lt_irrefl _),B.lastExact] at H
    exact H
  let ζ:=fun t:ℝ=>zret (actualRayLoopAngle α β t,actualRayLoopPotential t)
  have hζM:MapsTo ζ (Ioo 0 1) 𝔻:=fun t ht=>hzM ⟨actualRayLoopAngle_mem hαβ.le t,actualRayLoopPotential_mem ht⟩
  have hζC:ContinuousOn ζ (Ioo 0 1):=hzC.comp (by unfold actualRayLoopAngle actualRayLoopPotential;fun_prop)
    (fun t ht=>⟨actualRayLoopAngle_mem hαβ.le t,actualRayLoopPotential_mem ht⟩)
  have hζ0:Tendsto ζ (𝓝[>]0) (𝓝 0):=by
    refine hz0.congr' ?_
    filter_upwards[Ioo_mem_nhdsGT (show (0:ℝ)<1/3 by norm_num)] with t ht
    obtain ⟨h₁,h₂⟩:=actualRayLoop_beg α β ht.2.le
    simp[ζ,h₁,h₂]
  have hChange:Tendsto (fun t:ℝ=>1-t) (𝓝[<]1) (𝓝[>]0):=by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · have hc : Continuous (fun t:ℝ=>1-t) := by fun_prop
      simpa using (hc.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
    · filter_upwards[self_mem_nhdsWithin] with t ht;exact sub_pos.2 ht
  have hζ1:Tendsto ζ (𝓝[<]1) (𝓝 (L.T' (L.T 0+B.closing))):=by
    refine (hβL.comp hChange).congr' ?_
    filter_upwards[Ioo_mem_nhdsLT (show (2/3:ℝ)<1 by norm_num)] with t ht
    obtain ⟨h₁,h₂⟩:=actualRayLoop_end α β ht.1.le
    simp[ζ,h₁,h₂]
  let ψ:=fun i:Fin d=>fun z:ℂ=>L.T' (L.T z+A.j i)
  have hψd(i:Fin d):DifferentiableOn ℂ (ψ i) 𝔻:=L.diff'.comp (L.diff.add_const _)
    (fun z hz=>add_mem (L.maps hz) (A.j i))
  have hψm(i:Fin d):MapsTo (ψ i) 𝔻 𝔻:=fun z hz=>L.maps' (add_mem (L.maps hz) (A.j i))
  have hψ0(i:Fin d):ψ i 0=L.T' (L.T 0+A.j i):=rfl
  have hψ1(i:Fin d):ψ i (L.T' (L.T 0+B.closing))=L.T' (L.T 0+(B.closing+A.j i:ℤ)):=by
    dsimp[ψ]
    rw[L.right _ (add_mem (L.maps (mem_ball_self one_pos)) B.closing),Int.cast_add]
    congr 1
    ring
  have hBmem:L.T' (L.T 0+B.closing)∈𝔻:=by simpa only[B.lastExact] using B.lastMem
  have hη0(i:Fin d):Tendsto (ψ i∘ζ) (𝓝[>]0) (𝓝 (L.T' (L.T 0+A.j i))):=
    ((hψd i).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt.tendsto.comp hζ0
  have hη1(i:Fin d):Tendsto (ψ i∘ζ) (𝓝[<]1) (𝓝 (L.T' (L.T 0+(B.closing+A.j i:ℤ)))):=by
    rw[←hψ1]
    exact ((hψd i).differentiableAt (isOpen_ball.mem_nhds hBmem)).continuousAt.tendsto.comp hζ1
  let η:=fun i:Fin d=>TauCeti.extendIoo (0:ℝ) 1 (L.T' (L.T 0+A.j i)) (L.T' (L.T 0+(B.closing+A.j i:ℤ))) (ψ i∘ζ)
  have hηC(i:Fin d):ContinuousOn (η i) (Icc 0 1):=TauCeti.continuousOn_Icc_extendIoo
    ((hψd i).continuousOn.comp hζC hζM) (hη0 i) (hη1 i)
  have hηa(i:Fin d):η i 0=L.T' (L.T 0+A.j i):=TauCeti.extendIoo_apply_of_le_left le_rfl
  have hηb(i:Fin d):η i 1=L.T' (L.T 0+(B.closing+A.j i:ℤ)):=TauCeti.extendIoo_apply_of_left_lt_of_right_le one_pos le_rfl
  have hηR(i:Fin d){t:ℝ}(ht:t∈Ioo 0 1):η i t=ψ i (ζ t):=TauCeti.extendIoo_apply_of_mem_Ioo ht
  have hηM(i:Fin d):MapsTo (η i) (Icc 0 1) 𝔻:=by
    intro t ht
    rcases ht.1.eq_or_lt with rfl|h
    · rw[hηa];exact L.maps' (add_mem (L.maps (mem_ball_self one_pos)) _)
    rcases ht.2.eq_or_lt with rfl|h'
    · rw[hηb];exact L.maps' (add_mem (L.maps (mem_ball_self one_pos)) _)
    · rw[hηR _ ⟨h,h'⟩];exact hψm _ (hζM ⟨h,h'⟩)
  have hInterior(i:Fin d)(t:ℝ)(ht:t∈Ioo 0 1):G (η i t)=B.cap i t:=by
    rw[hηR _ ht,B.capExact _ _ ht]
    have H:=A.bandBack i (actualRayLoopAngle α β t,actualRayLoopPotential t)
      ⟨actualRayLoopAngle_mem hαβ.le t,actualRayLoopPotential_mem ht⟩
    have hAngle:(actualRayLoopAngle α β t+R.k i)/D=actualRayLoopAngle (R.Uall i) (R.Vall i) t:=by
      apply (div_eq_iff hD.ne').2
      unfold actualRayLoopAngle
      rw[mul_comm _ D,mul_add,←mul_assoc,mul_sub,
        show D*R.Uall i=α+R.k i from R.left i,show D*R.Vall i=β+R.k i from R.right i]
      ring
    simpa[ψ,ζ,D,hAngle] using H
  have hEq(i:Fin d):EqOn (G∘η i) (B.cap i) (Icc 0 1):=by
    have hC₁:ContinuousOn (G∘η i) (Icc 0 1):=hG.comp (hηC i) (hηM i)
    apply (show EqOn (G∘η i) (B.cap i) (Ioo (0:ℝ) 1) from fun t ht=>hInterior i t ht).of_subset_closure
      hC₁ (B.capCont i) Ioo_subset_Icc_self
    rw[closure_Ioo (by norm_num : (0:ℝ)≠1)]
  exact ⟨η,hηC,hηM,hηa,hηb,fun i t ht=>hEq i ht⟩

end GeneralMultibrot.ActualNormalizedFilledEnd

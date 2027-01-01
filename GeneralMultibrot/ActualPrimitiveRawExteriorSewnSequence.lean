/- Exact local raw same-return exterior approximation. The periodic
predecessor is continued on the physical parameter neighborhood, not
chosen from an independent return. Connectedness of each putative
sewn label forces membership in the literal narrow-copy survivor. -/
module
public import GeneralMultibrot.ActualPrimitiveRawMovingSubsequence
public import GeneralMultibrot.ActualPrimitiveRawSurvivorFromTrappedReturn
public import GeneralMultibrot.ActualPrimitiveSewnLabelPhysicalStay
public import GeneralMultibrot.ActualPrimitiveReverseBoundarySewing
public import GeneralMultibrot.ActualParameterCensus
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualGRFixedChartMotion
open GeneralMultibrot.ActualPrimitiveMovingPhysicalSubsequence
open GeneralMultibrot.ActualPrimitiveRawMovingSubsequence GeneralMultibrot.ActualPrimitiveMovingSourceCommonRoom
open GeneralMultibrot.ActualPrimitiveFixedRootSewnSequence
open GeneralMultibrot.ActualPrimitiveSewnLabelPhysicalStay
open GeneralMultibrot.ActualPrimitiveRawSurvivorFromTrappedReturn
open GeneralMultibrot.ActualPrimitiveReverseBoundarySewing
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.ActualParameterRaySectors GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualNarrowPuzzleRegion GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualPrimitiveMatingJointLimits GeneralMultibrot.QCPowerInvariantHolomorphy
open GeneralMultibrot.ActualCFreeGapPullback (gapSector)
namespace GeneralMultibrot.ActualPrimitiveRawExteriorSewnSequence
set_option maxHeartbeats 5000000

theorem actual_raw_exterior_sewn_sequence {d p:ℕ}(hd:2≤d)(hp:0<p)
    (E:ExteriorData d){A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A){rRoot:ℂ}
    {c:ℕ→ℂ}{c₀:ℂ}(hc:Tendsto c atTop (𝓝 c₀))
    (hExt:∀j,c j∉actualNarrowCopy hd E p A B rRoot)
    (hWake:∀j,c j∈Wake E A B rRoot (parameterStrip E (1,(A+B)/2)))
    (hInj:∀j,Injective (criticalOrbit d (c j)))
    (R₀:MarkedReturnData d p c₀)
    {z:ℂ→ℂ}(hz:ContinuousAt z c₀)
    (hz₀:z c₀∈littleFill R₀.L)
    (hMark:∀j,c j∈multibrotSet d→
      let q:=criticalIter d (c j) (z (c j))
      (criticalIter d (c j))^[p] (z (c j))=z (c j)∧
      (criticalIter d (c j))^[p] q=q∧
      A∈landingAngles d hd (c j) q∧B∈landingAngles d hd (c j) q∧
      c j∈gapSector hd (c j) q A B)
    (D₁:DiskCoordinates R₀.L.U 0)(D₂:DiskCoordinates R₀.L.V (orbitPoint d c₀ 0 p))
    {ω:ℂ}(hω:‖ω‖=1)
    (hPow:∀w∈ball (0:ℂ) 1,D₂.ψ (orbitPoint d c₀ (D₁.φ w) p)=ω*w^d)
    {s r ρ₀ ρ:ℝ}(hs:s∈Ioo (0:ℝ) 1)(hr:1<r)(hsr:s*r<1)
    (hρ:ρ₀<ρ)(hρ0:0<ρ)(hρs:ρ<s^d)
    (hBound:∀w∈closure R₀.L.U,‖D₂.ψ w‖≤ρ₀):
    let m₀:=fun w=>D₂.ψ (D₁.φ ((s:ℂ)*w))
    ∃(k:ℝ)(«λ» α:ℂ)(Q₀:SewnFor d m₀ s ρ k ω «λ» α),
      0≤k∧k<1∧α≠0∧α^(d-1)=«λ»∧Q₀.D.c∈frontier (multibrotSet d):=by
  dsimp only
  let m₀:=fun w=>D₂.ψ (D₁.φ ((s:ℂ)*w))
  obtain ⟨hm₀,hi₀,hmap₀,hmZero,hPow₀,R₀',hU₀,hV₀,hFill₀⟩:=
    actual_shrunken_reference_return hd hp R₀ D₁ D₂ hω hPow hs hr hsr hρ hρ0 hρs hBound
  obtain ⟨r₁,hr₁,ε,hε,k,«λ»,α,hk,hk1,hα,hαPow,hSew⟩:=
    actual_fixed_root_sewn_sequence hd hs hr hρ0 hρs hm₀ hi₀ hmap₀ hω
  obtain ⟨φ,hf,m,L,hφ,hU,hV,hLzero,hCC,hVC,hVB,hVF,hSkip,hm,hi,hmap,hm0,hPower,hClose,hConv⟩:=
    actual_raw_moving_return_subseq hd hp hc R₀ D₁ D₂ hω hPow hs hr hsr hr₁ hρ hρ0 hρs hε hBound
  have hClose':∀j w,w∈closedBall (0:ℂ) r₁→‖m j w-m₀ w‖≤ε∧‖deriv (m j) w-deriv m₀ w‖≤ε:=by
    intro j w hw
    have hE:ε/((j:ℝ)+1)≤ε:=div_le_self hε.le (by simp)
    exact ⟨(hClose j w hw).1.trans hE,(hClose j w hw).2.trans hE⟩
  obtain ⟨Q,Q₀,hQ,hAnchor⟩:=hSew m hm hi hmap hClose' hConv
  have hρ1:ρ<1:=hρs.trans (pow_lt_one₀ hs.1.le hs.2 (by omega:d≠0))
  have hsub:ball (0:ℂ) 1⊆ball 0 r:=ball_subset_ball hr.le
  have hConv':TendstoLocallyUniformlyOn m m₀ atTop (ball 0 1):=
    hConv.tendstoLocallyUniformlyOn.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hr₁.1.le))
  obtain ⟨_,hCommon⟩:=actual_moving_source_common_compact R₀.L.Vopen D₂
    (hc.comp hφ.tendsto_atTop) hf
    (fun j=>(hm j).mono hsub) (fun j=>(hi j).mono hsub)
    (hm₀.mono hsub) (hi₀.mono hsub)
    (fun j w hw=>ball_subset_ball hρ1.le (hmap j (hsub hw)))
    (fun w hw=>ball_subset_ball hρ1.le (hmap₀ (hsub hw))) hConv'
  have hzU:z c₀∈R₀'.L.U:=littleFill_subset_U R₀'.L (hFill₀.symm ▸ hz₀)
  obtain ⟨δ,hδ,hδSub⟩:=Metric.isOpen_iff.1 R₀'.L.Uopen (z c₀) hzU
  have hδ2:0<δ/2:=by positivity
  have hδC:closedBall (z c₀) (δ/2)⊆(D₂.φ∘m₀) '' ball 0 1:=by
    rw[←hU₀]
    exact (closedBall_subset_ball (by linarith)).trans hδSub
  have hRoom:=hCommon _ (isCompact_closedBall _ _) hδC
  have hzLim:Tendsto (fun j=>z (c (φ j))) atTop (𝓝 (z c₀)):=
    hz.tendsto.comp (hc.comp hφ.tendsto_atTop)
  have hRoomZ:∀ᶠ j in atTop,z (c (φ j))∈(L j).U:=by
    filter_upwards[hRoom,hzLim.eventually (ball_mem_nhds _ hδ2)] with j hj hzj
    rw[hU]
    exact hj (ball_subset_closedBall hzj)
  have hLabel₀:Q₀.D.c∈multibrotSet d:=by
    apply actual_physical_stay_implies_sewn_label hd D₂ hs hρs hω
      (fun w hw=>hmap₀ (hsub hw)) Q₀ hmZero hPow₀
    intro n
    rw[←hU₀]
    exact R₀'.zero n
  have hOut:∀ᶠ j in atTop,(Q j).D.c∉multibrotSet d:=by
    filter_upwards[hRoomZ] with j hzj
    intro hYa
    let c':ℂ:=c (φ j)
    let q:=criticalIter d c' (z c')
    have h0:(0:ℂ)∈littleFill (L j):=by
      apply mem_littleFill.2
      intro n
      rw[hU]
      exact actual_sewn_label_implies_physical_stay hd (recenterDiskCoordinates D₂ (hf j))
        (Q j) (hm0 j) (hPower j) hYa n
    have hcM:c'∈multibrotSet d:=(mem_multibrotSet_iff_zero_mem_filled d c').2
      (littleCycle_subset_filled hp (L j) (mem_littleCycle.2 ⟨0,hp,0,h0,by simp⟩))
    obtain ⟨hzFix,hqFix,hA,hB,hGap⟩:=hMark (φ j) hcM
    have hzK:z c'∈littleFill (L j):=by
      apply mem_littleFill.2
      intro n
      induction n with
      |zero=>simpa using hzj
      |succ n ih=>
        have he:((criticalIter d c')^[p])^[n+1] (z c')=
            ((criticalIter d c')^[p])^[n] (z c'):=by
          rw[iterate_succ_apply,hzFix]
        rw[he];exact ih
    have hqK:q∈criticalIter d c' ''littleFill (L j):=⟨z c',hzK,rfl⟩
    have hNo:=actual_injective_critical_orbit_avoids_periodic (c:=c') hp (hInj (φ j)) hqFix
    have hRec:∀n,criticalOrbit d c' (p*n+1)∈narrowPuzzle hd c' p A B:=
      (actual_trapped_return_implies_narrow_recurrence hd hp hcM hNo (L j)
        (hCC j) (hVC j) (hVB j) (hVF j) (hSkip j) h0 hqK hAB hB1 hA hB hAP hqFix hGap).2
    exact hExt (φ j) ⟨hcM,Or.inr ⟨hWake (φ j),fun n=>subset_closure (hRec n)⟩⟩
  obtain ⟨N,hN⟩:=eventually_atTop.1 hOut
  let e:=fun (j:ℕ)=>j+N
  have he:StrictMono e:=by intro i j hij;dsimp[e];omega
  have hBd:=actual_sewn_exterior_approximants_force_boundary hd hρ0.le hk hk1 hα
    (fun j=>(Q (e j)).D.princ) Q₀.D.princ
    (fun j=>(Q (e j)).D.norm) (fun j=>(Q (e j)).D.support) Q₀.D.support
    (fun j=>(Q (e j)).D.form) Q₀.D.form
    (fun j=>(Q (e j)).D.conjugate) Q₀.D.conjugate
    hLabel₀ (fun j=>hN (e j) (by dsimp[e];omega))
    (fun z=>(hQ z).at (he.tendsto_atTop.comp tendsto_fst) tendsto_snd) (hAnchor.comp he.tendsto_atTop)
  exact ⟨k,«λ»,α,Q₀,hk,hk1,hα,hαPow,hBd⟩
end GeneralMultibrot.ActualPrimitiveRawExteriorSewnSequence

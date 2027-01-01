/- From one coherent set of ACTUAL B8 native strips, physical
calibrated χ geometry and prescribed B10 plans, construct the
physical Side input packet used by paired rigidity. No τ, σ,
metric Bdd or root exterior reference is independently guessed. -/
module
public import GeneralMultibrot.ActualB13PhysicalGeometryAndPathPlans
public import GeneralMultibrot.ActualB13CoarseSigmaLiteralFields
public import GeneralMultibrot.ActualB13SideCombinatoricsFromTower
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualPrimitiveRoundHost
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualB10BoundedPathClass GeneralMultibrot.ActualB14PieceQc
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 10000000

theorem actual_physical_packet_from_selected_plans
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx δm R₀ γ:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift:ℝ}{A:ℕ→ℕ→ℝ}
    (R:∀n κ,CommonAngleNativeRankStage X Emax Kshift n (A n κ))(hK:0≤Kshift)
    (St:StableRankTerminalFamily V)
    (RT:∀n,CommonAngleNativeRankStage X Emax Kshift n (St.seedAngle n))
    {ARoot:ℝ}(N:ActualNativeStripPacket V X ARoot)
    (M₀:Metrics T δm R₀ γ)(hB:0<B)
    {l:ℕ}{r Λ δ ya ye yO yI r₀ Rχ c₁:ℝ}
    (hl:0<l)(hδ:0<δ)
    (G:ActualCalibratedSideGeometryPacket T l r Λ Rχ r₀ c₁)
    (Mid:ActualPhysicalMiddlePlan R hK N.Q l ya ye yO yI)
    (Last:ActualPhysicalLastPlan R hK N.Q ya yO r)
    (hr:1<r)(hΛ:r≤Λ)(hR:0<Rχ)
    (hya:0<ya)(hyae:ya≤ye)(hye:ye<N.θ)
    (hYa:heightRadius ya=Rχ/Λ)(hYe:heightRadius ye=Rχ)
    (h0a:r₀≤heightRadius ya)(h0e:r₀≤heightRadius ye)
    (hO:heightRadius yO≤Rχ*(r/Λ))(hI:Rχ*(1/r)<heightRadius yI)
    (hLower:r₀<Rχ/(Λ*r))
    (hc₁:0<c₁)(hCM:c₁≤Last.cMax)
    (hRoot:∀i:Fin (T.p 0),∀z∈ActualCircleEnergySeparation.roundInside (T.K 0 i) (T.θ 0 i) (Rχ*r),greenPotential d c z<δ)
    (Atrue:ℕ→ℝ)(hAtrue:∀n,Atrue n∈landingAngles d hd c (T.cell (n+2)).y):
    Nonempty (ActualRetainedPhysicalSideInput R hK St RT l r Λ δ ya ye r₀ Rχ c₁ ARoot Atrue):=by
  classical
  have hrp:0<r:=zero_lt_one.trans hr
  have hΛp:0<Λ:=hrp.trans_le hΛ
  have hCut:r₀/Rχ<1/(Λ*r):=by
    apply (div_lt_div_iff₀ hR (mul_pos hΛp hrp)).2
    rw [one_mul]
    exact (lt_div_iff₀ (mul_pos hΛp hrp)).1 hLower
  have hΛ1:1<Λ:=hr.trans_le hΛ
  have hCutA:r₀/Rχ<r/Λ:=by
    apply hCut.trans_le
    exact (one_div_le_one_div_of_le hΛp
      (le_mul_of_one_le_right hΛp.le hr.le)).trans (div_le_div_of_nonneg_right hr.le hΛp.le)
  have hCutB:r₀/Rχ<1/r:=by
    apply hCut.trans_le
    exact one_div_le_one_div_of_le hrp (le_mul_of_one_le_left hrp.le hΛ1.le)
  have hCut1:r₀/Rχ<1:=hCutB.trans ((div_lt_one hrp).2 hr)
  have hCutR:r₀/Rχ<r:=hCut1.trans hr
  have hParent:=fun n i=>G.hOpen n i (r/Λ) hCutA
  have hChild:=fun n i=>G.hClosed n i (1/r) hCutB.le
  obtain ⟨fine,τ,hFine,hτ,hτPath,hShared⟩:=actual_literal_coarse_middle_path_family R hK N.Q l hl G.χ
    hΛp hrp hR hya (hya.trans_le hyae) hYa hYe h0a h0e hO hI G.hχ hParent hChild
    Mid.h Mid.hh Mid.hh0 Mid.hhl Mid.choose
  obtain ⟨Lb,hLb,hLastChoice⟩:=Last.choose c₁ hc₁ hCM
  obtain ⟨g,g',hLast⟩:=actual_literal_coarse_last_path_family R hK N.Q l G.χ
    hΛp hrp hR hya hYa h0a hO G.hχ hParent hLastChoice
  let σ:=actualLiteralCoarseSigma T N.Q l g g'
  let Csize:=max ((l:ℝ)*Mid.Lb) Lb
  have hCsize:0≤Csize:=hLb.trans (le_max_right _ _)
  have hτPath':∀j k,k<T.p (l*(j+1)+1)→
      let i:=k%T.p (l*j)
      let v:=k%T.p (l*(j+1))
      let O:=actualSideChartChildPiece T.p l (actualCoarseχ T G.χ l) r Λ j i
      FullPath O ((actualCoarseχ T G.χ l j i).symm (1/(Λ:ℂ)))
        ((actualCoarseχ T G.χ l (j+1) v).symm 1) (τ j k)∧Bp O Csize (τ j k):=by
    intro j k hk
    have H:=hτPath j k
    exact ⟨H.1,⟨H.2.1,H.2.2.1,fun p hp u hu=>(H.2.2.2 p hp u hu).trans (le_max_left _ _)⟩⟩
  have hσPath:=actual_literal_coarse_sigma_fields T N.Q l G.χ (le_max_right ((l:ℝ)*Mid.Lb) Lb)
    g g' (fun j k hk=>⟨(hLast j k hk).2.2.2.1,(hLast j k hk).2.2.2.2⟩)
  obtain ⟨M,hχM,hρM,hτM,hσM⟩:=actual_side_metrics_from_physical_finite_charts T l G.χ
    hr hΛp G.β G.hQC G.hZero G.hHol G.hSib G.hNest G.hOrb
    (fun i z hz=>hRoot i z ((G.hOpen 0 i r hCutR) ▸ hz))
    G.hPos G.hρSib G.hρNest G.hSize τ σ hτPath' hσPath
  let BC:=actual_side_combinatorics_from_tower T hl hδ
  have hLastData:∀j k,(hk:k<T.p (l*j+1))→
      let n:=l*j
      let κ:Fin (T.p (n+1)):=⟨k,hk⟩
      let i:=actualChildParent T n κ
      let a:=actualChildOrdinal T n κ
      let U:=actualNativeDeparture R hK k n
      let W:=N.Q n i
      let x:=actualSideMark d c k
      let ρ:=M.ρ j k
      Pth 𝔻 (W.oldLift U.label ((ya:ℂ)*I+U.shift)) (W.childLift a ((Last.y:ℂ)*I)) (g j k)∧
      Pth (ActualCircleEnergySeparation.roundInside (T.K (n+1) κ) (T.θ (n+1) κ) Last.R₂\closedBall x (ρ/r))
        (ordinaryPx (T.φ (n+1) κ) ((Last.y:ℂ)*I)) (x+(ρ:ℂ)) (g' j k)∧
      (∀t∈I₁,x+(((1-t)*ρ:ℝ):ℂ)∈ActualCircleEnergySeparation.roundInside (T.K (n+1) κ) (T.θ (n+1) κ) Last.R₁)∧
      M.σ j k=join (W.Φ∘g j k) (g' j k):=by
    intro j k hk
    have H:=hLast j k hk
    refine ⟨H.1,?_,?_,?_⟩
    · simpa only[hρM] using H.2.1
    · simpa only[hρM] using H.2.2.1
    · rw[hσM]
      dsimp only [σ, actualLiteralCoarseSigma]
      rw [show actualTowerIndex T (l*j+1) k = (⟨k,hk⟩ : Fin (T.p (l*j+1))) from
        Fin.ext (Nat.mod_eq_of_lt hk)]
  refine ⟨{
    θ:=N.θ
    Cref:=N.Cref
    Q:=N.Q
    F:=N.F
    L:=N.L
    hΦ:=N.hΦ
    hChild:=N.hChild
    hFm:=N.hFm
    hFp:=N.hFp
    hOld:=N.hOld
    hLd:=N.hLd
    hLm:=N.hLm
    hLP:=N.hLP
    hLlow:=N.hLlow
    hNorm:=N.hNorm
    δm:=δm
    R₀:=R₀
    γ:=γ
    M₀:=M₀
    hB:=hB
    Rsize:=G.Rsize
    Csize:=Csize
    hRsize:=G.hRsize
    hCsize:=hCsize
    BC:=BC
    M:=M
    hye:=hye
    y:=Last.y
    R₁:=Last.R₁
    R₂:=Last.R₂
    hy:=Last.hy
    hyθ:=Last.hyA.trans (hyae.trans_lt hye)
    h₁:=Last.hR₁
    h₁₂:=Last.h₁₂
    hCollar:=Last.hCollar
    χ:=G.χ
    hχ:=G.hχ
    hχM:=hχM
    hρM:=hρM
    h:=Mid.h
    hh:=Mid.hh
    hh0:=Mid.hh0
    hhl:=Mid.hhl
    fine:=fine
    hFine:=fun n v t ht=>(hFine n v t ht).1
    hτ:=by intro j k;rw[hτM];exact hτ j k
    g:=g
    g':=g'
    hLastData:=hLastData
    hRoot:=N.hRoot
    hRootOpen:=fun i=>by simpa only[mul_one] using G.hOpen 0 i 1 hCut1
    g₀:=N.g₀
    hG₀:=N.hG₀
    hRootOld:=N.hRootOld
    hAtrue:=hAtrue
    }⟩

end GeneralMultibrot.ActualNormalizedFilledEnd

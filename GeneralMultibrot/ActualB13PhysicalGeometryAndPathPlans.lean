/- Actual geometry/metric producer plans, with the choices
ordered so a COMMON height and stride can be selected for
two towers. These are the literal output of the physical B9
collars and prescribed B10 native paths, not Side hypotheses. -/
module
public import GeneralMultibrot.ActualB13NativeStripPacketFromRetained
public import GeneralMultibrot.ActualB13CalibratedSideGeometricFields
public import GeneralMultibrot.ActualB13SharedPhysicalBlockMetricChoice
public import GeneralMultibrot.ActualB13AllAccessLastMetricPathsOuterMargin
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualPrimitiveRoundHost
open GeneralMultibrot.ActualB10BoundedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 7000000

structure ActualCalibratedSideGeometryPacket
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)
    (l:ℕ)(r Λ Rχ r₀ c₁:ℝ) where
  χ:∀n,Fin (T.p n)→ℂ≃ₜℂ
  β:∀n,Fin (T.p n)→NoWanderingDomains.BeltramiCoeff
  hQC:∀n i,NoWanderingDomains.IsQCAnalytic (χ n i) (β n i)
  hZero:∀n i,χ n i (orbitMark T n i)=0
  hHol:∀n i,DifferentiableOn ℂ (χ n i) {z|1/r<Λ*‖χ n i z‖∧‖χ n i z‖<r}
  hχ:∀n i z,z∉T.K n i → r₀≤‖T.θ n i z‖→χ n i z=T.θ n i z/(Rχ:ℂ)
  hOpen:∀n i ρ,r₀/Rχ<ρ→{z:ℂ|‖χ n i z‖<ρ}=ActualCircleEnergySeparation.roundInside (T.K n i) (T.θ n i) (Rχ*ρ)
  hClosed:∀n i ρ,r₀/Rχ≤ρ→{z:ℂ|‖χ n i z‖≤ρ}=ActualPrimitiveRoundHost.closedOrdinaryDisk (T.K n i) (T.θ n i) (Rχ*ρ)
  hSib:∀n (i j:Fin (T.p n)),i≠j→∀z,‖χ n i z‖<r → r≤‖χ n j z‖
  hNest:∀n v z,‖χ (n+l) v z‖<r→Λ*‖χ n (T.residue n l v 0) z‖≤1/r
  hOrb:∀n k,Λ*‖χ n (actualTowerIndex T n k) (criticalOrbit d c (k+1))‖≤1/r
  hPos:∀n v,0<c₁*Metric.diam (T.K (n+1) v)
  hρSib:∀n (i j:Fin (T.p (n+1))),i≠j→∀z,‖z-orbitMark T (n+1) i‖<r*(c₁*Metric.diam (T.K (n+1) i))→
    r*(c₁*Metric.diam (T.K (n+1) j))≤‖z-orbitMark T (n+1) j‖
  hρNest:∀n i j z,‖z-orbitMark T (n+1) (T.child n i j)‖<r*(c₁*Metric.diam (T.K (n+1) (T.child n i j)))→
    Λ*‖χ n i z‖≤1/r
  Rsize:ℝ
  hRsize:0<Rsize
  hSize:∀n (i:Fin (T.p n)),∃x:ℂ,∃D:ℝ,0<D∧
    (∀z,Λ*‖χ n i z‖<r→‖z-x‖<Rsize*D)∧D/Rsize≤Metric.diam {z:ℂ|Λ*‖χ n i z‖=1}∧
    (∀v:Fin (T.p (n+l)),T.residue n l v 0=i→D/Rsize≤Metric.diam {z:ℂ|‖χ (n+l) v z‖=1})∧
    ∀j:Fin (T.q n),D/Rsize≤c₁*Metric.diam (T.K (n+1) (T.child n i j))

theorem actual_calibrated_geometry_packet_family
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B δ R₀ γ:ℝ}(T:Tower hd c b B)
    (M:Metrics T δ R₀ γ)(hc:c∈RepellingInfinite d)
    (hδ:0<δ)(hγ:0<γ)
    {r Λ Rχ r₀ Ls c₁:ℝ}(hr:1<r)(hΛ:r≤Λ)(hr₀:1<r₀)
    (hLower:r₀<Rχ/(Λ*r))(hUpper:Rχ*r≤R₀)
    (hRootCollar:Pairwise (Disjoint on fun i:Fin (T.p 0)=>
      ActualCircleEnergySeparation.roundInside (T.K 0 i) (T.θ 0 i) (Rχ*r)))
    (hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls)
    (hc₁:0<c₁)(hSep:2*r*c₁≤γ)
    (hIn:r*c₁≤Real.exp (-(2*Real.pi*roundEnergyBound (Rχ/(Λ*r)) Ls+1))/2):
    ∃lmin:ℕ,0<lmin∧∀l≥lmin,Nonempty (ActualCalibratedSideGeometryPacket T l r Λ Rχ r₀ c₁):=by
  obtain ⟨lmin,hlmin,hG⟩:=actual_calibrated_side_geometric_fields T M hc hδ hγ
    hr hΛ hr₀ hLower hUpper hRootCollar hLs0 hLs hc₁ hSep hIn
  refine ⟨lmin,hlmin,?_⟩
  intro l hl
  obtain ⟨χ,β,hQC,hZero,hHol,hχ,hOpen,hClosed,hSib,hNest,hOrb,hPos,hρSib,hρNest,Rsize,hRsize,hSize⟩:=hG l hl
  exact ⟨⟨χ,β,hQC,hZero,hHol,hχ,hOpen,hClosed,hSib,hNest,hOrb,hPos,hρSib,hρNest,Rsize,hRsize,hSize⟩⟩

structure ActualPhysicalMiddlePlan
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx θ Cref:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift:ℝ}{A:ℕ→ℕ→ℝ}
    (R:∀n κ,CommonAngleNativeRankStage X Emax Kshift n (A n κ))(hK:0≤Kshift)
    (Q:∀n i,LocalStrips T n i θ Cref)(l:ℕ)(ya ye yO yI:ℝ) where
  h:ℕ→ℝ
  Lb:ℝ
  hLb:0≤Lb
  hh:∀t,h t∈Ioo 0 θ
  hh0:h 0=ya
  hhl:h l=ye
  choose:∀(O:∀n:ℕ,Fin (T.p (n+l))→Set ℂ),
      (∀n v,descendantPiece T n l v (heightRadius yO) (heightRadius yI)⊆O n v)→
      ∃τ:∀n:ℕ,Fin (T.p (n+l))→ℕ→ℝ→ℂ,
        ∀n v t,t<l→
          let U:=actualNativeDeparture R hK (v.val%T.p (n+t+1)) (n+t)
          let W:=Q (n+t) (T.residue n l v t)
          let j:=actualChildOrdinal T (n+t) (T.residue n l v (t+1))
          Pth 𝔻 (W.oldLift U.label ((h t:ℂ)*I+U.shift))
            (W.childLift j ((h (t+1):ℂ)*I)) (τ n v t)∧
          Bp (O n v) Lb (W.Φ∘τ n v t)

theorem actual_physical_middle_plan_family
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx θ Cref δ R₀ γ Ls:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift:ℝ}{A:ℕ→ℕ→ℝ}
    (R:∀n κ,CommonAngleNativeRankStage X Emax Kshift n (A n κ))(hK:0≤Kshift)
    (M:Metrics T δ R₀ γ)(hB:0<B)(hδ:0<δ)(hR₀:1<R₀)(hγ:0<γ)
    (hθ:0<θ)(hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls)
    (Q:∀n i,LocalStrips T n i θ Cref):
    ∃y₁:ℝ,0<y₁∧∀ya yO yI ye:ℝ,0<ya→ya<yO→0<yI→yI<ye→yO≤y₁→ye≤y₁→
      ∃lmin:ℕ,0<lmin∧∀l≥lmin,Nonempty (ActualPhysicalMiddlePlan R hK Q l ya ye yO yI):=by
  obtain ⟨y₁,hy₁,hP⟩:=actual_choose_shared_physical_block_metric_paths R hK M hB hδ hR₀ hγ hθ hLs0 hLs Q
  refine ⟨y₁,hy₁,?_⟩
  intro ya yO yI ye ha0 haO hi0 hie hO1 he1
  obtain ⟨lmin,hlmin,hL⟩:=hP ya yO yI ye ha0 haO hi0 hie hO1 he1
  refine ⟨lmin,hlmin,?_⟩
  intro l hl
  obtain ⟨h,Lb,hLb,hh,hh0,hhl,hChoose⟩:=hL l hl
  exact ⟨⟨h,Lb,hLb,hh,hh0,hhl,hChoose⟩⟩

structure ActualPhysicalLastPlan
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx θ Cref:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift:ℝ}{A:ℕ→ℕ→ℝ}
    (R:∀n κ,CommonAngleNativeRankStage X Emax Kshift n (A n κ))(hK:0≤Kshift)
    (Q:∀n i,LocalStrips T n i θ Cref)
    (ya yO r:ℝ) where
  y:ℝ
  R₁:ℝ
  R₂:ℝ
  cMax:ℝ
  hy:0<y
  hyA:y<ya
  hR₁:1<R₁
  h₁₂:R₁<R₂
  hcMax:0<cMax
  hCollar:∀n i,ActualCircleEnergySeparation.roundInside (T.K n i) (T.θ n i) R₂⊆
    Lower (T.K n i) (T.P n (T.idx n i)) (1/(4*B))
  choose:∀c₁:ℝ,0<c₁→c₁≤cMax→∃Lb≥(0:ℝ),∀s (κ:Fin (T.p (s+1))) (O:Set ℂ),
      let i:=actualChildParent T s κ
      let j:=actualChildOrdinal T s κ
      sidePiece T s i (heightRadius yO) c₁ r⊆O→
      let U:=actualNativeDeparture R hK κ.val s
      let W:=Q s i
      let x:=orbitMark T (s+1) κ
      let ρ:=c₁*Metric.diam (T.K (s+1) κ)
      ∃g g':ℝ→ℂ,
        Pth 𝔻 (W.oldLift U.label ((ya:ℂ)*I+U.shift)) (W.childLift j ((y:ℂ)*I)) g∧
        Pth (ActualCircleEnergySeparation.roundInside (T.K (s+1) κ) (T.θ (s+1) κ) R₂\closedBall x (ρ/r))
          (ordinaryPx (T.φ (s+1) κ) ((y:ℂ)*I)) (x+(ρ:ℂ)) g'∧
        (∀t∈I₁,x+(((1-t)*ρ:ℝ):ℂ)∈ActualCircleEnergySeparation.roundInside (T.K (s+1) κ) (T.θ (s+1) κ) R₁)∧
        Pth O (ordinaryPx (T.φ s i) ((ya:ℂ)*I)) (x+(ρ:ℂ)) (join (W.Φ∘g) g')∧
        Bp O Lb (join (W.Φ∘g) g')

theorem actual_physical_last_plan
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx θ Cref δ R₀ γ Ls:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift:ℝ}{A:ℕ→ℕ→ℝ}
    (R:∀n κ,CommonAngleNativeRankStage X Emax Kshift n (A n κ))(hK:0≤Kshift)
    (M:Metrics T δ R₀ γ)(hB:0<B)(hδ:0<δ)(hR₀:1<R₀)(hγ:0<γ)
    {ya yO r:ℝ}(hθ:0<θ)(ha0:0<ya)(haO:ya<yO)(hOθ:yO≤θ)(hr:1<r)
    (hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls)
    (Q:∀n i,LocalStrips T n i θ Cref):
    Nonempty (ActualPhysicalLastPlan R hK Q ya yO r):=by
  obtain ⟨y,R₁,R₂,cMax,hy,hyA,hR₁,h₁₂,_,_,hcMax,hCollar,hChoose⟩:=
    actual_choose_all_access_last_metric_paths_outer_margin R hK M hB hδ hR₀ hγ hθ ha0 haO hOθ hr hLs0 hLs Q
  exact ⟨⟨y,R₁,R₂,cMax,hy,hyA,hR₁,h₁₂,hcMax,hCollar,hChoose⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd

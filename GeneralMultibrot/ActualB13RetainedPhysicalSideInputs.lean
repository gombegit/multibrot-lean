/- A physical/native packet contains exactly the inputs of the
actual single-side producer, before any Side or paired comparison
exists. The two towers may use different native lifts and
internal metric heights, but share coarse radii and stride.
Physical size/lift constants are retained separately. -/
module
public import GeneralMultibrot.ActualB13GeneralSideWithNativeRoot
public import GeneralMultibrot.ActualB13CommonSideBounds
@[expose] public section
noncomputable section
open GeneralMultibrot.CanonicalQuadCore (S)
open Set Function Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualB14PieceQc
open GeneralMultibrot.ActualB10BoundedPathClass
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.AnnularCollarCover (annularExp)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 11000000

structure ActualRetainedPhysicalSideInput
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift:ℝ}
    {A0:ℕ→ℕ→ℝ}
    (R:∀n κ,CommonAngleNativeRankStage X Emax Kshift n (A0 n κ))(hK:0≤Kshift)
    (St:StableRankTerminalFamily V)
    (RT:∀n,CommonAngleNativeRankStage X Emax Kshift n (St.seedAngle n))
    (l:ℕ)(r Λ δ ya ye r₀ Rχ c₁ ARoot:ℝ)(Atrue:ℕ→ℝ) where
  θ : ℝ
  Cref : ℝ
  Q : ∀n i,LocalStrips T n i θ Cref
  F : ∀n i,Fin (T.q n)→ℂ→ℂ
  L : ∀n,Fin (T.p n)→ℂ→ℂ
  hΦ : ∀n i,(Q n i).Φ=(V.W n i).Φ
  hChild : ∀n i j,(Q n i).childLift j=((V.W n i).g j).T'∘F n i j
  hFm : ∀n i j,MapsTo (F n i j) (S θ) (S ((V.W n i).childH j))
  hFp : ∀n i j,∀z∈S θ,F n i j (z+1)=F n i j z+1
  hOld : ∀n i j u,(Q (n+1) (T.child n i j)).oldLift u=X.cross.G n i j u∘(Q n i).childLift j
  hLd : ∀n i,DifferentiableOn ℂ (L n i) (S θ)
  hLm : ∀n i,MapsTo (L n i) (S θ) (S ((V.W n i).A.h/2))
  hLP : ∀n i,∀z∈S θ,(V.W n i).A.P (L n i z)=ordinaryPx (V.W n i).A.φ z
  hLlow : ∀n i,∀ε>0,∃s>0,∀z∈S θ,z.im<s→(L n i z).im<ε
  hNorm : ∀n i j,∀z∈S θ,(V.W n i).p ((Q n i).oldLift j z)=
      (V.W n i).D.ψ ((V.W n i).A.J (annularExp (-I*L n i z)))
  δm : ℝ
  R₀ : ℝ
  γ : ℝ
  M₀ : Metrics T δm R₀ γ
  hB : 0<B
  Rsize : ℝ
  Csize : ℝ
  hRsize : 0<Rsize
  hCsize : 0≤Csize
  BC : ActualSideCombinatorics T.p l b δ
  M : ActualSideMetrics hd c T.p l r Λ Rsize Csize δ
  hye : ye<θ
  y : ℝ
  R₁ : ℝ
  R₂ : ℝ
  hy : 0<y
  hyθ : y<θ
  h₁ : 1<R₁
  h₁₂ : R₁<R₂
  hCollar : ∀n i,roundInside (T.K n i) (T.θ n i) R₂⊆
      Lower (T.K n i) (T.P n (T.idx n i)) (1/(4*B))
  χ : ∀n,Fin (T.p n)→ℂ≃ₜℂ
  hχ : ∀n i z,z∉T.K n i → r₀≤‖T.θ n i z‖→χ n i z=T.θ n i z/(Rχ:ℂ)
  hχM : M.χ=actualCoarseχ T χ l
  hρM : M.ρ=actualCoarseρ T c₁ l
  h : ℕ→ℝ
  hh : ∀t,h t∈Ioo 0 θ
  hh0 : h 0=ya
  hhl : h l=ye
  fine : ∀n,Fin (T.p (n+l))→ℕ→ℝ→ℂ
  hFine : ∀n v t,t<l→
        let U:=actualNativeDeparture R hK (v.val%T.p (n+t+1)) (n+t)
        let W:=Q (n+t) (T.residue n l v t)
        let a:=actualChildOrdinal T (n+t) (T.residue n l v (t+1))
        FullPath 𝔻 (W.oldLift U.label ((h t:ℂ)*I+U.shift))
          (W.childLift a ((h (t+1):ℂ)*I)) (fine n v t)
  hτ : ∀j k,
        let n:=l*j
        let v:=actualPhysicalBlockDescendant T n l k
        M.τ j k=concatenate (ordinaryPx (T.φ n (T.residue n l v 0)) ((h 0:ℂ)*I))
          (fun t=>(Q (n+t) (T.residue n l v t)).Φ∘fine n v t) l
  g : ℕ→ℕ→ℝ→ℂ
  g' : ℕ→ℕ→ℝ→ℂ
  hLastData : ∀j k,(hk:k<T.p (l*j+1))→
      let n:=l*j
      let κ:Fin (T.p (n+1)):=⟨k,hk⟩
      let i:=actualChildParent T n κ
      let a:=actualChildOrdinal T n κ
      let U:=actualNativeDeparture R hK k n
      let W:=Q n i
      let x:=actualSideMark d c k
      let ρ:=M.ρ j k
      Pth 𝔻 (W.oldLift U.label ((ya:ℂ)*I+U.shift)) (W.childLift a ((y:ℂ)*I)) (g j k)∧
      Pth (roundInside (T.K (n+1) κ) (T.θ (n+1) κ) R₂\closedBall x (ρ/r))
        (ordinaryPx (T.φ (n+1) κ) ((y:ℂ)*I)) (x+(ρ:ℂ)) (g' j k)∧
      (∀t∈I₁,x+(((1-t)*ρ:ℝ):ℂ)∈roundInside (T.K (n+1) κ) (T.θ (n+1) κ) R₁)∧
      M.σ j k=join (W.Φ∘g j k) (g' j k)
  hRoot : ARoot∈landingAngles d hd c (T.cell 1).y
  hRootOpen : ∀i:Fin (T.p 0),{z:ℂ|‖χ 0 i z‖<1}=
      roundInside (T.K 0 i) (T.θ 0 i) Rχ
  g₀ : Fin (T.p 0)→ℂ→ℂ
  hG₀ : ∀i,OuterAccessLift (V.W 0 i).p (V.W 0 i).R.P
      (V.W 0 i).A.h
      ((V.W 0 i).D.ψ∘(V.W 0 i).A.H∘landedPhysicalRay hd c
        ((criticalIter d c)^[i.val] (T.cell 1).y) ((d:ℝ)^i.val*ARoot)) (g₀ i)
  hRootOld : ∀i j,(Q 0 i).oldLift j=g₀ i ∘ L 0 i
  hAtrue : ∀n,Atrue n∈landingAngles d hd c (T.cell (n+2)).y

theorem ActualRetainedPhysicalSideInput.construct
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift:ℝ}{A0:ℕ→ℕ→ℝ}
    {R:∀n κ,CommonAngleNativeRankStage X Emax Kshift n (A0 n κ)}{hK:0≤Kshift}
    {St:StableRankTerminalFamily V}
    {RT:∀n,CommonAngleNativeRankStage X Emax Kshift n (St.seedAngle n)}
    {l:ℕ}{r Λ δ ya ye r₀ Rχ c₁ ARoot:ℝ}{Atrue:ℕ→ℝ}
    (D:ActualRetainedPhysicalSideInput R hK St RT l r Λ δ ya ye r₀ Rχ c₁ ARoot Atrue)
    (hr:1<r)(hΛ:r≤Λ)(hR:0<Rχ)
    (hya:0<ya)(hyae:ya≤ye)
    (hYa:heightRadius ya=Rχ/Λ)(hYe:heightRadius ye=Rχ)
    (h0a:r₀≤heightRadius ya)(h0e:r₀≤heightRadius ye):
    ∃Ω:ℕ→ℝ→ℂ,∃U:ActualGeneralSide hd c T.p l r Λ D.Rsize D.Csize δ,
      U.toActualSideMetrics=D.M∧
      U.E=(fun j k=>actualStableTrueE St δ Atrue (l*j) k)∧
      U.Eaux=(fun j k=>actualLiteralAllAccessEaux (δ:=δ) St R RT (actualLiteralRootInit T δ ARoot) (l*j) k)∧
      U.ω=actualSideRecursiveOmega D.M Ω∧ActualSharedTau U∧ActualRootSharedLow U:=
  actual_general_side_with_native_root_from_retained_geometry R hK St RT D.Q D.F D.L D.hΦ
    D.hChild D.hFm D.hFp D.hOld D.hLd D.hLm D.hLP D.hLlow D.hNorm D.M₀ D.hB D.BC D.M
    hr hΛ hR hya hyae D.hye hYa hYe h0a h0e D.hy D.hyθ D.h₁ D.h₁₂ D.hCollar D.χ D.hχ D.hχM D.hρM
    D.h D.hh D.hh0 D.hhl D.fine D.hFine D.hτ D.g D.g' D.hLastData D.hRoot D.hRootOpen D.hG₀ D.hRootOld Atrue D.hAtrue

end GeneralMultibrot.ActualNormalizedFilledEnd

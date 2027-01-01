/- Full actual retained geometry Side with its ROOT arm
constructed at the same genuine marked native g₀. No
root reference class, coarse reference class, last class,
or comparison F is taken as hypothesis. -/
module
public import GeneralMultibrot.ActualB13GeneralSideFromActualRetainedGeometry
public import GeneralMultibrot.ActualB13ActualRootRimReferenceAssembly
@[expose] public section
noncomputable section
open GeneralMultibrot.CanonicalQuadCore (S S_mono)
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
set_option maxHeartbeats 15000000

theorem actual_general_side_with_native_root_from_retained_geometry
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx θ Cref δm R₀ γ:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift:ℝ}{A:ℕ→ℕ→ℝ}
    (R:∀n κ,CommonAngleNativeRankStage X Emax Kshift n (A n κ))(hK:0≤Kshift)
    (St:StableRankTerminalFamily V)
    (RT:∀n,CommonAngleNativeRankStage X Emax Kshift n (St.seedAngle n))
    (Q:∀n i,LocalStrips T n i θ Cref)(F:∀n i,Fin (T.q n)→ℂ→ℂ)
    (L:∀n,Fin (T.p n)→ℂ→ℂ)
    (hΦ:∀n i,(Q n i).Φ=(V.W n i).Φ)
    (hChild:∀n i j,(Q n i).childLift j=((V.W n i).g j).T'∘F n i j)
    (hFm:∀n i j,MapsTo (F n i j) (S θ) (S ((V.W n i).childH j)))
    (hFp:∀n i j,∀z∈S θ,F n i j (z+1)=F n i j z+1)
    (hOld:∀n i j u,(Q (n+1) (T.child n i j)).oldLift u=X.cross.G n i j u∘(Q n i).childLift j)
    (hLd:∀n i,DifferentiableOn ℂ (L n i) (S θ))
    (hLm:∀n i,MapsTo (L n i) (S θ) (S ((V.W n i).A.h/2)))
    (hLP:∀n i,∀z∈S θ,(V.W n i).A.P (L n i z)=ordinaryPx (V.W n i).A.φ z)
    (hLlow:∀n i,∀ε>0,∃s>0,∀z∈S θ,z.im<s→(L n i z).im<ε)
    (hNorm:∀n i j,∀z∈S θ,(V.W n i).p ((Q n i).oldLift j z)=
      (V.W n i).D.ψ ((V.W n i).A.J (annularExp (-I*L n i z))))
    (M₀:Metrics T δm R₀ γ)(hB:0<B)
    {l:ℕ}{r Λ Rsize Csize δ ya ye r₀ Rχ y R₁ R₂ c₁:ℝ}
    (BC:ActualSideCombinatorics T.p l b δ)
    (M:ActualSideMetrics hd c T.p l r Λ Rsize Csize δ)
    (hr:1<r)(hΛ:r≤Λ)(hR:0<Rχ)
    (hya:0<ya)(hyae:ya≤ye)(hye:ye<θ)
    (hYa:heightRadius ya=Rχ/Λ)(hYe:heightRadius ye=Rχ)
    (h0a:r₀≤heightRadius ya)(h0e:r₀≤heightRadius ye)
    (hy:0<y)(hyθ:y<θ)(h₁:1<R₁)(h₁₂:R₁<R₂)
    (hCollar:∀n i,roundInside (T.K n i) (T.θ n i) R₂⊆
      Lower (T.K n i) (T.P n (T.idx n i)) (1/(4*B)))
    (χ:∀n,Fin (T.p n)→ℂ≃ₜℂ)
    (hχ:∀n i z,z∉T.K n i → r₀≤‖T.θ n i z‖→χ n i z=T.θ n i z/(Rχ:ℂ))
    (hχM:M.χ=actualCoarseχ T χ l)
    (hρM:M.ρ=actualCoarseρ T c₁ l)
    (h:ℕ→ℝ)(hh:∀t,h t∈Ioo 0 θ)(hh0:h 0=ya)(hhl:h l=ye)
    (fine:∀n,Fin (T.p (n+l))→ℕ→ℝ→ℂ)
    (hFine:∀n v t,t<l→
        let U:=actualNativeDeparture R hK (v.val%T.p (n+t+1)) (n+t)
        let W:=Q (n+t) (T.residue n l v t)
        let a:=actualChildOrdinal T (n+t) (T.residue n l v (t+1))
        FullPath 𝔻 (W.oldLift U.label ((h t:ℂ)*I+U.shift))
          (W.childLift a ((h (t+1):ℂ)*I)) (fine n v t))
    (hτ:∀j k,
        let n:=l*j
        let v:=actualPhysicalBlockDescendant T n l k
        M.τ j k=concatenate (ordinaryPx (T.φ n (T.residue n l v 0)) ((h 0:ℂ)*I))
          (fun t=>(Q (n+t) (T.residue n l v t)).Φ∘fine n v t) l)
    (g g':ℕ→ℕ→ℝ→ℂ)
    (hLastData:∀j k,(hk:k<T.p (l*j+1))→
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
      M.σ j k=join (W.Φ∘g j k) (g' j k))
    {ARoot:ℝ}(hRoot:ARoot∈landingAngles d hd c (T.cell 1).y)
    (hRootOpen:∀i:Fin (T.p 0),{z:ℂ|‖χ 0 i z‖<1}=
      roundInside (T.K 0 i) (T.θ 0 i) Rχ)
    {g₀:Fin (T.p 0)→ℂ→ℂ}
    (hG₀:∀i,OuterAccessLift (V.W 0 i).p (V.W 0 i).R.P (V.W 0 i).A.h
      ((V.W 0 i).D.ψ∘(V.W 0 i).A.H∘landedPhysicalRay hd c
        ((criticalIter d c)^[i.val] (T.cell 1).y) ((d:ℝ)^i.val*ARoot)) (g₀ i))
    (hRootOld:∀i j,(Q 0 i).oldLift j=g₀ i ∘ L 0 i)
    (Atrue:ℕ→ℝ)(hAtrue:∀n,Atrue n∈landingAngles d hd c (T.cell (n+2)).y):
    ∃Ω:ℕ→ℝ→ℂ,∃U:ActualGeneralSide hd c T.p l r Λ Rsize Csize δ,
      U.toActualSideMetrics=M∧
      U.E=(fun j k=>actualStableTrueE St δ Atrue (l*j) k)∧
      U.Eaux=(fun j k=>actualLiteralAllAccessEaux (δ:=δ) St R RT (actualLiteralRootInit T δ ARoot) (l*j) k)∧
      U.ω=actualSideRecursiveOmega M Ω∧ActualSharedTau U∧ActualRootSharedLow U:=by
  have hχ0:∀i:Fin (T.p 0),M.χ 0 i.val=χ 0 i:=by
    intro i
    rw[hχM]
    simp only[actualCoarseχ,Nat.mul_zero,actual_TowerIndex_val]
  have hL0:∀i,MapsTo (L 0 i) (S θ) (S ((V.W 0 i).A.h)):=by
    intro i
    exact (hLm 0 i).mono_right (S_mono (by
      have hp:0<(V.W 0 i).A.h:=(V.W 0 i).A.U.af.h_pos
      linarith))
  obtain ⟨Ω,hΩ,hNative⟩:=actual_root_rim_reference_from_prescribed_native_many R hK Q hΦ BC M hr hR
    (hya.trans_le hyae) hye hYe h0e hRoot (χ 0) hχ0 (fun i=>hχ 0 i) hRootOpen hG₀ hL0 hRootOld
  have hInit:∀k<T.p 1,FullPath (positivePostcritical d c)ᶜ (actualSideStart hd c δ k)
      (phaseDivider T 0 ⟨k%T.p 0,Nat.mod_lt _ (T.p_pos _)⟩) (actualLiteralRootInit T δ ARoot k):=
    fun k hk=>actual_literal_root_init_full T hc BC.δpos hRoot k
  obtain ⟨U,hM,hE,hAux,hω,hS,hR⟩:=actual_general_side_from_actual_retained_geometry R hK St RT Q F L
    hΦ hChild hFm hFp hOld hLd hLm hLP hLlow hNorm M₀ hB BC M hr hΛ hR hya hyae hye hYa hYe h0a h0e
    hy hyθ h₁ h₁₂ hCollar χ hχ hχM hρM h hh hh0 hhl fine hFine hτ g g' hLastData Ω hΩ
    (actualLiteralRootInit T δ ARoot) hInit hNative Atrue hAtrue
  exact ⟨Ω,U,hM,hE,hAux,hω,hS,hR⟩

end GeneralMultibrot.ActualNormalizedFilledEnd

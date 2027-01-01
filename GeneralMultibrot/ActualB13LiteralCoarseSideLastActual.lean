/- Actual final Side.last from the same selected fine block
reference, same calibrated coarse charts, and same terminal
physical B10 g,g′. The terminal native cross uses the literal
unrotated stable seed, rather than reselecting a continuing
rotated rank access. -/
module
public import GeneralMultibrot.ActualB13LiteralCoarseNativeRefInduction
public import GeneralMultibrot.ActualB13ActualStableTerminalLastClass
public import GeneralMultibrot.ActualB13ActualSideFromLastClasses
@[expose] public section
noncomputable section
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal (add_mem)
open Set Function Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualB14PieceQc
open GeneralMultibrot.ActualB10BoundedPathClass
open GeneralMultibrot.AnnularCollarCover (annularExp)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 11000000

theorem actual_literal_coarse_side_last_actual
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
    (Ω:ℕ→ℝ→ℂ)
    (hΩ:∀i<T.p 0,FullPath ({z:ℂ|∀v<T.p 0,1≤‖M.χ 0 v z‖}∩(positivePostcritical d c)ᶜ)
      (actualSideStart hd c δ i) ((M.χ 0 i).symm 1) (Ω i))
    (init:ℕ→ℝ→ℂ)
    (hRef:∀j k,k<T.p (l*j+1)→Lnd (positivePostcritical d c)ᶜ
      (join (actualSideRecursiveOmega M Ω j k) (actualAccessNativeCompletion R hK Q ye (l*j) k))
      (actualLiteralAllAccessRef (δ:=δ) R init (l*j) k)):
    ∀j k,k<T.p (l*j+1)→Lnd (finitePostcritical d c (T.p (l*j+1)))ᶜ
      (join (actualSideRecursiveOmega M Ω j k)
        (join (physicalChartRadial (M.χ j (k%T.p (l*j))) Λ)
          (join (M.σ j k) (fun t=>actualSideMark d c k+(((1-t)*M.ρ j k:ℝ):ℂ)))))
      (actualLiteralAllAccessEaux (δ:=δ) St R RT init (l*j) k):=by
  classical
  intro j k hk
  let n:=l*j
  let κ:Fin (T.p (n+1)):=⟨k,hk⟩
  let i:=actualChildParent T n κ
  let W:=Q n i
  let U:=actualNativeDeparture R hK k n
  let ρ:=M.ρ j k
  let a:=W.oldLift U.label ((ya:ℂ)*I+U.shift)
  let aE:=W.oldLift U.label ((ye:ℂ)*I+U.shift)
  let q₀:=actualNativeBlockTail a
  let qE:=actualNativeBlockTail aE
  let x:=actualSideMark d c k
  let ω:=actualSideRecursiveOmega M Ω j k
  let rad:=physicalChartRadial (M.χ j (k%T.p n)) Λ
  let Ref:=actualLiteralAllAccessRef (δ:=δ) R init n k
  let O:=(positivePostcritical d c)ᶜ
  let P:=finitePostcritical d c (T.p (n+1))
  have hOP:O⊆Pᶜ:=compl_subset_compl.2 (finitePostcritical_subset_positive _ _ _)
  have hΛp:0<Λ:=(zero_lt_one.trans hr).trans_le hΛ
  have hye0:0<ye:=hya.trans_le hyae
  have hΦc:ContinuousOn W.Φ 𝔻:=by
    change ContinuousOn (Q n i).Φ 𝔻
    rw[hΦ]
    exact (actual_retained_b8_projection_continuous_and_base V n i).1
  have hΦm:MapsTo W.Φ 𝔻 O:=by
    change MapsTo (Q n i).Φ 𝔻 O
    rw[hΦ]
    exact actual_B8_projection_avoids_full_positive_orbit hc _
  have hzA:((ya:ℂ)*I+U.shift)∈S θ:=add_mem (by simpa[S] using And.intro hya (hyae.trans_lt hye)) U.shift
  have hzE:((ye:ℂ)*I+U.shift)∈S θ:=add_mem (by simpa[S] using And.intro hye0 hye) U.shift
  have hq₀:FullPath 𝔻 a 0 q₀:=actual_native_block_tail_full (W.oldMaps U.label hzA)
  have hqE:FullPath 𝔻 aE 0 qE:=actual_native_block_tail_full (W.oldMaps U.label hzE)
  have hχi:M.χ j (k%T.p n)=χ n i:=by
    rw[hχM]
    simp only[actualCoarseχ,actualTowerIndex,Nat.mod_mod,n,i,actualChildParent,κ]
  have hRimA:=actual_native_old_rim_projection T n i W (χ n i) hR hya (hyae.trans_lt hye) h0a (hχ _ _) U.label U.shift
  have hRimE:=actual_native_old_rim_projection T n i W (χ n i) hR hye0 hye h0e (hχ _ _) U.label U.shift
  have hCastA:((heightRadius ya:ℂ)/(Rχ:ℂ))=1/(Λ:ℂ):=by rw[hYa,Complex.ofReal_div];field_simp
  have hCastE:((heightRadius ye:ℂ)/(Rχ:ℂ))=1:=by rw[hYe];field_simp
  rw[hCastA] at hRimA
  rw[hCastE] at hRimE
  have hi:i=actualTowerIndex T n k:=rfl
  have hρ:0<ρ:=M.ρ_pos j k hk
  have hχRad:=actual_calibrated_coarse_rim_radial_completion T n i W hya hyae hye hR hΛp hYa hYe h0a
    (χ n i) (hχ _ _) hΦc hΦm U.label U.shift hq₀ hqE
  have hRad:FullPath O (W.Φ aE) (W.Φ a) rad:=by
    have H:=actual_side_parent_radial_safe BC M hr hΛ j (k%T.p n) (Nat.mod_lt _ (T.p_pos _))
    rw[hχi] at H
    simpa only[rad,hχi,aE,a,hRimE,hRimA] using H
  have hPath:=((actual_side_recursive_omega_fields BC M hc.1 hr hΛ Ω hΩ).1 j k hk).mono inter_subset_right
  have hω:FullPath O (actualSideStart hd c δ k) (W.Φ aE) ω:=by
    rw [show M.χ j (k%T.p (l*j)) = χ n i from hχi] at hPath
    simpa only[ω,aE,hRimE] using! hPath
  have hRefE:Lnd O (join ω (W.Φ∘qE)) Ref:=by
    exact hRef j k hk
  have hRefA:=actual_coarse_rim_extend_reference (rad := rad) hω (hqE.compOn hΦc hΦm)
    (by simpa only[rad,hχi] using! hχRad) hRefE
  have hRefA':Lnd O (join (join ω rad) (W.Φ∘q₀)) Ref:=
    (actual_landed_concat_assoc hω hRad (hq₀.compOn hΦc hΦm).asLanded).trans hRefA
  obtain ⟨hG,hG',hR,hσ⟩:=hLastData j k hk
  have hLast:=actual_stable_terminal_metric_last_class St RT hK Q F L hΦ hChild hFm hFp hOld hLd hLm hLP hLlow hNorm
    M₀ hB n κ hy hyθ hρ hr h₁ h₁₂ (hCollar _ _) (hω.cat hRad)
    hG (by simpa only[x,actualSideMark,orbitMark,κ] using! hG')
    (by simpa only[x,actualSideMark,orbitMark,κ] using! hR) hq₀ hRefA'
  let final:=fun t:ℝ=>x+(((1-t)*ρ:ℝ):ℂ)
  have hσP:=actual_side_sigma_safe BC M hr hΛ j k hk
  have hG0:FullPath 𝔻 a (W.childLift (actualChildOrdinal T n κ) ((y:ℂ)*I)) (g j k):=hG
  have hGphys:=hG0.compOn hΦc hΦm
  have hβ0:W.Φ (W.childLift (actualChildOrdinal T n κ) ((y:ℂ)*I))=g' j k 0:=by
    have H:=W.childProject (actualChildOrdinal T n κ) ((y:ℂ)*I) (by simpa[S] using And.intro hy hyθ)
    rw[actualChildParentOrdinal] at H
    exact H.trans hG'.2.2.1.symm
  have hG'P:FullPath Pᶜ (W.Φ (W.childLift (actualChildOrdinal T n κ) ((y:ℂ)*I))) (x+(ρ:ℂ)) (g' j k):=by
    refine ⟨hG'.1,?_,hβ0.symm,hG'.2.2.2⟩
    intro t ht
    by_cases h:t=0
    · rw[h,←hβ0]
      exact hOP (hGphys.2.2.2 ▸ hGphys.2.1 oI)
    · have hu:(t+1)/2∈I₁:=⟨by linarith[ht.1],by linarith[ht.2]⟩
      have hU:=hσP.2.1 hu
      rw[hσ,join,if_neg (by linarith[lt_of_le_of_ne ht.1 (Ne.symm h)]),
        show 2*((t+1)/2)-1=t by ring] at hU
      exact hU
  have hFinal:LandedPath Pᶜ (x+(ρ:ℂ)) x final:=actual_side_round_mark_radius_safe M hr j k hk
  have hAssoc:=actual_landed_concat_assoc (hGphys.mono hOP) hG'P hFinal
  have hW:= (hω.cat hRad).mono hOP
  have hShift:=hW.refl_class.cat hAssoc
    (hW.2.2.2.trans ((join_zero _ _).trans ((join_zero _ _).trans hGphys.2.2.1)).symm)
  have hAssocOuter:=actual_landed_concat_assoc (hω.mono hOP) (hRad.mono hOP)
    (by
      have H:=(hσP.refl_class.cat (Lnd.refl hFinal.1 hFinal.2.1)
        (hσP.2.2.2.trans hFinal.2.2.1.symm)).left_path
      exact ⟨H.1,H.2.1,by rw[join_zero,hσP.2.2.1,hχi,←hRimA],(join_one _ _).trans hFinal.2.2.2⟩)
  have hLast':Lnd Pᶜ (join (join ω rad) (join (W.Φ∘g j k) (join (g' j k) final)))
      (actualLiteralAllAccessEaux (δ:=δ) St R RT init n k):=by
    unfold actualLiteralAllAccessEaux
    rw [show (⟨k%T.p (n+1),Nat.mod_lt _ (T.p_pos _)⟩ : Fin (T.p (n+1))) = κ from Fin.ext (Nat.mod_eq_of_lt hk)]
    exact hLast
  rw[hσ] at hAssocOuter ⊢
  exact hAssocOuter.symm.trans (hShift.trans hLast')

end GeneralMultibrot.ActualNormalizedFilledEnd

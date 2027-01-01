/-  Last access of the actual coarse Side. Its metric g begins
at the already selected parent's native access, and ends at
the physical child ordinary lift. The terminal G is the fixed
UNROTATED seed's selected cross, possibly a different native
label from a continuing fine step. The precise corrected
child deck pin gives the actual σ/round landing class with the
same stable terminal connector that occurs in true E and Eaux. -/
module
public import GeneralMultibrot.ActualB13FineBlockNativeData
public import GeneralMultibrot.ActualB13NativeMetricLastTail
public import GeneralMultibrot.ActualB13NativeMetricLastReference
public import GeneralMultibrot.ActualB13FixedTerminalForwardClass
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualB10BoundedPathClass
open GeneralMultibrot.AnnularCollarCover (annularExp)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 6200000
local notation "𝔻"=>ball (0:ℂ) 1
local notation "I₁"=>Icc (0:ℝ) 1

theorem actual_stable_terminal_metric_last_class
    {d:ℕ}{hd:2≤d}{c:ℂ}{bound:ℕ}{B Hphys m H C Hlink C' Cx θ Cref δ R₀ γ:ℝ}
    {T:Tower hd c bound B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift:ℝ}(St:StableRankTerminalFamily V)
    (RT:∀n,CommonAngleNativeRankStage X Emax Kshift n (St.seedAngle n))(hK:0≤Kshift)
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
    (M:Metrics T δ R₀ γ)(hB:0<B)(n:ℕ)(κ:Fin (T.p (n+1)))
    {y ρ r R₁ R₂:ℝ}(hy:0<y)(hyθ:y<θ)(hρ:0<ρ)(hr:1<r)(hR₁:1<R₁)(h12:R₁<R₂)
    (hCollar:roundInside (T.K (n+1) κ) (T.θ (n+1) κ) R₂⊆
      Lower (T.K (n+1) κ) (T.P (n+1) (T.idx (n+1) κ)) (1/(4*B)))
    {a p:ℂ}{ω g g' q₀ H:ℝ→ℂ}
    (W:FullPath (positivePostcritical d c)ᶜ p ((Q n (actualChildParent T n κ)).Φ a) ω)
    (hG:FullPath 𝔻 a ((Q n (actualChildParent T n κ)).childLift (actualChildOrdinal T n κ) ((y:ℂ)*I)) g)
    (hG':Pth (roundInside (T.K (n+1) κ) (T.θ (n+1) κ) R₂\closedBall (orbitMark T (n+1) κ) (ρ/r))
      (ordinaryPx (T.φ (n+1) κ) ((y:ℂ)*I)) (orbitMark T (n+1) κ+(ρ:ℂ)) g')
    (hRad:∀t∈I₁,orbitMark T (n+1) κ+(((1-t)*ρ:ℝ):ℂ)∈roundInside (T.K (n+1) κ) (T.θ (n+1) κ) R₁)
    (hQ₀:FullPath 𝔻 a 0 q₀)
    (hRef:Lnd (positivePostcritical d c)ᶜ (join ω ((Q n (actualChildParent T n κ)).Φ∘q₀)) H):
    let β:=actualCommonStageBridgePath (RT n) κ
    let η:=join g' (fun t=>orbitMark T (n+1) κ+(((1-t)*ρ:ℝ):ℂ))
    Lnd (finitePostcritical d c (T.p (n+1)))ᶜ
      (join ω (join ((Q n (actualChildParent T n κ)).Φ∘g) η))
      (join (join H β) ((criticalIter d c)^[κ.val]∘(St.terminal n).base.g)):=by
  intro β η
  let i:=actualChildParent T n κ
  let j:=actualChildOrdinal T n κ
  have hChildEq:T.child n i j=κ:=actualChildParentOrdinal _ _ _
  let D:=(RT n).step i j
  let U:=actualNativeDeparture (fun n _=>RT n) hK κ.val (n+1)
  let b:=(Q n i).childLift j ((y:ℂ)*I)
  let b' :=D.G b
  let q₁:=actualNativeBlockTail b'
  have hb:b∈𝔻:=by
    have hb' := hG.2.1 oI
    rw [hG.2.2.2] at hb'
    exact hb'
  have hQ₁:FullPath 𝔻 b' 0 q₁:=actual_native_block_tail_full (D.Gm hb)
  have hz:((y:ℂ)*I)∈S θ:=by simp[S,hy,hyθ]
  have hκCast:(⟨κ.val%T.p (n+1),Nat.mod_lt _ (T.p_pos _)⟩:Fin (T.p (n+1)))=κ:=Fin.ext (Nat.mod_eq_of_lt κ.isLt)
  have hPin:b'=(Q (n+1) κ).oldLift U.label ((y:ℂ)*I+U.shift):=by
    have H:=actual_shared_metric_exit_native_pin (fun n _=>RT n) hK Q F hChild hFm hFp hOld n κ.val ((y:ℂ)*I) hz
    rw [hκCast] at H
    exact H
  have hRing:(V.W (n+1) κ).p b'=(V.W (n+1) κ).D.ψ
      ((V.W (n+1) κ).A.J (annularExp (-I*L (n+1) κ ((y:ℂ)*I+U.shift)))):=by
    rw[hPin]
    exact hNorm (n+1) κ U.label _ (add_mem hz U.shift)
  let x:=orbitMark T (n+1) κ
  let h:ℝ→ℂ:=(criticalIter d c)^[κ.val]∘(St.terminal n).base.g
  have hChildTail:LandedPath (phaseHost T (n+1) κ\{x}) (phaseDivider T (n+1) κ) x h:=
    actual_forward_connector_landed_in_single_cell (St.terminal n).base.proper κ ((St.terminal n).base.cells κ)
  have hRad':∀t∈I₁,x+(((1-t)*ρ:ℝ):ℂ)∈roundInside (T.K (n+1) κ) (T.θ (n+1) κ) R₂:=by
    intro t ht
    rcases hRad t ht with h|h
    · exact Or.inl h
    · exact Or.inr ⟨h.1,h.2.trans h12⟩
  have hLast:=actual_native_metric_last_tail V M hB (n+1) κ hy hyθ (hR₁.trans h12) hρ hr hCollar
    (hLd (n+1) κ) ((hLm (n+1) κ).mono_right (S_mono (by
      have hp:0<(V.W (n+1) κ).A.h:=(V.W (n+1) κ).A.U.af.h_pos
      linarith))) (hLP (n+1) κ) (hLlow (n+1) κ) U.shift hRing hQ₁ hG' hRad' hChildTail
  have hLast':Lnd (finitePostcritical d c (T.p (n+1)))ᶜ η (join ((Q (n+1) κ).Φ∘q₁) h):=by
    simpa only[η,hΦ] using! hLast
  have hTails:=actual_forward_access_family (St.terminal n).base.proper.1 (St.terminal n).base.proper.2.1
    (St.terminal n).base.proper.2.2.1 (St.terminal n).base.proper.2.2.2
  have hTail:LandedPath (finitePostcritical d c (T.p (n+1)))ᶜ
      ((Q (n+1) κ).Φ 0) x h:=by
    have h0: (Q (n+1) κ).Φ 0=phaseDivider T (n+1) κ:=by
      rw[hΦ];exact (actual_retained_b8_projection_continuous_and_base V (n+1) κ).2
    rw[h0]
    simpa only[h,x,phaseDivider,orbitMark,forwardAccess,Nat.add_sub_cancel] using! hTails.1 (κ.val+1) ⟨by omega,by have :=κ.isLt;omega⟩
  have hη:LandedPath (finitePostcritical d c (T.p (n+1)))ᶜ ((Q n i).Φ b) x η:=by
    have hStart: (Q n i).Φ b=ordinaryPx (T.φ (n+1) κ) ((y:ℂ)*I):=by
      have H:=(Q n i).childProject j _ hz
      rw[hChildEq] at H
      exact H
    refine ⟨hLast'.left_path.1,hLast'.left_path.2.1,?_,?_⟩
    · dsimp only [η]
      rw[join_zero,hG'.2.2.1,←hStart]
    · simp[η,x,join_one]
  have hBridge:= (actual_common_stage_literal_bridge (RT n) i j).2
  have hBeta:EqOn ((Q (n+1) κ).Φ∘D.path) β I₁:=by
    rw [hChildEq] at hBridge
    rw [hΦ]
    exact hBridge
  have hProj:∀z∈𝔻,(Q (n+1) κ).Φ (D.G z)=(Q n i).Φ z:=by
    intro z hz
    have hGz := D.Gphys z hz
    rw [hChildEq] at hGz
    simpa only [hΦ] using! hGz
  have hSub:(positivePostcritical d c)ᶜ⊆(finitePostcritical d c (T.p (n+1)))ᶜ:=
    compl_subset_compl.2 (finitePostcritical_subset_positive _ _ _)
  have hcA:ContinuousOn (Q n i).Φ 𝔻:=by rw[hΦ];exact (actual_retained_b8_projection_continuous_and_base V n i).1
  have hcB:ContinuousOn (Q (n+1) κ).Φ 𝔻:=by rw[hΦ];exact (actual_retained_b8_projection_continuous_and_base V (n+1) κ).1
  have hmA:MapsTo (Q n i).Φ 𝔻 (positivePostcritical d c)ᶜ:=by rw[hΦ];exact actual_B8_projection_avoids_full_positive_orbit hc _
  have hmB:MapsTo (Q (n+1) κ).Φ 𝔻 (positivePostcritical d c)ᶜ:=by rw[hΦ];exact actual_B8_projection_avoids_full_positive_orbit hc _
  exact actual_native_metric_last_reference hSub hcA hmA hcB hmB D.Gd.continuousOn D.Gm hProj
    W hG hQ₀ hQ₁ D.pathDisk hBeta hRef hTail hη hLast'

end GeneralMultibrot.ActualNormalizedFilledEnd

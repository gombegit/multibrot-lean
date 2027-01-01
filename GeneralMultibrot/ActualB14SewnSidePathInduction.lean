/-  The global sewn comparison of local piece paths implies
comparison of every actual metric reference Eaux by induction
on the full coarse-level depth. Every step is in the same
finite marked complement of the FINAL horizon. -/
module
public import GeneralMultibrot.ActualB14SidePcExComparisonInputs
public import GeneralMultibrot.ActualB14UniformMetricTrueAccessCmp
@[expose] public section
noncomputable section
open Set Function Topology Complex Metric
open GeneralMultibrot GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 4000000
variable {d:ℕ}{hd:2≤d}{a b:ℂ}{p:ℕ→ℕ}{l Bnd:ℕ}{r Λ R C δ:ℝ}
    (B:ActualSideCombinatorics p l Bnd δ)(S:ActualGeneralSide hd a p l r Λ R C δ)(T:ActualGeneralSide hd b p l r Λ R C δ)

def actualSideTerminalRadius (d:ℕ)(a:ℂ)(ρ:ℕ→ℕ→ℝ)(j k:ℕ)(t:ℝ):ℂ:=
  actualSideMark d a k+(((1-t)*ρ j k:ℝ):ℂ)

include B in
theorem actual_sewn_side_metric_reference_induction
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d)(hr:1<r)(hΛ:r≤Λ)(N:ℕ)(J:ℂ≃ₜℂ)
    (hOuter:∀t≥δ,∀θ:ℝ,J (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))
    (hMark:∀k<p (l*N+1),J (actualSideMark d a k)=actualSideMark d b k)
    (hRoot:∀k<p (l*0+1),Lnd (finitePostcritical d b (p (l*N+1)))ᶜ (J∘S.ω 0 k) (T.ω 0 k))
    (hRad:∀j≤N,∀i<p (l*j),EqOn (J∘physicalChartRadial (S.χ j i) Λ) (physicalChartRadial (T.χ j i) Λ) (Icc 0 1))
    (hTau:∀j<N,∀k<p (l*(j+1)+1),Lnd (finitePostcritical d b (p (l*N+1)))ᶜ (J∘S.τ j k) (T.τ j k))
    (hSig:∀k<p (l*N+1),Lnd (finitePostcritical d b (p (l*N+1)))ᶜ (J∘S.σ N k) (T.σ N k))
    (hLastRad:∀k<p (l*N+1),EqOn (J∘actualSideTerminalRadius d a S.ρ N k)
      (actualSideTerminalRadius d b T.ρ N k) (Icc 0 1)):
    ∀k<p (l*N+1),Lnd (finitePostcritical d b (p (l*N+1)))ᶜ (J∘S.Eaux N k) (T.Eaux N k):=by
  let M:=p (l*N+1)
  let U:=(finitePostcritical d a M)ᶜ
  let V:=(finitePostcritical d b M)ᶜ
  have hMap:MapsTo J U V:=actual_F_maps_finite_prefix_compl J hMark
  have ma:(positivePostcritical d a)ᶜ⊆U:=compl_subset_compl.2 (finitePostcritical_subset_positive _ _ _)
  have mb:(positivePostcritical d b)ᶜ⊆V:=compl_subset_compl.2 (finitePostcritical_subset_positive _ _ _)
  have hOrds:∀j≤N,∀k<p (l*j+1),Lnd V (J∘S.ω j k) (T.ω j k):=by
    intro j
    induction j with
    | zero=>intro _ k hk;exact hRoot k hk
    | succ j ih=>
      intro hj k hk
      let i:=k%p (l*j)
      let e:=actualSideParent p l j k
      have hi:i<p (l*j):=Nat.mod_lt _ (side_period_pos B _)
      have he:e<p (l*j+1)∧e%p (l*j)=i:=B.parent j k hk
      have hH:=(actual_side_high_positive_full (hd:=hd) B hb j k).mono mb
      have hHigh:Lnd V (J∘actualSideHigh hd a δ p l j k) (actualSideHigh hd b δ p l j k):=
        hH.refl_class.congr (fun t ht=>(actual_side_high_pair_eq (hd:=hd) B J hOuter j k ht).symm) (fun t _=>rfl)
      have hΩ:=(actual_side_omega_positive_full S he.1).mono ma
      rw[he.2] at hΩ
      have hR:=(actual_side_parent_radial_safe B S.toActualSideMetrics hr hΛ j i hi).mono ma
      have hR':=(actual_side_parent_radial_safe B T.toActualSideMetrics hr hΛ j i hi).mono mb
      have hT:=(actual_side_tau_safe B S.toActualSideMetrics hr hΛ j k hk).mono ma
      have hRad':Lnd V (J∘physicalChartRadial (S.χ j i) Λ) (physicalChartRadial (T.χ j i) Λ):=
        hR'.refl_class.congr (fun t ht=>(hRad j (by omega) i hi ht).symm) (fun t _=>rfl)
      have hRT:=hRad'.cat (hTau j (by omega) k hk) (congrArg J (hR.2.2.2.trans hT.2.2.1.symm))
      have hW:=ih (by omega) e he.1
      have hWRT:=hW.cat hRT (by rw[Function.comp_apply,join_zero,Function.comp_apply];exact congrArg J (hΩ.2.2.2.trans hR.2.2.1.symm))
      have hHa:=(actual_side_high_positive_full (hd:=hd) B ha j k).mono ma
      have hChain:=hHigh.cat hWRT (by rw[Function.comp_apply,join_zero,Function.comp_apply];exact congrArg J (hHa.2.2.2.trans hΩ.2.2.1.symm))
      have hBoth:Lnd V (J∘join (actualSideHigh hd a δ p l j k) (join (S.ω j e)
          (join (physicalChartRadial (S.χ j i) Λ) (S.τ j k))))
          (join (actualSideHigh hd b δ p l j k) (join (T.ω j e)
          (join (physicalChartRadial (T.χ j i) Λ) (T.τ j k)))):=by simpa only[comp_join_eq] using hChain
      exact ((S.step j k hk).mono ma |>.comp J.continuous hMap).trans (hBoth.trans ((T.step j k hk).mono mb).symm)
  intro k hk
  let i:=k%p (l*N)
  have hi:i<p (l*N):=Nat.mod_lt _ (side_period_pos B _)
  have hΩ:=(actual_side_omega_positive_full S hk).mono ma
  have hR:=(actual_side_parent_radial_safe B S.toActualSideMetrics hr hΛ N i hi).mono ma
  have hR':=(actual_side_parent_radial_safe B T.toActualSideMetrics hr hΛ N i hi).mono mb
  have hSigA:=actual_side_sigma_safe B S.toActualSideMetrics hr hΛ N k hk
  have hZA:=actual_side_round_mark_radius_safe S.toActualSideMetrics hr N k hk
  have hZB:=actual_side_round_mark_radius_safe T.toActualSideMetrics hr N k hk
  have hRclass:Lnd V (J∘physicalChartRadial (S.χ N i) Λ) (physicalChartRadial (T.χ N i) Λ):=
    hR'.refl_class.congr (fun t ht=>(hRad N le_rfl i hi ht).symm) (fun t _=>rfl)
  have hZclass:Lnd V (J∘actualSideTerminalRadius d a S.ρ N k) (actualSideTerminalRadius d b T.ρ N k):=
    (Lnd.refl hZB.1 hZB.2.1).congr (fun t ht=>(hLastRad k hk ht).symm) (fun t _=>rfl)
  have hSZ:=(hSig k hk).cat hZclass (congrArg J (hSigA.2.2.2.trans hZA.2.2.1.symm))
  have hRSZ:=hRclass.cat hSZ (by rw[Function.comp_apply,join_zero,Function.comp_apply];exact congrArg J (hR.2.2.2.trans hSigA.2.2.1.symm))
  have hWSZ:=(hOrds N le_rfl k hk).cat hRSZ (by rw[Function.comp_apply,join_zero,Function.comp_apply];exact congrArg J (hΩ.2.2.2.trans hR.2.2.1.symm))
  have hBoth:Lnd V (J∘join (S.ω N k) (join (physicalChartRadial (S.χ N i) Λ)
      (join (S.σ N k) (actualSideTerminalRadius d a S.ρ N k))))
      (join (T.ω N k) (join (physicalChartRadial (T.χ N i) Λ)
      (join (T.σ N k) (actualSideTerminalRadius d b T.ρ N k)))):=by simpa only[comp_join_eq] using hWSZ
  exact ((S.last N k hk).comp J.continuous hMap).symm.trans (hBoth.trans (T.last N k hk))

end GeneralMultibrot.ActualB14PieceQc

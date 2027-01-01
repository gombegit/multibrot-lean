/- Source-only. Literal σ terminal part g' and its ACTUAL affine
hole radial completion compare to the straight native child tail
and the fixed actual old-mark connector. The initial universal
point is the same chosen shifted native lift; only after its p
projection do we pass to the one-prefix normalized filled disk.
No homotopy is used as a substitute for metric control. -/
module
public import GeneralMultibrot.ActualB13FilledDiskPrefixStabilization
public import GeneralMultibrot.ActualB13FullOrbitAvoidance
public import GeneralMultibrot.ActualB13MetricSideTerminalClass
public import GeneralMultibrot.ActualB13OrdinaryRoundDescentInFilledChart
public import GeneralMultibrot.ActualB13RetainedFullOrdinaryPinProvider
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualB10BoundedPathClass
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.AnnularCollarCover (annularExp)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1
set_option maxHeartbeats 8000000

theorem actual_native_metric_last_tail
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C δ R₀ γ:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    (V:RetainedB8Tower T hc Hphys m H C)(M:Metrics T δ R₀ γ)(hB:0<B)
    (n:ℕ)(i:Fin (T.p n)){θ s R ρ r:ℝ}
    (hs:0<s)(hsθ:s<θ)(hR:1<R)(hρ:0<ρ)(hr:1<r)
    (hCollar:roundInside (T.K n i) (T.θ n i) R⊆Lower (T.K n i) (T.P n (T.idx n i)) (1/(4*B)))
    {L:ℂ→ℂ}(hLd:DifferentiableOn ℂ L (S θ))
    (hLm:MapsTo L (S θ) (S ((V.W n i).A.h)))
    (hLP:∀z∈S θ,(V.W n i).A.P (L z)=ordinaryPx (V.W n i).A.φ z)
    (hLlow:∀ε>0,∃δ>0,∀z∈S θ,z.im<δ→(L z).im<ε)
    (k:ℤ){a:ℂ}{q g' h:ℝ→ℂ}:
    let W:=V.W n i
    let U:=roundInside (T.K n i) (T.θ n i) R
    let x:=criticalOrbit d c (i.val+1)
    let z:=ordinaryPx (T.φ n i) ((s:ℂ)*I)
    let P:=finitePostcritical d c (T.p n)
    W.p a=W.D.ψ (W.A.J (annularExp (-I*L ((s:ℂ)*I+k))))→
    FullPath 𝔻 a 0 q→
    Pth (U\closedBall x (ρ/r)) z (x+(ρ:ℂ)) g'→
    (∀t∈I₁,x+(((1-t)*ρ:ℝ):ℂ)∈U)→
    LandedPath (phaseHost T n i\{x}) (phaseDivider T n i) x h→
    Lnd Pᶜ (join g' (fun t:ℝ=>x+(((1-t)*ρ:ℝ):ℂ))) (join (W.Φ∘q) h):=by
  intro W U x z P hPin hQ hG hRad hH
  obtain ⟨Host⟩:=actual_phase_petal_host_data V n i
  have hx:x∈T.K n i:=actual_tower_prefix_point_mem_own_flower T n i
  have hxP:x∈P:=⟨i.val+1,⟨by omega,by have:=i.isLt;omega⟩,rfl⟩
  have hOnly:U∩P⊆{x}:=actual_B10_produced_ordinary_collar_sole_prefix T M hc hB n i hCollar
  have hGeo:=T.flower_geometry hc n i
  have hzOff:z∉T.K n i:=by
    apply (T.exterior n i).phi_maps
    change 1<‖exp (-2*(Real.pi:ℂ)*I*((s:ℂ)*I))‖
    rw[ordinaryPx_norm_arg]
    apply Real.one_lt_exp_iff.2
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero]
    positivity
  have hzU:z∈U:=hG.2.2.1 ▸ (hG.2.1 zI).1
  have hsR:Real.exp (2*Real.pi*s)<R:=by
    rcases hzU with h|h
    · exact False.elim (hzOff h)
    · have H:=h.2
      rw[show z=ordinaryPx (T.φ n i) ((s:ℂ)*I) from rfl,
        ordinaryPx_theta_norm (T.exterior n i) (by simpa using hs)] at H
      simpa using H
  have hRadL:LandedPath (U\{x}) (x+(ρ:ℂ)) x
      (fun t:ℝ=>x+(((1-t)*ρ:ℝ):ℂ)):=by
    refine ⟨by fun_prop,?_,by simp,by simp⟩
    intro t ht
    refine ⟨hRad t (landed_sub ht),?_⟩
    intro he
    have H:x+(((1-t)*ρ:ℝ):ℂ)=x:=mem_singleton_iff.1 he
    have H':(((1-t)*ρ:ℝ):ℂ)=0:=add_left_cancel (H.trans (add_zero x).symm)
    exact (mul_pos (sub_pos.2 ht.2) hρ).ne' (by exact_mod_cast H')
  have hG':FullPath (U\{x}) z (x+(ρ:ℂ)) g':=by
    refine ⟨hG.1,?_,hG.2.2.1,hG.2.2.2⟩
    intro t ht
    have H:=hG.2.1 ht
    refine ⟨H.1,?_⟩
    intro he
    exact H.2 (mem_singleton_iff.1 he ▸ mem_closedBall_self (show 0≤ρ/r by positivity))
  let η:=join g' (fun t:ℝ=>x+(((1-t)*ρ:ℝ):ℂ))
  have hη:LandedPath (U\{x}) z x η:=by
    refine ⟨join_continuous hG'.1 hRadL.1 (hG'.2.2.2.trans hRadL.2.2.1.symm),?_,
      (join_zero _ _).trans hG'.2.2.1,(join_one _ _).trans hRadL.2.2.2⟩
    intro t ht
    dsimp[η,ActualB13LandedPathClass.join];split_ifs with e
    · exact hG'.2.1 ⟨by linarith[ht.1],by linarith⟩
    · exact hRadL.2.1 ⟨by linarith,by linarith[ht.2]⟩
  let L':ℂ→ℂ:=fun z=>L (z+k)
  have hL'm:MapsTo L' (S θ) (S W.A.h):=fun z hz=>hLm (add_mem hz k)
  have hL'd:DifferentiableOn ℂ L' (S θ):=
    hLd.comp (differentiableOn_id.add_const _) (fun z hz=>add_mem hz k)
  have hL'P:∀z∈S θ,W.A.P (L' z)=ordinaryPx W.A.φ z:=by
    intro z hz
    exact (hLP _ (add_mem hz k)).trans (ordinaryPx_add_int _ _ _)
  have hL'low:∀ε>0,∃δ>0,∀z∈S θ,z.im<δ→(L' z).im<ε:=by
    intro ε hε
    obtain ⟨δ,hδ,H⟩:=hLlow ε hε
    exact ⟨δ,hδ,fun z hz h=>H _ (add_mem hz k) (by simpa using h)⟩
  have hPfin:P.Finite:=finitePostcritical_finite d c (T.p n)
  have hη':LandedPath (roundInside (T.K n i) W.A.θ R\{x})
      (ordinaryPx W.A.φ ((s:ℂ)*I)) x η:=by simpa[U,z,W.phyφ,W.phyθ] using hη
  obtain ⟨ζ,hζc,hζm,hζ0,hζ1,hζP,hClass⟩:=actual_ordinary_round_descent_in_filled_chart
    W.A W.D hGeo.1 hGeo.2.1 hPfin Host.hostOpen Host.hostPetals Host.gd.continuousOn
    Host.gm Host.physical Host.cap hs hsθ hR hsR hL'd hL'm hL'P hL'low hx hxP
    (by simpa[W.phyθ,U] using hOnly) hη'
  obtain ⟨hv,hvP,hUniq⟩:=actual_filled_disk_prefix_unique hc n i W le_rfl
  let v:=W.D.ψ (W.A.H x)
  have hζ0':ζ 0=W.p a:=hζ0.trans hPin.symm
  have hζSafe:LandedPath (𝔻\{v}) (W.p a) v ζ:=by
    refine ⟨hζc,?_,hζ0',hζ1⟩
    intro t ht
    refine ⟨hζm (landed_sub ht),?_⟩
    intro he
    have H:=hζP.2.1 ht
    change W.σ (ζ t)∉P at H
    rw[mem_singleton_iff.1 he,hvP] at H
    exact H hxP
  have hqM:MapsTo (W.p∘q) I₁ 𝔻:=(W.cover.maps.mono_right sdiff_subset).comp hQ.2.1
  have hqSafe:FullPath (𝔻\{v}) (W.p a) (W.p 0) (W.p∘q):=by
    refine ⟨W.cover.diff.continuousOn.comp hQ.1 hQ.2.1,?_,
      congrArg W.p hQ.2.2.1,congrArg W.p hQ.2.2.2⟩
    intro t ht
    refine ⟨hqM ht,?_⟩
    intro he
    have H:=actual_B8_projection_avoids_full_positive_orbit hc W (hQ.2.1 ht)
    change W.σ (W.p (q t))∉positivePostcritical d c at H
    change W.p (q t)∈{v} at he
    rw[mem_singleton_iff.1 he,hvP] at H
    exact H (finitePostcritical_subset_positive d c _ hxP)
  have hHfull:MapsTo h I₁ (phaseHost T n i):=by
    intro t ht
    by_cases e:t=1
    · rw[e,hH.2.2.2];exact Host.hostPetals hx
    · exact (hH.2.1 ⟨ht.1,lt_of_le_of_ne ht.2 e⟩).1
  have hGv:Host.g x=v:=Host.cap _ hx
  have hRefTail:LandedPath (𝔻\{v}) (W.p 0) v (Host.g∘h):=by
    refine ⟨Host.gd.continuousOn.comp hH.1 hHfull,?_,?_,?_⟩
    · intro t ht
      have H:=hH.2.1 ht
      refine ⟨Host.gm H.1,?_⟩
      intro he
      exact H.2 (mem_singleton_iff.2 (Host.gi H.1 (Host.hostPetals hx)
        ((mem_singleton_iff.1 he).trans hGv.symm)))
    · simp[hH.2.2.1,Host.divider,W]
    · simp[hH.2.2.2,hGv]
  have hRef:LandedPath (𝔻\{v}) (W.p a) v (join (W.p∘q) (Host.g∘h)):=by
    refine ⟨join_continuous hqSafe.1 hRefTail.1 (hqSafe.2.2.2.trans hRefTail.2.2.1.symm),
      ?_,(join_zero _ _).trans hqSafe.2.2.1,(join_one _ _).trans hRefTail.2.2.2⟩
    intro t ht
    dsimp[ActualB13LandedPathClass.join];split_ifs with e
    · exact hqSafe.2.1 ⟨by linarith[ht.1],by linarith⟩
    · exact hRefTail.2.1 ⟨by linarith,by linarith[ht.2]⟩
  have hσ:ContinuousOn W.σ 𝔻:=W.A.Qdiff.continuousOn.comp W.D.φd.continuousOn W.D.φb.mapsTo
  have hCompare:=actual_filled_disk_one_prefix_landed_class hσ (hqSafe.2.2.1 ▸ (hqSafe.2.1 zI).1)
    hv hUniq hζSafe hRef
  exact hClass.trans (hCompare.congr (fun _ _=>rfl) (by
    intro t ht
    change W.σ (join (W.p∘q) (Host.g∘h) t)=join (W.Φ∘q) h t
    dsimp[ActualB13LandedPathClass.join];split_ifs with e
    · rfl
    · exact Host.physical _ (hHfull ⟨by linarith,by linarith[ht.2]⟩)))

end GeneralMultibrot.ActualNormalizedFilledEnd

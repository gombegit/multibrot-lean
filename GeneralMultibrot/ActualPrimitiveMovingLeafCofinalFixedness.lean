/- Transfer true local aligned same-multiplier charts to the SAME moving
projector family. A bad leaf at infinitely many reference labels yields
one bad input per label arbitrarily close to its actual reference, with
globally joint forward/inverse chart limits obtained from growing compact
balls. The actual varying-label idempotence then contradicts badness.
The geometric Selection premise is exactly the output required from the
uniform fixed-multiplier cap/nearby-frame construction, not residual
fixedness. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMovingLabelIdempotence
public import GeneralMultibrot.ActualPrimitiveBoundaryProjectionMovingFamilyFullData
public import GeneralMultibrot.ActualPrimitiveUniformExternalMark
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMovingLabelIdempotence
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveUniformMatedReturnJetLimit
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveExteriorMating
namespace GeneralMultibrot.ActualPrimitiveMovingLeafCofinalFixedness
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem actual_cofinal_moving_leaf_fixedness
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    {X:Set ℂ}{q₀:Tan d X}(hBase:EqOn (fn q₀) (conjugateIter d y H) X)
    {a' a h b c E:ℝ}(ha':0<a')(haa:a'<a)(hah:a<h)
    (hbc:b<c)(hac:a<c/(d:ℝ)){e:ℝ}(hce:c/(d:ℝ)<e)(heE:e<E)(heb:e<b)
    {χ:ℂ→ℝ}(hLow:∀z,matedGreen d y H z≤a'→χ z=0)
    (hPlateau:∀z,matedGreen d y H z∈Icc a b→χ z=1)
    (hHigh:∀z,c≤matedGreen d y H z→χ z=0)
    (P:Projection d y H X q₀ a' a h b c E χ)
    {labels:ℕ→ℂ}(hLabels:∀j,labels j∈multibrotSet d)(hLim:Tendsto labels atTop (𝓝 y))
    {pbase:ℕ→Tan d X}(hPbase:Tendsto pbase atTop (𝓝 q₀))
    {R:ℕ→ℂ≃ₜℂ}{G:ℂ≃ₜℂ}
    (hRJ:∀z,Joint (fun j=>⇑(R j)) G z)
    (hRI:∀z,Joint (fun j=>⇑((R j).symm)) G.symm z)
    (hG0:G 0=0)(hExt:∀z∉filledJuliaSet d y,G z=H z)
    {D:(ℕ×Tan d X)→ℂ≃ₜℂ}{u:(ℕ×Tan d X)→ℂ}
    (hDsmall:∀ε>0,∀ᶠ i in atTop×ˢ𝓝 q₀,∀z,dist (D i z) z<ε)
    (hU:Tendsto u (atTop×ˢ𝓝 q₀) (𝓝 1))
    {r:ℝ}(hr:0<r)(hrP:ball q₀ r⊆ball q₀ P.ε)
    (g:ℕ→Tan d X→Tan d (cap d y H E))
    (hCharts:∀j q,q∈ball q₀ r→∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,∃L:ℂ→ℂ,
      IsQCAnalytic J β∧J 0=0∧
      (∀z,J z=u (j,q)*(D (j,q) (R j z)-D (j,q) (R j 0)))∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d (labels j)→DifferentiableAt ℂ J z)∧
      EqOn (fn (g j q)) (conjugateIter d (labels j) J) (closure (cap d y H E))∧
      (∀z,c/(d:ℝ)<greenPotential d (labels j) z→L (J z)=P.Φ q
        (H (cross d hd (labels j) y z)))∧
      DifferentiableOn ℂ L (J '' {z|c/(d:ℝ)<greenPotential d (labels j) z}))
    (μ:ℕ→Tan d X→ℂ)
    (hSelect:∀j,(¬∀ᶠ q in 𝓝 (pbase j),μ j q=μ j (pbase j)→ g j q=tanRestrict P.sub q)→
      ∀δ>0,∀B>0,pbase j∈ball q₀ r→
      ∃q:Tan d X,q∈ball q₀ r∧dist q (pbase j)<δ∧μ j q=μ j (pbase j)∧
        g j q≠tanRestrict P.sub q∧∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,
        IsQCAnalytic J β∧J 0=0∧
        (∀ᵐ z:ℂ,z∈filledJuliaSet d (labels j)→DifferentiableAt ℂ J z)∧
        (∀z,J z∈cap d y H E→fn q (J z)=J (criticalIter d (labels j) z))∧
        (∀z∈closedBall (0:ℂ) B,dist (J z) (R j z)<δ)∧
        (∀z∈closedBall (0:ℂ) B,dist (J.symm z) ((R j).symm z)<δ)):
    ∀ᶠ j in atTop,∀ᶠ q in 𝓝 (pbase j),μ j q=μ j (pbase j)→ g j q=tanRestrict P.sub q:=by
  by_contra hn
  have hBad:∃ᶠ j in atTop,¬∀ᶠ q in 𝓝 (pbase j),μ j q=μ j (pbase j)→ g j q=tanRestrict P.sub q:=
    not_eventually.1 hn
  have hNear:∀ᶠ j in atTop,pbase j∈ball q₀ r:=hPbase.eventually_mem (ball_mem_nhds _ hr)
  obtain ⟨φ,hφ,hBadφ⟩:=extraction_of_frequently_atTop (hBad.and_eventually hNear)
  let δ(n:ℕ):ℝ:=1/((n:ℝ)+1)
  have hδ(n:ℕ):0<δ n:=by dsimp[δ];positivity
  have hδLim:Tendsto δ atTop (𝓝 0):=by simpa[δ] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
  choose q hq hqδ hμ hqBad J₁ β₁ hJ₁ hJ10 hHy₁ hConj₁ hClose hCloseI using
    fun n=>hSelect (φ n) (hBadφ n).1 (δ n) (hδ n) ((n:ℝ)+1) (by positivity) (hBadφ n).2
  have hqLim:Tendsto q atTop (𝓝 q₀):=by
    apply tendsto_iff_dist_tendsto_zero.2
    have hDist:Tendsto (fun n=>dist (q n) (pbase (φ n))) atTop (𝓝 0):=
      squeeze_zero (fun n=>dist_nonneg) (fun n=>(hqδ n).le) hδLim
    have hP:=tendsto_iff_dist_tendsto_zero.1 (hPbase.comp hφ.tendsto_atTop)
    exact squeeze_zero (fun n=>dist_nonneg) (fun n=>dist_triangle _ (pbase (φ n)) _) (by simpa using hDist.add hP)
  choose J₀ β₀ L hJ₀ hJ00 hJform hHy₀ hEq hLeq hLhol using fun n=>hCharts (φ n) (q n) (hq n)
  have hIdx:Tendsto (fun n:ℕ=>(φ n,q n)) atTop (atTop×ˢ𝓝 q₀):=hφ.tendsto_atTop.prodMk hqLim
  have hUI:Tendsto (fun n=>u (φ n,q n)) atTop (𝓝 1):=hU.comp hIdx
  have hDI:∀ε>0,∀ᶠ n in atTop,∀z,dist (D (φ n,q n) z) z<ε:=fun ε hε=>hIdx.eventually (hDsmall ε hε)
  have hJ₀J:∀z,Joint (fun n=>⇑(J₀ n)) G z:=by
    intro z
    have hn:Tendsto (@Prod.fst ℕ ℂ) (atTop×ˢ𝓝 z) atTop:=tendsto_fst
    have hD':∀ε>0,∀ᶠ v:ℕ × ℂ in atTop×ˢ𝓝 z,∀w,dist (D (φ v.1,q v.1) w) w<ε:=
      fun ε hε=>hn.eventually (hDI ε hε)
    have hA: Tendsto (fun v:ℕ × ℂ=>D (φ v.1,q v.1) (R (φ v.1) v.2))
        (atTop×ˢ𝓝 z) (𝓝 (G z)):=
      (actual_near_identity_apply_filter hD' ((hRJ z).at (hφ.tendsto_atTop.comp hn) tendsto_snd)).1
    have hB: Tendsto (fun v:ℕ × ℂ=>D (φ v.1,q v.1) (R (φ v.1) 0))
        (atTop×ˢ𝓝 z) (𝓝 (G 0)):=
      (actual_near_identity_apply_filter hD' ((hRJ 0).at (hφ.tendsto_atTop.comp hn) tendsto_const_nhds)).1
    have hv:=(hUI.comp hn).mul (hA.sub hB)
    rw[hG0,sub_zero,one_mul] at hv
    exact hv.congr fun v=>(hJform v.1 v.2).symm
  have hJ₁J:∀z,Joint (fun n=>⇑(J₁ n)) G z:=by
    intro z
    have hf : Tendsto (@Prod.fst ℕ ℂ) (atTop ×ˢ 𝓝 z) atTop := tendsto_fst
    have hs : Tendsto (@Prod.snd ℕ ℂ) (atTop ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
    have hR:= (hRJ z).at (hφ.tendsto_atTop.comp hf) hs
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hBall:∀ᶠ v:ℕ × ℂ in atTop×ˢ𝓝 z,v.2∈closedBall (0:ℂ) ((v.1:ℝ)+1):=by
      filter_upwards[hs.eventually_mem (ball_mem_nhds z (show 0<(1:ℝ) by norm_num)),
        hf.eventually (eventually_ge_atTop (Nat.ceil ‖z‖))] with v hv hn
      apply mem_closedBall_zero_iff.2
      have hN:‖z‖≤(v.1:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast hn)
      have hD:‖v.2-z‖<1:=by simpa[dist_eq_norm] using mem_ball.1 hv
      have hTr:=norm_sub_norm_le v.2 z
      linarith
    filter_upwards[hBall,hf.eventually (hδLim.eventually_mem (Iio_mem_nhds (half_pos hε))),
      Metric.tendsto_nhds.1 hR (ε/2) (half_pos hε)] with v hv hδ hR
    exact (dist_triangle _ (R (φ v.1) v.2) _).trans_lt (by change δ v.1 < ε/2 at hδ;simp only [Function.comp_apply] at hR;linarith[hClose v.1 v.2 hv])
  have hJ₁I:∀z,Joint (fun n=>⇑((J₁ n).symm)) G.symm z:=by
    intro z
    have hf : Tendsto (@Prod.fst ℕ ℂ) (atTop ×ˢ 𝓝 z) atTop := tendsto_fst
    have hs : Tendsto (@Prod.snd ℕ ℂ) (atTop ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
    have hR:= (hRI z).at (hφ.tendsto_atTop.comp hf) hs
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hBall:∀ᶠ v:ℕ × ℂ in atTop×ˢ𝓝 z,v.2∈closedBall (0:ℂ) ((v.1:ℝ)+1):=by
      filter_upwards[hs.eventually_mem (ball_mem_nhds z (show 0<(1:ℝ) by norm_num)),
        hf.eventually (eventually_ge_atTop (Nat.ceil ‖z‖))] with v hv hn
      apply mem_closedBall_zero_iff.2
      have hN:‖z‖≤(v.1:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast hn)
      have hD:‖v.2-z‖<1:=by simpa[dist_eq_norm] using mem_ball.1 hv
      have hTr:=norm_sub_norm_le v.2 z
      linarith
    filter_upwards[hBall,hf.eventually (hδLim.eventually_mem (Iio_mem_nhds (half_pos hε))),
      Metric.tendsto_nhds.1 hR (ε/2) (half_pos hε)] with v hv hδ hR
    exact (dist_triangle _ ((R (φ v.1)).symm v.2) _).trans_lt (by change δ v.1 < ε/2 at hδ;simp only [Function.comp_apply] at hR;linarith[hCloseI v.1 v.2 hv])
  have hFill:G ''filledJuliaSet d y=H ''filledJuliaSet d y:=by
    apply compl_injective
    rw[←G.image_compl,←H.image_compl]
    exact image_congr hExt
  have hqP:∀n,q n∈ball q₀ P.ε:=fun n=>hrP (hq n)
  have hEqG:∀n z,J₀ n z∈cap d y H E→fn (g (φ n) (q n)) (J₀ n z)=J₀ n (criticalIter d (labels (φ n)) z):=by
    intro n z hz
    rw[hEq n (subset_closure hz),conjugateIter,(J₀ n).symm_apply_apply]
  have hSame:=actual_moving_label_idempotence hd hy (fun n=>hLabels (φ n))
    (hLim.comp hφ.tendsto_atTop) hH hH0 ha' haa hac hbc hce heE heb P.sub hBase
    (fun n=>P.Φqc (q n) (hqP n)) hJ₀ hJ₁ hJ00 hJ10 hHy₀ hHy₁
    hJ₀J hJ₁J hJ₁I hFill hFill hExt hExt ((P.seq q hqP hqLim).2.1)
    (fun n z hz=>(P.matching _ (hqP n) z hz).2.1)
    (fun n=>P.Φeq _ (hqP n)) hLow hPlateau hHigh hLeq hLhol hEqG hConj₁
  obtain ⟨n,hn⟩:=hSame.exists
  exact hqBad n hn
end GeneralMultibrot.ActualPrimitiveMovingLeafCofinalFixedness

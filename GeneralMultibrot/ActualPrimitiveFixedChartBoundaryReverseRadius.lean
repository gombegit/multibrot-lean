/- A uniform fixed-model reverse class radius is selected before
finite atlas election. It works for every genuine sample with the
same connected boundary model, provided its core is in Q and its
return is sufficiently close on the FULL measured W. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedChartBoundaryProjectionZeros
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
open GeneralMultibrot.ActualPrimitiveFixedChartBoundaryProjectionZeros
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
namespace GeneralMultibrot.ActualPrimitiveFixedChartBoundaryReverseRadius
set_option maxHeartbeats 4500000

theorem actual_fixed_chart_boundary_reverse_radius
    {d:ℕ}(hd:2≤d)(X:CopyCorridorRoomChart d hd)
    (hy:X.a∈frontier (multibrotSet d))
    {Δ ξ:ℝ}(hΔ:1≤Δ)(hξ:0<ξ):
    ∃E>0,∀{V:Set ℂ}{q₀:Tan d V}
      (hBase:EqOn (fn q₀) (conjugateIter d X.a X.J.symm) V)
      (hBaseG:EqOn (fn q₀) X.G (closure V))(hVW:closure V⊆closure X.model.W)
      {a' a h b c e e₀:ℝ},0<a'→a'<a→a<c/(d:ℝ)→b<c→c/(d:ℝ)<e₀→e₀<e→e₀<b→e≤E→
      ∀{χ:ℂ→ℝ},(∀z,matedGreen d X.a X.J.symm z≤a'→χ z=0)→
      (∀z,matedGreen d X.a X.J.symm z∈Icc a b→χ z=1)→
      (∀z,c≤matedGreen d X.a X.J.symm z→χ z=0)→
      ∀P:Projection d X.a X.J.symm V q₀ a' a h b c e χ,
      ∃r>0,r≤X.model.R∧
        ∀{F:ℂ→ℂ}{K:Set ℂ},IsPreconnected K→(0:ℂ)∈K→K⊆X.model.Q→MapsTo F K K→
        (∀z∈closure X.model.W,dist (F z) (X.G z)≤r)→
        ∀{J:ℂ≃ₜℂ}{β:BeltramiCoeff},IsQCAnalytic J β→β.K≤Δ→J 0=0→
        J ''K=filledJuliaSet d X.a→(∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ J z)→
        (∀z,greenPotential d X.a (J z)<ξ→J (F z)=criticalIter d X.a (J z))→
        ∀q:Tan d V,EqOn (fn q) F (closure V)→P.proj q=tanRestrict P.sub q:=by
  obtain ⟨E,hE,hLimit⟩:=actual_fixed_chart_boundary_projector_zeros hd X hy hΔ hξ
  refine ⟨E,hE,?_⟩
  intro V q₀ hBase hBaseG hVW a' a h b c e e₀ ha' haa hac hbc hce₀ he₀e he₀b heE
    χ hLow hPlateau hHigh P
  by_contra hNot
  let δ(n:ℕ):ℝ:=min X.model.R (1/((n:ℝ)+1))
  have hδ0(n:ℕ):0<δ n:=lt_min X.model.Rpos (by positivity)
  have hδR(n:ℕ):δ n≤X.model.R:=min_le_left _ _
  have hδLim:Tendsto δ atTop (𝓝 0):=squeeze_zero (fun n=>(hδ0 n).le)
    (fun n=>min_le_right _ _) tendsto_one_div_add_atTop_nhds_zero_nat
  have hBad(n:ℕ):∃F:ℂ→ℂ,∃K:Set ℂ,IsPreconnected K∧(0:ℂ)∈K∧K⊆X.model.Q∧MapsTo F K K∧
      (∀z∈closure X.model.W,dist (F z) (X.G z)≤δ n)∧
      ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
      J ''K=filledJuliaSet d X.a∧(∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ J z)∧
      (∀z,greenPotential d X.a (J z)<ξ→J (F z)=criticalIter d X.a (J z))∧
      ∃q:Tan d V,EqOn (fn q) F (closure V)∧P.proj q≠tanRestrict P.sub q:=by
    by_contra h
    apply hNot
    refine ⟨δ n,hδ0 n,hδR n,?_⟩
    intro F K hK hK0 hKQ hInv hClose J β hJ hJK hJ0 hMap hAE hConj q hQ
    by_contra hb
    exact h ⟨F,K,hK,hK0,hKQ,hInv,hClose,J,β,hJ,hJK,hJ0,hMap,hAE,hConj,q,hQ,hb⟩
  choose F K hK hK0 hKQ hInv hClose J β hJ hJK hJ0 hMap hAE hConj q hQ hb using hBad
  have hConv:TendstoUniformlyOn F X.G atTop (closure X.model.W):=by
    rw[Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards[hδLim.eventually_mem (Iio_mem_nhds hε)] with n hn z hz
    rw[dist_comm]
    exact (hClose n z hz).trans_lt hn
  have hTan:Tendsto q atTop (𝓝 q₀):=by
    rw[Metric.tendsto_nhds]
    intro ε hε
    filter_upwards[hδLim.eventually_mem (Iio_mem_nhds hε)] with n hn
    rw[dist_eq_norm]
    have hNorm:‖q n-q₀‖≤δ n:=tan_dist_le (hδ0 n).le (fun z hz=>by
      rw[hQ n hz,hBaseG hz];exact (by simpa only[dist_eq_norm] using hClose n z (hVW hz)))
    exact hNorm.trans_lt hn
  obtain ⟨l,hl⟩:=Filter.exists_ultrafilter_le (atTop:Filter ℕ)
  have hFixed:=hLimit l hK hK0 hKQ hInv (fun n z hz=>(hClose n z hz).trans (hδR n))
    (fun u hu=>(hConv u hu).filter_mono hl) hJ hJK hJ0 hMap hAE hConj hBase q (hTan.mono_left hl)
    (fun j=> (hQ j).mono subset_closure) ha' haa hac hbc hce₀ he₀e he₀b heE
    hLow hPlateau hHigh P
  obtain ⟨j,hj⟩:=hFixed.exists
  exact hb j hj

end GeneralMultibrot.ActualPrimitiveFixedChartBoundaryReverseRadius

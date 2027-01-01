/- Construct a finite ladder of literal projectors on the common
physical Tan source, starting with the EXISTING canonical scalar
projection on its own smaller operating domain. Every step uses the
same low cutoff and actual matching q. No rank hypothesis for a
larger projector occurs. -/
module
public import GeneralMultibrot.ActualPrimitiveProjectionLadderFixedness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveSharedInputAdjacentProjection
open GeneralMultibrot.ActualPrimitiveProjectionLadderFixedness
open GeneralMultibrot.RigidityGlobalTransfer (conjugateIter)
namespace GeneralMultibrot.ActualPrimitiveConstructedProjectionLadder
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_constructed_finite_projection_ladder
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    (hHy:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z)
    {X V:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)(hV:V⊆X)
    (q₀:Tan d X)(hBase:EqOn (fn q₀) (conjugateIter d y H) X)
    (hJet:iteratedDeriv d (conjugateIter d y H) (H 0)=(d.factorial:ℂ))
    {ξ a' a:ℝ}(ha':0<a')(haa:a'<a)(hCap:cap d y H ξ⊆X)
    {e h b c:ℕ→ℝ}{χ:ℕ→ℂ→ℝ}
    (hOrd:∀i,0<e i∧a<h i∧e i<h i∧h i<b i∧b i<c i∧
      c i<ξ∧a<c i/(d:ℝ)∧c i/(d:ℝ)<e i)
    (hAdj:∀i,e i≤e (i+1)∧c (i+1)/(d:ℝ)<e i)
    (hχ:∀i,ContDiff ℝ 1 (χ i)∧(∀z,χ i z∈Icc (0:ℝ) 1)∧
      (∀z,matedGreen d y H z≤a'→χ i z=0)∧
      (∀z,matedGreen d y H z∈Icc a (b i)→χ i z=1)∧
      (∀z,c i≤matedGreen d y H z→χ i z=0))
    (hCut:∀i z,matedGreen d y H z≤min (b (i+1)) (b i)→χ (i+1) z=χ i z)
    (B:Projection d y H V (tanRestrict hV q₀) a' a (h 0) (b 0) (c 0) (e 0) (χ 0)):
    ∀n:ℕ,∃A:Projection d y H X q₀ a' a (h (n+1)) (b (n+1)) (c (n+1)) (e (n+1)) (χ (n+1)),
      ∀ᶠ q in 𝓝 q₀,(B.proj (tanRestrict hV q)=tanRestrict B.sub (tanRestrict hV q)↔
        A.proj q=tanRestrict A.sub q):=by
  have hConstruct(i:ℕ):Nonempty (Projection d y H X q₀ a' a (h i) (b i) (c i) (e i) (χ i)):=by
    obtain ⟨he,hah,heh,hhb,hbc,hcξ,hac,hce⟩:=hOrd i
    obtain ⟨hcDiff,hcI,hLow,hPlateau,hHigh⟩:=hχ i
    exact actual_constructed_fixed_label_data hd hy hH hH0 hHy hX hX0 q₀ hBase hJet
      ha' haa hah hhb hbc hcξ hac hce heh hCap hcDiff hcI hLow hPlateau hHigh
  have hStep(i:ℕ){U:Set ℂ}(hU:U⊆X)
      (L:Projection d y H U (tanRestrict hU q₀) a' a (h i) (b i) (c i) (e i) (χ i))
      (A:Projection d y H X q₀ a' a (h (i+1)) (b (i+1)) (c (i+1)) (e (i+1)) (χ (i+1))):
      ∀ᶠ q in 𝓝 q₀,L.proj (tanRestrict hU q)=tanRestrict L.sub (tanRestrict hU q)↔
        A.proj q=tanRestrict A.sub q:=by
    obtain ⟨he,hah,heh,hhb,hbc,hcξ,hac,hce⟩:=hOrd i
    obtain ⟨he',hah',heh',hhb',hbc',hcξ',hac',hce'⟩:=hOrd (i+1)
    obtain ⟨heLe,hcNext⟩:=hAdj i
    have hd0:0<(d:ℝ):=by positivity
    have hM:max (c (i+1)) (c i)/(d:ℝ)<e i:=by
      rw[←max_div_div_right hd0.le]
      exact max_lt hcNext hce
    let m:ℝ:=(max (c (i+1)) (c i)/(d:ℝ)+e i)/2
    have hm₁:max (c (i+1)) (c i)/(d:ℝ)<m:=by dsimp[m];linarith
    have hm₂:m<e i:=by dsimp[m];linarith
    have hm₃:m<min (b (i+1)) (b i):=
      lt_min ((hm₂.trans_le heLe).trans (heh'.trans hhb')) (hm₂.trans (heh.trans hhb))
    have hg:=actual_shared_input_adjacent_projection hd hy hH hH0 hU ha' haa hac' hac
      hbc' hbc heLe hm₁ hm₂ hm₃
      (fun z hz=>⟨(hχ (i+1)).2.2.1 z hz,(hχ i).2.2.1 z hz⟩)
      (hCut i) (hχ (i+1)).2.2.2.2 (hχ i).2.2.2.2 A L
    exact actual_adjacent_fixedness_of_projection_germ hd hy hH0 hU he heLe A L hg
  intro n
  induction n with
  | zero=>
    obtain ⟨A⟩:=hConstruct 1
    exact ⟨A,hStep 0 hV B A⟩
  | succ n ih=>
    obtain ⟨A,hA⟩:=ih
    obtain ⟨A'⟩:=hConstruct (n+2)
    have hR:(tanRestrict (d:=d) (Subset.rfl:X⊆X))=(ContinuousLinearMap.id ℂ (Tan d X)):=by
      ext q z
      rfl
    have hBaseEq:tanRestrict (d:=d) (Subset.rfl:X⊆X) q₀=q₀:=by rw[hR];rfl
    let L:Projection d y H X (tanRestrict (Subset.rfl:X⊆X) q₀) a' a
        (h (n+1)) (b (n+1)) (c (n+1)) (e (n+1)) (χ (n+1)):=
      hBaseEq.symm ▸ A
    have hL:=hStep (n+1) (Subset.rfl:X⊆X) L A'
    have hL':∀ᶠ q in 𝓝 q₀,A.proj q=tanRestrict A.sub q↔
        A'.proj q=tanRestrict A'.sub q:=by
      filter_upwards[hL] with q hq
      simpa[L,hR] using hq
    refine ⟨A',?_⟩
    filter_upwards[hA,hL'] with q hq hq'
    exact hq.trans hq'
end GeneralMultibrot.ActualPrimitiveConstructedProjectionLadder

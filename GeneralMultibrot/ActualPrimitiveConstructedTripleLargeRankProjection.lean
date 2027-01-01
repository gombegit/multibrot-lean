/- Three coherent constructed fixed-label projectors and the same innermost-band large-input projector on literally
nested fixed Green caps. All use the SAME base chart H and a
single lower smooth cutoff. The auxiliary D on the ORIGINAL X uses the identical χ and bands of C. The middle object is reused in both
adjacent comparisons, never re-chosen. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveAdjacentProjectionIdentities
public import GeneralMultibrot.ActualPrimitiveFiniteNestedBands
public import GeneralMultibrot.ActualPrimitiveSharedLowerCutoffFamily
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveAdjacentProjectionIdentities
open GeneralMultibrot.ActualPrimitiveFiniteNestedBands
open GeneralMultibrot.ActualPrimitiveSharedLowerCutoffFamily
open GeneralMultibrot.RigidityGlobalTransfer (conjugateIter)
namespace GeneralMultibrot.ActualPrimitiveConstructedTripleLargeRankProjection
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem actual_constructed_triple_large_rank_projection
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    (hHy:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z)
    {X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)
    (q₀:Tan d X)(hBase:EqOn (fn q₀) (conjugateIter d y H) X)
    (hJet:iteratedDeriv d (conjugateIter d y H) (H 0)=(d.factorial:ℂ))
    {ξ:ℝ}(hξ:0<ξ)(hCap:cap d y H ξ⊆X):
    ∃e h b c:Fin 3→ℝ,∃a' a:ℝ,∃χ:Fin 3→ℂ→ℝ,
      (∀i,0<e i)∧e 2<e 1∧e 1<e 0∧e 0<ξ∧
      0<a'∧a'<a∧
      (∀i,a<h i∧e i<h i∧h i<b i∧b i<c i∧a<c i/(d:ℝ)∧c i/(d:ℝ)<e i)∧
      c 0<ξ∧c 1<e 0∧c 2<e 1∧
      (∀i,ContDiff ℝ 1 (χ i)∧(∀z,χ i z∈Icc (0:ℝ) 1)∧
        (∀z,matedGreen d y H z≤a'→χ i z=0)∧
        (∀z,matedGreen d y H z∈Icc a (b i)→χ i z=1)∧
        (∀z,c i≤matedGreen d y H z→χ i z=0))∧
      ∃A:Projection d y H X q₀ a' a (h 0) (b 0) (c 0) (e 0) (χ 0),
      ∃B:Projection d y H (cap d y H (e 0)) (tanRestrict A.sub q₀)
        a' a (h 1) (b 1) (c 1) (e 1) (χ 1),
      ∃C:Projection d y H (cap d y H (e 1))
        (tanRestrict B.sub (tanRestrict A.sub q₀))
        a' a (h 2) (b 2) (c 2) (e 2) (χ 2),
      ∃D:Projection d y H X q₀ a' a (h 2) (b 2) (c 2) (e 2) (χ 2),
      let ρ₀:=tanRestrict (d:=d) A.sub
      let ρ₁:=tanRestrict (d:=d) B.sub
      let ρ₂:=tanRestrict (d:=d) C.sub
      (∀ᶠ q in 𝓝 q₀,B.proj (ρ₀ q)=ρ₁ (A.proj q))∧
      (∀ᶠ q in 𝓝 q₀,B.proj (A.proj q)=ρ₁ (A.proj q))∧
      (∀ᶠ q in 𝓝 (ρ₀ q₀),C.proj (ρ₁ q)=ρ₂ (B.proj q))∧
      (∀ᶠ q in 𝓝 (ρ₀ q₀),C.proj (B.proj q)=ρ₂ (B.proj q)):=by
  obtain ⟨E,F,G,I,hOrd,hFit,hHigh,hRoom⟩:=actual_finite_nested_bands hd 2
    (show 0<ξ/2 from by positivity)
  let e:Fin 3→ℝ:=fun i=>E i.val
  let h:Fin 3→ℝ:=fun i=>F i.val
  let b:Fin 3→ℝ:=fun i=>G i.val
  let c:Fin 3→ℝ:=fun i=>I i.val
  have hOrd'(i:Fin 3):0<e i∧e i<h i∧h i<b i∧b i<c i:=hOrd i.val (by omega)
  have hFit₀:c 1<e 0:=hFit 0 (by omega)
  have hFit₁:c 2<e 1:=hFit 1 (by omega)
  have hRoom'(i j:Fin 3):c i<(d:ℝ)*h j∧c i/(d:ℝ)<(c j/(d:ℝ)+e j)/2:=
    hRoom i.val (by omega) j.val (by omega)
  have hd0:0<(d:ℝ):=by positivity
  have hc(i:Fin 3):0<c i:=
    (hOrd' i).1.trans ((hOrd' i).2.1.trans ((hOrd' i).2.2.1.trans (hOrd' i).2.2.2))
  have hc0ξ:c 0<ξ:=(hHigh 0).trans_lt (by linarith)
  have hChain₀:c 1<c 0:=hFit₀.trans ((hOrd' 0).2.1.trans ((hOrd' 0).2.2.1.trans (hOrd' 0).2.2.2))
  have hChain₁:c 2<c 1:=hFit₁.trans ((hOrd' 1).2.1.trans ((hOrd' 1).2.2.1.trans (hOrd' 1).2.2.2))
  have hE₀ξ:e 0<ξ:=(hOrd' 0).2.1.trans ((hOrd' 0).2.2.1.trans ((hOrd' 0).2.2.2.trans hc0ξ))
  have he10:e 1<e 0:=(hOrd' 1).2.1.trans ((hOrd' 1).2.2.1.trans ((hOrd' 1).2.2.2.trans hFit₀))
  have he21:e 2<e 1:=(hOrd' 2).2.1.trans ((hOrd' 2).2.2.1.trans ((hOrd' 2).2.2.2.trans hFit₁))
  have hCe(i j:Fin 3):c i/(d:ℝ)<e j:=by
    have hR: c i/(d:ℝ)<(c j/(d:ℝ)+e j)/2:=(hRoom' i j).2
    have hself:c j/(d:ℝ)<(c j/(d:ℝ)+e j)/2:=(hRoom' j j).2
    linarith
  let a:ℝ:=c 2/(2*(d:ℝ))
  let a':ℝ:=a/2
  have ha:0<a:=div_pos (hc 2) (by positivity)
  have ha':0<a':=by dsimp[a'];positivity
  have haa:a'<a:=by dsimp[a'];linarith
  have ha₂:a<c 2/(d:ℝ):=by
    dsimp[a]
    have he:c 2/(2*(d:ℝ))=(c 2/(d:ℝ))/2:=by field_simp
    rw[he]
    linarith[div_pos (hc 2) hd0]
  have haC(i:Fin 3):a<c i/(d:ℝ):=by
    fin_cases i
    · exact ha₂.trans (div_lt_div_of_pos_right (hChain₁.trans hChain₀) hd0)
    · exact ha₂.trans (div_lt_div_of_pos_right hChain₁ hd0)
    · exact ha₂
  have hah(i:Fin 3):a<h i:=(haC i).trans ((hCe i i).trans (hOrd' i).2.1)
  obtain ⟨χ,hχ,hχI,hLow,hCut,hPlateau,hHighχ⟩:=
    actual_shared_lower_cutoff_family hd y H.symm haa b c
      (fun i=>(hah i).trans (hOrd' i).2.2.1) (fun i=>(hOrd' i).2.2.2)
  obtain ⟨A⟩:=actual_constructed_fixed_label_data hd hy hH hH0 hHy hX hX0 q₀ hBase hJet
    ha' haa (hah 0) (hOrd' 0).2.2.1 (hOrd' 0).2.2.2 hc0ξ (haC 0) (hCe 0 0)
    (hOrd' 0).2.1 hCap (hχ 0) (hχI 0) (hLow 0) (hPlateau 0) (hHighχ 0)
  let q₁:=tanRestrict A.sub q₀
  obtain ⟨hW₀,hW₀s,hW₀b,hW₀k,hW₀cl,hW₀0⟩:=actual_mated_open_cap hd hy H (hOrd' 0).1
  have hBase₁:EqOn (fn q₁) (conjugateIter d y H) (cap d y H (e 0)):=by
    intro z hz
    rw[show fn q₁ z=fn q₀ z from fn_tanRestrict_eq A.sub q₀ (subset_closure hz),
      hBase (A.sub hz)]
  obtain ⟨B⟩:=actual_constructed_fixed_label_data hd hy hH hH0 hHy hW₀ (hH0 ▸ hW₀0)
    q₁ hBase₁ hJet ha' haa (hah 1) (hOrd' 1).2.2.1 (hOrd' 1).2.2.2
    hFit₀ (haC 1) (hCe 1 1) (hOrd' 1).2.1 (fun _ hz=>hz)
    (hχ 1) (hχI 1) (hLow 1) (hPlateau 1) (hHighχ 1)
  let q₂:=tanRestrict B.sub q₁
  obtain ⟨hW₁,hW₁s,hW₁b,hW₁k,hW₁cl,hW₁0⟩:=actual_mated_open_cap hd hy H (hOrd' 1).1
  have hBase₂:EqOn (fn q₂) (conjugateIter d y H) (cap d y H (e 1)):=by
    intro z hz
    rw[show fn q₂ z=fn q₁ z from fn_tanRestrict_eq B.sub q₁ (subset_closure hz),
      hBase₁ (B.sub hz)]
  obtain ⟨C⟩:=actual_constructed_fixed_label_data hd hy hH hH0 hHy hW₁ (hH0 ▸ hW₁0)
    q₂ hBase₂ hJet ha' haa (hah 2) (hOrd' 2).2.2.1 (hOrd' 2).2.2.2
    hFit₁ (haC 2) (hCe 2 2) (hOrd' 2).2.1 (fun _ hz=>hz)
    (hχ 2) (hχI 2) (hLow 2) (hPlateau 2) (hHighχ 2)
  obtain ⟨D⟩:=actual_constructed_fixed_label_data hd hy hH hH0 hHy hX hX0 q₀ hBase hJet
    ha' haa (hah 2) (hOrd' 2).2.2.1 (hOrd' 2).2.2.2
    (hChain₁.trans (hChain₀.trans hc0ξ)) (haC 2) (hCe 2 2)
    (hOrd' 2).2.1 hCap (hχ 2) (hχI 2) (hLow 2) (hPlateau 2) (hHighχ 2)
  let t₁:ℝ:=(c 0/(d:ℝ)+e 1)/2
  let t₂:ℝ:=(c 1/(d:ℝ)+e 2)/2
  have ht₁:c 0/(d:ℝ)<t₁:=by dsimp[t₁];linarith[hCe 0 1]
  have ht₁E:t₁<e 1:=by dsimp[t₁];linarith[hCe 0 1]
  have ht₂:c 1/(d:ℝ)<t₂:=by dsimp[t₂];linarith[hCe 1 2]
  have ht₂E:t₂<e 2:=by dsimp[t₂];linarith[hCe 1 2]
  have ht₁B:t₁<min (b 0) (b 1):=lt_min
    (ht₁E.trans (he10.trans ((hOrd' 0).2.1.trans (hOrd' 0).2.2.1)))
    (ht₁E.trans ((hOrd' 1).2.1.trans (hOrd' 1).2.2.1))
  have ht₂B:t₂<min (b 1) (b 2):=lt_min
    (ht₂E.trans (he21.trans ((hOrd' 1).2.1.trans (hOrd' 1).2.2.1)))
    (ht₂E.trans ((hOrd' 2).2.1.trans (hOrd' 2).2.2.1))
  obtain ⟨hC₀,hR₀⟩:=actual_adjacent_projection_identities hd hy hH hH0 hBase
    ha' haa (haC 0) (haC 1) (hOrd' 0).2.2.2 (hOrd' 1).2.2.2 hFit₀
    (by rw[max_eq_left hChain₀.le];exact ht₁) ht₁E ht₁B
    (fun z hz=>⟨hLow 0 z hz,hLow 1 z hz⟩) (hCut 0 1) (hPlateau 1)
    (hHighχ 0) (hHighχ 1) A B
  obtain ⟨hC₁,hR₁⟩:=actual_adjacent_projection_identities hd hy hH hH0 hBase₁
    ha' haa (haC 1) (haC 2) (hOrd' 1).2.2.2 (hOrd' 2).2.2.2 hFit₁
    (by rw[max_eq_left hChain₁.le];exact ht₂) ht₂E ht₂B
    (fun z hz=>⟨hLow 1 z hz,hLow 2 z hz⟩) (hCut 1 2) (hPlateau 2)
    (hHighχ 1) (hHighχ 2) B C
  exact ⟨e,h,b,c,a',a,χ,fun i=>(hOrd' i).1,he21,he10,hE₀ξ,ha',haa,
    (fun i=>⟨hah i,(hOrd' i).2.1,(hOrd' i).2.2.1,(hOrd' i).2.2.2,haC i,hCe i i⟩),
    hc0ξ,hFit₀,hFit₁,(fun i=>⟨hχ i,hχI i,hLow i,hPlateau i,hHighχ i⟩),A,B,C,D,hC₀,hR₀,hC₁,hR₁⟩
end GeneralMultibrot.ActualPrimitiveConstructedTripleLargeRankProjection

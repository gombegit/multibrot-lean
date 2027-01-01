/- Final actual boundary-rank consumer for the literal moving-label
certificate. The single remaining dynamical interface is the aligned
same-multiplier ultrafilter family on the COMMON physical cap (proved
by the degree-only proper-frame/compactness lane), plus true analytic
multiplier direction. This theorem itself derives full rank-at-most-one
from exact moving own-class idempotence, not from that rank as input.
SOURCE ONLY. -/
module
public import GeneralMultibrot.BanachAnalytic
public import GeneralMultibrot.ActualPrimitiveAlignedMultiplierBadPickSubseq
public import GeneralMultibrot.ActualPrimitiveBoundaryRankFromMovingLeaves
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveExteriorMating
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveAlignedMultiplierBadPickSubseq
open GeneralMultibrot.ActualPrimitiveMovingLeafCofinalFixedness
open GeneralMultibrot.ActualPrimitiveBoundaryRankFromMovingLeaves
namespace GeneralMultibrot.ActualPrimitiveBoundaryRankFullDataSubseq
set_option autoImplicit false
set_option maxHeartbeats 6500000

theorem actual_boundary_rank_full_data_subseq
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    {X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X){q₀:Tan d X}
    (hBase:EqOn (fn q₀) (conjugateIter d y H) X)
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
    {r C:ℝ}(hr:0<r)(hC:0≤C)(hrP:ball q₀ r⊆ball q₀ P.ε)
    (g:ℕ→Tan d X→Tan d (cap d y H E))
    (hGD:∀j,DifferentiableOn ℂ (g j) (ball q₀ r))
    (hGB:∀j,∀q∈ball q₀ r,‖g j q‖≤C)
    (hGP:∀q∈ball q₀ r,Tendsto (fun j=>g j q) atTop (𝓝 (P.proj q)))
    (hCharts:∀j q,q∈ball q₀ r→∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,∃L:ℂ→ℂ,
      IsQCAnalytic J β∧J 0=0∧
      (∀z,J z=u (j,q)*(D (j,q) (R j z)-D (j,q) (R j 0)))∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d (labels j)→DifferentiableAt ℂ J z)∧
      EqOn (fn (g j q)) (conjugateIter d (labels j) J) (closure (cap d y H E))∧
      (∀z,c/(d:ℝ)<greenPotential d (labels j) z→L (J z)=P.Φ q
        (H (cross d hd (labels j) y z)))∧
      DifferentiableOn ℂ L (J '' {z|c/(d:ℝ)<greenPotential d (labels j) z}))
    (μ:ℕ→Tan d X→ℂ)
    (hμ:∀ᶠ j in atTop,AnalyticAt ℂ (μ j) (pbase j)∧
      ∃v:Tan d X,fderiv ℂ (μ j) (pbase j) v≠0)
    (hAlign:∀ᶠ j in atTop,∀q:ℕ→Tan d X,Tendsto q atTop (𝓝 (pbase j))→
      (∀n,q n∈ball q₀ r∧μ j (q n)=μ j (pbase j))→
      ∃s:ℕ→ℕ,StrictMono s∧∃l:Ultrafilter ℕ,l≤(atTop:Filter ℕ)∧
        ∃J:ℕ→ℂ≃ₜℂ,∃β:ℕ→BeltramiCoeff,
          (∀ᶠ n in l,IsQCAnalytic (J n) (β n)∧J n 0=0∧
            (∀ᵐ z:ℂ,z∈filledJuliaSet d (labels j)→DifferentiableAt ℂ (J n) z)∧
            ∀z,J n z∈cap d y H E→fn (q (s n)) (J n z)=J n (criticalIter d (labels j) z))∧
          (∀z:ℂ,Tendsto (fun v:ℕ × ℂ=>J v.1 v.2) ((l:Filter ℕ)×ˢ𝓝 z) (𝓝 (R j z)))∧
          (∀z:ℂ,Tendsto (fun v:ℕ × ℂ=>(J v.1).symm v.2) ((l:Filter ℕ)×ˢ𝓝 z) (𝓝 ((R j).symm z)))):
    let B:=fderiv ℂ (fun q=>tanRestrict P.sub q-P.proj q) q₀
    B=0∨∃m:Tan d X→L[ℂ]ℂ,∃v:Tan d X,∃w:Tan d (cap d y H E),
      m v=1∧w≠0∧B=m.smulRight w:=by
  dsimp only
  let W:=cap d y H E
  have hc:0<c:=(div_pos_iff_of_pos_right (show 0<(d:ℝ) by positivity)).1 (ha'.trans (haa.trans hac))
  have he:0<e:=(div_pos hc (by positivity:(0:ℝ)<d)).trans hce
  obtain ⟨hWo,hWs,hWb,hWk,hWcl,hWz⟩:=actual_mated_open_cap hd hy H (he.trans heE)
  have hW0:(0:ℂ)∈W:=hH0 ▸ hWz
  letI:CompleteSpace (Tan d X):=complete (by omega) hX hX0
  letI:CompleteSpace (Tan d W):=complete (by omega) hWo hW0
  obtain ⟨N,hN⟩:=eventually_atTop.1 hAlign
  let η(j:ℕ):ℕ:=j+N
  have hη:StrictMono η:=fun n m hnm=>by dsimp[η];omega
  let reidx(i:ℕ×Tan d X):ℕ×Tan d X:=(η i.1,i.2)
  have hIdx:Tendsto reidx (atTop×ˢ𝓝 q₀) (atTop×ˢ𝓝 q₀):=
    (hη.tendsto_atTop.comp tendsto_fst).prodMk tendsto_snd
  have hR'j:∀z,Joint (fun j=>⇑(R (η j))) G z:=fun z=>(hRJ z).at (hη.tendsto_atTop.comp tendsto_fst) tendsto_snd
  have hR'i:∀z,Joint (fun j=>⇑((R (η j)).symm)) G.symm z:=fun z=>(hRI z).at (hη.tendsto_atTop.comp tendsto_fst) tendsto_snd
  have hSelect(j:ℕ)(hBad:¬∀ᶠ q in 𝓝 (pbase (η j)),μ (η j) q=μ (η j) (pbase (η j))→
        g (η j) q=tanRestrict P.sub q) (δ:ℝ)(hδ:0<δ)(B:ℝ)(hB:0<B)
      (hp:pbase (η j)∈ball q₀ r): _ := 
    actual_aligned_multiplier_bad_pick_subseq P hp (g (η j)) (μ (η j))
      (hN (η j) (by dsimp[η];omega)) hBad δ hδ B hB
  have hLeaf:=actual_cofinal_moving_leaf_fixedness hd hy hH hH0 hBase ha' haa hah
    hbc hac hce heE heb hLow hPlateau hHigh P
    (labels:=labels∘η) (fun j=>hLabels (η j)) (hLim.comp hη.tendsto_atTop)
    (pbase:=pbase∘η) (hPbase.comp hη.tendsto_atTop)
    (R:=R∘η) hR'j hR'i hG0 hExt
    (D:=D∘reidx) (u:=u∘reidx) (fun ε hε=>hIdx.eventually (hDsmall ε hε))
    (hU.comp hIdx) hr hrP (g∘η) (fun j q hq=>hCharts (η j) q hq)
    (μ∘η) hSelect
  have hμ':∀ᶠ j in atTop,AnalyticAt ℂ (μ (η j)) (pbase (η j))∧
      ∃v:Tan d X,fderiv ℂ (μ (η j)) (pbase (η j)) v≠0:=hη.tendsto_atTop.eventually hμ
  exact actual_boundary_rank_from_cofinal_moving_leaves hr hC (tanRestrict P.sub)
    (Pj:=g∘η) (P:=P.proj)
    (fun j=>BanachAnalytic.analytic_of_diff isOpen_ball (hGD (η j)))
    (BanachAnalytic.analytic_of_diff isOpen_ball (P.projDiff.mono hrP))
    (fun j=>hGB (η j)) (fun q hq=>(hGP q hq).comp hη.tendsto_atTop)
    (pj:=pbase∘η) (hPbase.comp hη.tendsto_atTop) hμ' hLeaf
end GeneralMultibrot.ActualPrimitiveBoundaryRankFullDataSubseq

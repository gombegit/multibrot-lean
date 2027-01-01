/-
Private general-degree Multibrot. Actual marked proper holomorphic
filled return, exact degree e on every exterior point. This bundles
the physical inner charts, true complete annular charts, actual
strip equivalence and both end filters into the completed filled
map. No global injectivity of the physical projections is presumed.
-/
module
public import GeneralMultibrot.ActualStripFilledProper

@[expose] public section
open Set Filter Topology Metric Function Complex Bornology
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.ActualClosedAnnularQuotient
open GeneralMultibrot.ActualAnnularInterpolationMap (normalizedLog_open)
open GeneralMultibrot.ActualStripFilledMap GeneralMultibrot.ActualStripDeckDegree GeneralMultibrot.ActualStripFilledProper
noncomputable section
namespace GeneralMultibrot.ActualMarkedFilledReturn
set_option maxHeartbeats 1600000

/-- The true analytic filled peripheral return is proper and has
its actual positive integer deck degree at every unmarked target
point. Physical critical points of F are not artificially excluded
from the filled inner region. -/
theorem actual_marked_filled_proper_return
    {D D' C C' K K' V V':Set ℂ}{Q Q' F J J' T R:ℂ→ℂ}{H H':ℂ≃ₜℂ}{h k:ℝ}{e:ℤ}
    (hDo:IsOpen D)(hD'o:IsOpen D')(hDb:Bornology.IsBounded D)
    (hCc:IsCompact C)(hC'c:IsCompact C')(hCD:C⊆D)(hC'D':C'⊆D')
    (hHC:H '' K=C)(hHC':H' '' K'=C')
    (hKV:K⊆V)(hKV':K'⊆V')
    (hVo:IsOpen V)(hV'o:IsOpen V')
    (hHD:H '' V⊆D)(hHD':H' '' V'⊆D')
    (hH'D:DifferentiableOn ℂ H' V')
    (hQ:DifferentiableOn ℂ Q D)
    (hQH:EqOn (Q ∘ H) id V)(hQH':EqOn (Q' ∘ H') id V')
    (hF:DifferentiableOn ℂ F V)(hFK:MapsTo F K K')
    (hJd:DifferentiableOn ℂ J (roundAnnulus h))(hJb:BijOn J (roundAnnulus h) (D\C))
    (hJ'd:DifferentiableOn ℂ J' (roundAnnulus k))(hJ'b:BijOn J' (roundAnnulus k) (D'\C'))
    (hT:DifferentiableOn ℂ T (verticalStrip h))(hTm:MapsTo T (verticalStrip h) (verticalStrip k))
    (hRm:MapsTo R (verticalStrip k) (verticalStrip h))(hRc:ContinuousOn R (verticalStrip k))
    (hRT:∀z∈verticalStrip h,R (T z)=z)(hTR:∀z∈verticalStrip k,T (R z)=z)
    (he:0<e)(hPer:∀z∈verticalStrip h,T (z+I)=T z+(e:ℂ)*I)
    (hRel:∀z∈verticalStrip h,Q' (J' (annularExp (T z)))=F (Q (J (annularExp z))))
    (hTlow:∀η>0,∃ε>0,∀z∈verticalStrip h,z.re<ε→(T z).re<η)
    (hRlow:∀ε>0,∃δ>0,∀z∈verticalStrip k,z.re<δ→(R z).re<ε)
    (hSrcOnto:∀t>0,∃O∈𝓝ˢ C,O∩(D\C)⊆(J ∘ annularExp) '' verticalStrip (min t h))
    (hSrcLow:∀O∈𝓝ˢ C,∃ε>0,∀z∈verticalStrip h,z.re<ε→J (annularExp z)∈O)
    (hTgtOnto:∀t>0,∃O∈𝓝ˢ C',O∩(D'\C')⊆(J' ∘ annularExp) '' verticalStrip (min t k))
    (hTgtLow:∀O∈𝓝ˢ C',∃ε>0,∀z∈verticalStrip k,z.re<ε→J' (annularExp z)∈O):
    ∃ G:ℂ→ℂ,∃ GM:MapsTo G D D',DifferentiableOn ℂ G D∧
      IsProperMap GM.restrict∧MapsTo G C C'∧MapsTo G (D\C) (D'\C')∧
      (∀w∈D,Q' (G w)=F (Q w))∧
      (∀z∈verticalStrip h,G (J (annularExp z))=J' (annularExp (T z)))∧
      ∀w∈D'\C',{z:ℂ|z∈D∧G z=w}.ncard=e.toNat:=by
  obtain ⟨G,hd,GM,hGC,hGrel,hGstrip⟩:=actual_strip_filled_map hDo hD'o hCc.isClosed hHC hHC'
    hKV hKV' hVo hV'o hHD hHD' hH'D hQ hQH hQH' hF hFK hJd hJb hJ'd hJ'b hT hTm hPer hRel
    hTlow hSrcOnto hTgtLow
  obtain ⟨A,hAd,hAm,hArel⟩:=actual_strip_annular_map hT hTm hPer
  have hGA:∀w∈roundAnnulus h,G (J w)=J' (A w):=by
    intro w hw
    obtain ⟨z,hz,rfl⟩:w∈annularExp '' verticalStrip h:=by rwa [annularExp_image]
    rw [hArel _ hz,hGstrip _ hz]
  have hGann:MapsTo G (D\C) (D'\C'):=by
    intro w hw
    obtain ⟨z,hz,rfl⟩:=hJb.surjOn hw
    rw [hGA _ hz]
    exact hJ'b.mapsTo (hAm hz)
  have hComp:∀L:Set ℂ,IsCompact L→L⊆D'→IsCompact (D∩G ⁻¹' L):=fun L hL hLD'=>
    actual_filled_compact_preimage hDo hDb hCc hCD hC'c hC'D' hd.continuousOn hGann hGC
      hJd.continuousOn hJb hJ'd hJ'b hTm hRm hRc hRT hTR he hPer hArel hGstrip hSrcLow hTgtOnto hRlow hL hLD'
  have hProp:IsProperMap GM.restrict:=actual_proper_filled_subtype hd.continuousOn GM hComp
  have hDeg:=actual_annular_deck_degree he hTm hRm hRT hTR hPer hArel
  exact ⟨G,GM,hd,hProp,hGC,hGann,hGrel,hGstrip,
    actual_filled_degree_of_annular_marking hGC hJb hJ'b hAm hGA hDeg⟩

end GeneralMultibrot.ActualMarkedFilledReturn

/- The original physical peripheral strip and the normalized filled
cap's own ring are linked by a true degree-one analytic map. The
filled projection relation holds on the WHOLE strip, not just its
boundary or at a selected point. -/
module
public import GeneralMultibrot.ActualFilledNormalizedRingLink
public import GeneralMultibrot.ActualNormalizedFilledEnd
public import GeneralMultibrot.ActualPeriodicLowStripLift
public import GeneralMultibrot.ActualLowEndPositiveDeck
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.ActualLowEndPositiveDeck
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2400000

theorem actual_filled_normalized_ring_link_low {Y K:Set ℂ}(A:FilledEnd Y K)
    {b:ℂ}(D:DiskCoordinates A.D b)
    (Q:RingCoordinates (ball (0:ℂ) 1) (D.ψ '' A.C))(hQ:Q.h=A.h):
    ∃ξ:ℂ→ℂ,DifferentiableOn ℂ ξ (S A.h)∧MapsTo ξ (S A.h) (S Q.h)∧
      (∀z∈S A.h,ξ (z+1)=ξ z+1)∧
      (∀η>0,∃δ>0,∀z∈S A.h,z.im<δ→(ξ z).im<η)∧
      ∀z∈S A.h,A.Q (D.φ (Q.P (ξ z)))=A.P z:=by
  let C:=D.ψ '' A.C
  let g:ℂ→ℂ:=fun z=>A.J (annularExp (-I*z))
  let φ:=D.ψ∘g
  have hh:=A.U.af.h_pos
  have hArg:MapsTo (fun z:ℂ=>annularExp (-I*z)) (S A.h) (roundAnnulus A.h):=
    fun z hz=>annularExp_maps (rotate_to_vertical hz)
  have hgD:MapsTo g (S A.h) (A.D\A.C):=A.Jbij.mapsTo.comp hArg
  have hAnnD:DifferentiableOn ℂ (fun z:ℂ=>annularExp (-I*z)) (S A.h):=by
    intro z hz
    exact ((annularExp_deriv (-I*z)).differentiableAt.comp z
      (show DifferentiableAt ℂ (fun w:ℂ=>-I*w) z by fun_prop)).differentiableWithinAt
  have hgd:DifferentiableOn ℂ g (S A.h):=A.Jdiff.comp hAnnD hArg
  have hφd:DifferentiableOn ℂ φ (S A.h):=D.ψd.comp hgd (fun z hz=>(hgD hz).1)
  have hφm:MapsTo φ (S A.h) (ball (0:ℂ) 1\C):=by
    intro z hz
    have H:=hgD hz
    refine ⟨D.ψb.mapsTo H.1,?_⟩
    rintro ⟨w,hw,he⟩
    exact H.2 (D.ψb.injOn (A.CD hw) H.1 he ▸ hw)
  have hφp:∀z∈S A.h,φ (z+1)=φ z:=by
    intro z hz
    have he:annularExp (-I*(z+1))=annularExp (-I*z):=by
      have H:=annularExp_period (-I*z-I)
      rw[sub_add_cancel] at H
      rw[show -I*(z+1)= -I*z-I by ring]
      exact H.symm
    change D.ψ (A.J (annularExp (-I*(z+1))))=D.ψ (A.J (annularExp (-I*z)))
    rw[he]
  have hLow:∀O∈𝓝ˢ C,∃δ>0,∀z∈S A.h,z.im<δ→φ z∈O:=by
    intro O hO
    obtain ⟨V,hV,hCV,hVO⟩:=mem_nhdsSet_iff_exists.1 hO
    let W:=A.D∩D.ψ⁻¹'V
    have hWo:IsOpen W:=D.ψd.continuousOn.isOpen_inter_preimage A.Dopen hV
    have hCW:A.C⊆W:=fun w hw=>⟨A.CD hw,hCV (mem_image_of_mem _ hw)⟩
    obtain ⟨δ,hδ,hW⟩:=A.low W (hWo.mem_nhdsSet.2 hCW)
    refine ⟨δ,hδ,fun z hz hzi=>hVO ?_⟩
    have H:=hW (-I*z) (rotate_to_vertical hz) (by simpa[mul_re] using hzi)
    exact H.2
  obtain ⟨ξ,e,hξd,hξm,hξe,hξp,hξlow⟩:=actual_periodic_low_strip_lift hh Q.chart.af Q.chart.onto
    hφd hφm hφp hLow
  have he:0<e:=actual_horizontal_lower_positive_deck hh hξd hξm hξp hξlow
  have H:=actual_horizontal_strip_degree_bound hh he hξd hξm hξp
  rw[hQ] at H
  have he1:e=1:=by
    have H₁:(e:ℝ)≤1:=by
      by_contra! h
      nlinarith[mul_pos (sub_pos.2 h) hh]
    have H₂:e≤1:=by exact_mod_cast H₁
    omega
  refine ⟨ξ,hξd,hξm,fun z hz=>by simpa[he1] using hξp z hz,hξlow,?_⟩
  intro z hz
  have hG:=hgD hz
  rw[hξe _ hz]
  change A.Q (D.φ (D.ψ (g z)))=A.P z
  rw[D.left _ hG.1]
  have H:=A.Jproj (-I*z) (rotate_to_vertical hz)
  dsimp[g]
  rw[H]
  congr 1
  rw[← mul_assoc,mul_neg,← pow_two,I_sq]
  ring

end GeneralMultibrot.ActualNormalizedFilledEnd

/- The inverse lift based at the genuine dividing fixed anchor stays
in the *same* physical return component for every base-connected
lift of a target collar. This explicitly prevents accidentally
choosing another preimage domain. Combined with the genuine thick
source core, it gives strict derivative contraction on every such
true compact middle segment. -/
module
public import GeneralMultibrot.ActualCoreInverseCoverMap
public import GeneralMultibrot.ActualPowerDiskCorePreimage
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.CanonicalHyperbolic
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualReturnDiskNormalForm
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_inverse_cover_same_component {F P G:ℂ→ℂ}{V:Set ℂ}{a:ℂ}
    (hP:ContinuousOn P (ball 0 1))(hG:ContinuousOn G (ball 0 1))
    (hGm:MapsTo G (ball 0 1) (ball 0 1))
    (hP0:P 0=a)(hG0:G 0=0)
    (hEq:∀z∈ball (0:ℂ) 1,F (P (G z))=P z)
    (ha:a∈V):
    MapsTo (P∘G) (connectedComponentIn ((ball (0:ℂ) 1)∩P⁻¹'V) 0)
      (connectedComponentIn (F⁻¹'V) a):=by
  let W:=connectedComponentIn ((ball (0:ℂ) 1)∩P⁻¹'V) 0
  have hW:W⊆(ball (0:ℂ) 1)∩P⁻¹'V:=connectedComponentIn_subset _ _
  have hWb:W⊆ball (0:ℂ) 1:=hW.trans inter_subset_left
  have h0:(0:ℂ)∈W:=mem_connectedComponentIn ⟨h00,by simpa [hP0] using ha⟩
  have hImage:IsPreconnected ((P∘G) '' W):=isPreconnected_connectedComponentIn.image _
    ((hP.comp hG hGm).mono hWb)
  have hAnchor:a∈(P∘G) '' W:=⟨0,h0,by simp [Function.comp_def,hG0,hP0]⟩
  have hImageSub:(P∘G) '' W⊆F⁻¹'V:=by
    rintro _ ⟨z,hz,rfl⟩
    change F (P (G z))∈V
    rw [hEq z (hWb hz)]
    exact (hW hz).2
  exact fun z hz=>hImage.subset_connectedComponentIn hAnchor hImageSub (mem_image_of_mem _ hz)

theorem actual_inverse_cover_middle_contraction {d:ℕ}(hd:0<d)
    {F P G:ℂ→ℂ}{V Q:Set ℂ}{a b:ℂ}
    (hP:ContinuousOn P (ball 0 1))(hG:ContinuousOn G (ball 0 1))
    (hGm:MapsTo G (ball 0 1) (ball 0 1))(hP0:P 0=a)(hG0:G 0=0)
    (hEq:∀z∈ball (0:ℂ) 1,F (P (G z))=P z)(ha:a∈V)
    (C₁:DiskCoordinates (connectedComponentIn (F⁻¹'V) a) b)
    (C₂:DiskCoordinates V (F b)){ω:ℂ}(hω:‖ω‖=1)
    (hPow:∀z∈ball (0:ℂ) 1,C₂.ψ (F (C₁.φ z))=ω*z^d)
    {t σ k:ℝ}(ht:0<t)(hσ:σ<t^d)(hSmall:∀y∈Q,‖C₂.ψ y‖≤σ)
    {ι:Type}{C D:ι→Set ℂ}{next:ι→ι}
    (hMap:∀i,MapsTo F (C i) (D (next i)))(hOff:∀i,Disjoint Q (D i))
    (hCon:∀z∈ball (0:ℂ) 1,P (G z)∈ ((C₁.φ '' ball (0:ℂ) t)\⋃i,C i) →
      ‖deriv G z‖*(1-‖z‖^2)≤k*(1-‖G z‖^2)):
    ∀z∈connectedComponentIn ((ball (0:ℂ) 1)∩P⁻¹'V) 0,P z∈Q →
      ‖deriv G z‖*(1-‖z‖^2)≤k*(1-‖G z‖^2):=by
  intro z hz hzQ
  have hzB:z∈ball (0:ℂ) 1:=(connectedComponentIn_subset _ _ hz).1
  have hzU:=actual_inverse_cover_same_component hP hG hGm hP0 hG0 hEq ha hz
  have hPre:=actual_power_disk_core_preimage hd C₁ C₂ hω hPow ht hσ hSmall hMap hOff
  have hzC:P (G z)∈(C₁.φ '' ball (0:ℂ) t)\⋃i,C i:=hPre
    ⟨hzU,by change F (P (G z))∈Q;rw [hEq z hzB];exact hzQ⟩
  exact hCon z hzB hzC

end GeneralMultibrot.ActualCircleEnergySeparation

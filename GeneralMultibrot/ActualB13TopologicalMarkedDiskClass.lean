/- Proper terminal class in the homeomorphic image of a genuine
single-marked original disk. Unlike the analytic disk chart,
the transported chart need not be conformal in the model
plane. The entire homotopy avoids every other finite mark. -/
module
public import GeneralMultibrot.ActualB13OnePunctureLandingClass
public import GeneralMultibrot.ActualReturnDiskNormalForm
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1700000

theorem actual_transported_one_mark_disk_class
    {U P:Set ℂ}{x a:ℂ}(D:DiskCoordinates U x)(hx:x∈U)(J:ℂ≃ₜℂ)
    (hP:(J '' U)∩P⊆{J x})
    {g h:ℝ→ℂ}(G:LandedPath ((J '' U)\{J x}) a (J x) g)
    (H:LandedPath ((J '' U)\{J x}) a (J x) h):
    Lnd Pᶜ g h:=by
  let Φ:ℂ→ℂ:=J∘D.φ
  let Ψ:ℂ→ℂ:=D.ψ∘J.symm
  have hΦ:ContinuousOn Φ (ball (0:ℂ) 1):=J.continuous.comp_continuousOn D.φd.continuousOn
  have hΨm:MapsTo J.symm (J '' U) U:=by rintro _ ⟨z,hz,rfl⟩;simpa using hz
  have hΨ:ContinuousOn Ψ (J '' U):=D.ψd.continuousOn.comp J.symm.continuous.continuousOn hΨm
  have hM:MapsTo Φ (ball (0:ℂ) 1) (J '' U):=fun z hz=>mem_image_of_mem J (D.φb.mapsTo hz)
  have hN:MapsTo Ψ (J '' U) (ball (0:ℂ) 1):=D.ψb.mapsTo.comp hΨm
  have hLeft:∀z∈ball (0:ℂ) 1,Ψ (Φ z)=z:=by
    intro z hz
    simp only[Φ,Ψ,Function.comp_apply,Homeomorph.symm_apply_apply]
    exact D.right z hz
  have hRight:∀z∈J '' U,Φ (Ψ z)=z:=by
    rintro _ ⟨z,hz,rfl⟩
    simp only[Φ,Ψ,Function.comp_apply,Homeomorph.symm_apply_apply]
    rw[D.left z hz]
  have h0:Φ 0=J x:=by simp only[Φ,Function.comp_apply,D.φ0]
  exact actual_single_marked_disk_class hΦ hΨ hM hN hLeft hRight h0 hP G H (mem_image_of_mem J hx)

end GeneralMultibrot.ActualNormalizedFilledEnd

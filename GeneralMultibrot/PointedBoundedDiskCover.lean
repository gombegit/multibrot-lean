/-
Private general-degree Multibrot.
The exact Koebe-iteration bounded covering with an arbitrary chosen
basepoint, obtained by a holomorphic affine normalization. Avoids
the unneeded modular-function uniformization.
-/
module
public import GeneralMultibrot.BoundedUniversalCoverCore

@[expose] public section

open Set Metric Topology
namespace GeneralMultibrot.PointedBoundedDiskCover
open GeneralMultibrot.BoundedUniversalCoverCore

theorem exists_dcov_bounded {O : Set ℂ} (hO : IsOpen O)
    (hOD : O ⊆ ball 0 1) {w : ℂ} (hw : w ∈ O) :
    ∃ q : ℂ → ℂ, q 0 = w ∧ DCov (ball 0 1) q O := by
  let t : ℂ ≃ₜ ℂ := (Homeomorph.addRight (-w)).trans (Homeomorph.mulRight₀ (1/2 : ℂ) (by norm_num))
  let V := t '' O
  have te (z : ℂ) : t z = (z-w)/2 := by
    change (z + -w) * (1/2) = _
    ring
  have se (z : ℂ) : t.symm z = w + 2*z := by
    apply t.injective
    rw [t.apply_symm_apply,te]
    ring
  have hV : IsOpen V := t.isOpenMap _ hO
  have hVD : V ⊆ ball 0 1 := by
    rintro _ ⟨z,hz,rfl⟩
    rw [te,mem_ball_zero_iff,norm_div]
    norm_num
    have hz' := mem_ball_zero_iff.mp (hOD hz)
    have hw' := mem_ball_zero_iff.mp (hOD hw)
    linarith [norm_sub_le z w]
  have h0 : (0 : ℂ) ∈ V := ⟨w,hw,by rw [te,sub_self,zero_div]⟩
  obtain ⟨P,hP,hc⟩ := bounded hV hVD h0
  have hmaps : MapsTo (fun z => w+2*z) V O := by
    rintro _ ⟨z,hz,rfl⟩
    change w + 2 * t z ∈ O
    rw [← se,t.symm_apply_apply]
    exact hz
  have hmaps' : MapsTo (fun z => (z-w)/2) O V := fun z hz =>
    ⟨z,hz,te _⟩
  have hcov : DCov V (fun z => w+2*z) O :=
    DCov.of_inv hV (by fun_prop) (by fun_prop) hmaps hmaps'
      (fun z _ => by ring) (fun z _ => by ring)
  refine ⟨(fun z => w+2*z) ∘ P,?_ , hcov.comp hV isOpen_ball hc⟩
  simp [hP]

end GeneralMultibrot.PointedBoundedDiskCover

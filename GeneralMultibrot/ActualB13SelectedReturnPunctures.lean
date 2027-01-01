/- Exact selected original positive return marks, rather than
all intermediate physical orbit times. This is the scope of the
true finite ray motion of the actual parent renormalization. -/
module
public import GeneralMultibrot.ActualB13SelectedModelOrbitTransfer
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1500000

def selectedReturnPostcritical (d:ℕ)(c:ℂ)(n M:ℕ):Set ℂ:=
  (fun k:ℕ=>criticalOrbit d c (n*k)) '' Icc 1 M

theorem selectedReturnPostcritical_subset_positive {d n M:ℕ}(hn:0<n)(c:ℂ):
    selectedReturnPostcritical d c n M⊆positivePostcritical d c:=by
  rintro z ⟨k,hk,rfl⟩
  have hnk:0<n*k:=Nat.mul_pos hn (Nat.zero_lt_one.trans_le hk.1)
  refine ⟨n*k-1,?_⟩
  change criticalOrbit d c ((n*k-1)+1)=criticalOrbit d c (n*k)
  rw[show (n*k-1)+1=n*k by omega]

theorem actual_selected_return_marks_image {d n M:ℕ}{c a:ℂ}
    (J:ℂ≃ₜℂ)(hMk:∀k∈Icc (1:ℕ) M,J (criticalOrbit d c (n*k))=criticalOrbit d a k):
    J '' selectedReturnPostcritical d c n M=finitePostcritical d a M:=by
  apply subset_antisymm
  · rintro z ⟨w,⟨k,hk,rfl⟩,rfl⟩
    exact ⟨k,hk,(hMk k hk).symm⟩
  · rintro z ⟨k,hk,rfl⟩
    exact ⟨_,⟨k,hk,rfl⟩,hMk k hk⟩

theorem actual_original_selected_return_marks_image {d n M:ℕ}{c c':ℂ}
    (Q:ℂ≃ₜℂ)(hQ:∀k∈Icc (1:ℕ) M,Q (criticalOrbit d c (n*k))=criticalOrbit d c' (n*k)):
    Q '' selectedReturnPostcritical d c n M=selectedReturnPostcritical d c' n M:=by
  apply subset_antisymm
  · rintro z ⟨w,⟨k,hk,rfl⟩,rfl⟩
    exact ⟨k,hk,(hQ k hk).symm⟩
  · rintro z ⟨k,hk,rfl⟩
    exact ⟨_,⟨k,hk,rfl⟩,hQ k hk⟩

theorem actual_homeo_maps_complement_of_image {K T:Set ℂ}(J:ℂ≃ₜℂ)(hImg:J '' K=T):
    MapsTo J Kᶜ Tᶜ:=by
  intro z hz he
  obtain ⟨w,hw,h⟩:=(hImg.symm ▸ he:J z∈J '' K)
  exact hz (J.injective h ▸ hw)

theorem actual_paired_model_selected_only_punctures {d n M:ℕ}{c c' a a':ℂ}
    (J J' Q:ℂ≃ₜℂ)
    (hMk:∀k∈Icc (1:ℕ) M,J (criticalOrbit d c (n*k))=criticalOrbit d a k)
    (hMk':∀k∈Icc (1:ℕ) M,J' (criticalOrbit d c' (n*k))=criticalOrbit d a' k)
    (hQ:∀k∈Icc (1:ℕ) M,Q (criticalOrbit d c (n*k))=criticalOrbit d c' (n*k)):
    MapsTo (J'∘Q∘J.symm) (finitePostcritical d a M)ᶜ (finitePostcritical d a' M)ᶜ:=by
  have ha:=actual_selected_return_marks_image J hMk
  have hb:=actual_selected_return_marks_image J' hMk'
  have h:=actual_original_selected_return_marks_image Q hQ
  have ha':J.symm '' finitePostcritical d a M=selectedReturnPostcritical d c n M:=by
    rw[←ha]
    ext z
    constructor
    · rintro ⟨w,⟨u,hu,rfl⟩,he⟩
      have H:u=z:=by simpa using he
      exact H ▸ hu
    · intro hz
      exact ⟨J z,⟨z,hz,rfl⟩,J.symm_apply_apply z⟩
  exact (actual_homeo_maps_complement_of_image J' hb).comp
    ((actual_homeo_maps_complement_of_image Q h).comp (actual_homeo_maps_complement_of_image J.symm ha'))

end GeneralMultibrot.ActualNormalizedFilledEnd

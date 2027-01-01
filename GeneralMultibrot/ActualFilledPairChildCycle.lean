/- Exact actual child and petal transport for a chosen genuine
filled parent pair. The earlier-child preimage under ι is the real
embedded child's cap; g maps it onto the next real child precisely
when the physical polynomial does. All physical points are retained. -/
module
public import GeneralMultibrot.ActualNestedFilledEndInclusion
public import GeneralMultibrot.ActualPeriodicPhysicalFullTower
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualPeriodicPhysicalFullTower
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1600000

theorem actual_marked_return_cap_point {Y Y' K K':Set ℂ}
    (A:FilledEnd Y K)(B:FilledEnd Y' K'){F:ℂ→ℂ}{e:ℕ}(R:MarkedReturn A B F e)
    {x:ℂ}(hx:x∈K)(hFx:F x∈K'):
    R.G (A.H x)=B.H (F x):=by
  have hxC:A.H x∈A.C:=A.HC ▸ mem_image_of_mem _ hx
  have hFxC:B.H (F x)∈B.C:=B.HC ▸ mem_image_of_mem _ hFx
  apply B.Qcap.injOn (R.cap hxC) hFxC
  rw [R.rel _ (A.CD hxC),show A.Q (A.H x)=x from A.QH (A.KV hx),
    show B.Q (B.H (F x))=F x from B.QH (B.KV hFx)]

theorem actual_filled_return_full_cap_preimage {Y Y' K K':Set ℂ}
    (A:FilledEnd Y K)(B:FilledEnd Y' K'){F:ℂ→ℂ}{e:ℕ}(R:MarkedReturn A B F e):
    A.D∩R.G⁻¹'B.C=A.C:=by
  ext z;constructor
  · rintro ⟨hz,hGz⟩
    by_contra hn
    exact (R.ann ⟨hz,hn⟩).2 hGz
  · intro hz
    exact ⟨A.CD hz,R.cap hz⟩

theorem actual_filled_pair_child_image {Y Y' K K':Set ℂ}
    (A:FilledEnd Y K)(B:FilledEnd Y' K')
    (hK:K'⊆K)(J:NestedInclusion A B){F:ℂ→ℂ}{e:ℕ}(R:MarkedReturn A B F e)
    {T T':Set ℂ}(hT:T⊆K')(hT':T'⊆K')(hF:F '' T=T'):
    R.G '' (A.D∩J.G⁻¹'(B.H '' T))=B.H '' T':=by
  rw [J.earlier T hT, image_image,←hF,image_image]
  exact image_congr (fun x hx=>actual_marked_return_cap_point A B R (hK (hT hx))
    (hT' (hF ▸ mem_image_of_mem F hx)))

/-- If the entire physical source cap preimage of a particular marked
target petal is exactly its designated source petal, then the mapped
filled disk preimage is also exact, with no additional filled sheets. -/
theorem actual_filled_pair_full_critical_petal {Y Y' K K':Set ℂ}
    (A:FilledEnd Y K)(B:FilledEnd Y' K')
    (hK:K'⊆K)(J:NestedInclusion A B){F:ℂ→ℂ}{e:ℕ}(R:MarkedReturn A B F e)
    {T T':Set ℂ}(hT:T⊆K')(hT':T'⊆K')
    (hF:K∩F⁻¹'T'=T):
    A.D∩R.G⁻¹'(B.H '' T')=A.D∩J.G⁻¹'(B.H '' T):=by
  rw [J.earlier T hT]
  ext z;constructor
  · rintro ⟨hz,hGz⟩
    have hzC:z∈A.C:=by
      exact (show A.D∩R.G⁻¹'B.C=A.C from actual_filled_return_full_cap_preimage A B R) ▸
        (show z∈A.D∩R.G⁻¹'B.C from ⟨hz,(image_mono hT').trans B.HC.le hGz⟩)
    obtain ⟨x,hx,rfl⟩:z∈A.H ''K:=A.HC.symm ▸ hzC
    obtain ⟨v,hv,he⟩:=hGz
    have hFx:F x=v:=by
      rw [←show A.Q (A.H x)=x from A.QH (A.KV hx),←R.rel _ hz,←he,
        show B.Q (B.H v)=v from B.QH (B.KV (hT' hv))]
    have hFxT:F x∈T':=hFx.symm ▸ hv
    exact ⟨x,hF ▸ (show x∈K∩F⁻¹'T' from ⟨hx,hFxT⟩),rfl⟩
  · rintro ⟨x,hx,rfl⟩
    have hxK: x∈K:=hK (hT hx)
    have hxF:F x∈T':=(show x∈K∩F⁻¹'T' from hF.symm ▸ hx).2
    refine ⟨A.CD (A.HC ▸ mem_image_of_mem _ hxK),⟨F x,hxF,?_⟩⟩
    exact (actual_marked_return_cap_point A B R hxK (hT' hxF)).symm

end GeneralMultibrot.ActualNormalizedFilledEnd

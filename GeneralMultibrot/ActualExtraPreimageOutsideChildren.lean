/- The extra actual preimage escapes every selected child collar,
not merely the child on its own unramified sheet. -/
module
public import GeneralMultibrot.ActualPowerReturnExtraPreimage
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualReturnDiskNormalForm
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_extra_preimage_outside_children {d:ℕ}(hd:2≤d)
    {U V W:Set ℂ}{F:ℂ→ℂ}(hF:MapsTo F U V){b:ℂ}
    (C₁:DiskCoordinates U b)(C₂:DiskCoordinates V (F b))
    {ω:ℂ}(hω:‖ω‖=1)
    (hPower:∀w∈ball (0:ℂ) 1,C₂.ψ (F (C₁.φ w))=ω*w^d)
    {ι:Type}{Y C D:ι→Set ℂ}{next:ι→ι}(hNext:Injective next)
    (hIn:∀i,Y i⊆D i)(hDis:Pairwise (Disjoint on D))
    (hMap:∀i,MapsTo F (C i) (D (next i)))
    (j:ι)(hW:C j⊆W)(hInj:InjOn F W)
    {y:ℂ}(hy:y∈V)(hy0:y≠F b)(hyY:y∈Y (next j)):
    ∃z∈U,F z=y∧∀i,z∉C i:=by
  obtain ⟨z,hz,hzW,hFz⟩:=actual_extra_preimage_off_injective_child hd hF C₁ C₂ hω hPower hInj hy hy0
  refine ⟨z,hz,hFz,?_⟩
  intro i hzi
  by_cases he:i=j
  · subst i;exact hzW (hW hzi)
  · exact disjoint_left.1 (hDis (fun H=>he (hNext H))) (hFz ▸ hMap i hzi) (hIn _ hyY)

end GeneralMultibrot.ActualCircleEnergySeparation

/- A genuine normalized degree-d return has a distinct additional
preimage over every noncritical target. If the selected true child
branch is injective, at least one actual preimage lies outside it. -/
module
public import GeneralMultibrot.ActualUnramifiedChildCollar
public import GeneralMultibrot.ActualDiskChartCoreGeometry
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.PowerCovering
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_power_return_two_preimages {d:ℕ}(hd:2≤d)
    {U V:Set ℂ}{F:ℂ→ℂ}(hF:MapsTo F U V)
    {b:ℂ}(C₁:DiskCoordinates U b)(C₂:DiskCoordinates V (F b))
    {ω:ℂ}(hω:‖ω‖=1)
    (hPower:∀w∈ball (0:ℂ) 1,C₂.ψ (F (C₁.φ w))=ω*w^d)
    {y:ℂ}(hy:y∈V)(hy0:y≠F b):
    ∃x∈U,∃z∈U,x≠z∧F x=y∧F z=y:=by
  let u:=C₂.ψ y
  have huD:u∈ball (0:ℂ) 1:=C₂.ψb.mapsTo hy
  have hu0:u≠0:=fun H=>hy0 (C₂.ψb.injOn hy
    (hF (show b∈U by rw [←C₁.φ0];exact C₁.φb.mapsTo (mem_ball_self one_pos)))
    (H.trans C₂.ψ0.symm))
  have hω0:ω≠0:=norm_pos_iff.1 (by rw [hω];exact one_pos)
  let T:={w:ℂ//w^d=u/ω}
  have hT:Nat.card T=d:=powerFiber_natCard d (by omega) (u/ω) (div_ne_zero hu0 hω0)
  letI:Finite T:=Nat.finite_of_card_ne_zero (by rw [hT];omega)
  letI:Fintype T:=Fintype.ofFinite _
  have hTc:1<Fintype.card T:=by rw [←Nat.card_eq_fintype_card,hT];omega
  have hNT:Nontrivial T:=Fintype.one_lt_card_iff_nontrivial.1 hTc
  obtain ⟨w,z,hne⟩:=hNT.exists_pair_ne
  have hWD(t:T):t.val∈ball (0:ℂ) 1:=by
    rw [mem_ball_zero_iff]
    by_contra! h
    have hP:=one_le_pow₀ h (n:=d)
    rw [←norm_pow,t.2,norm_div,hω,div_one] at hP
    exact (not_le.2 (mem_ball_zero_iff.1 huD)) hP
  have hY(t:T):F (C₁.φ t)=y:=by
    apply C₂.ψb.injOn (hF (C₁.φb.mapsTo (hWD t))) hy
    rw [hPower t.val (hWD t),t.2,mul_comm,div_mul_cancel₀ _ hω0]
  refine ⟨C₁.φ w,C₁.φb.mapsTo (hWD w),C₁.φ z,C₁.φb.mapsTo (hWD z),?_,hY w,hY z⟩
  exact fun H=>hne (Subtype.ext (C₁.φb.injOn (hWD w) (hWD z) H))

theorem actual_extra_preimage_off_injective_child {d:ℕ}(hd:2≤d)
    {U V W:Set ℂ}{F:ℂ→ℂ}(hF:MapsTo F U V){b:ℂ}
    (C₁:DiskCoordinates U b)(C₂:DiskCoordinates V (F b))
    {ω:ℂ}(hω:‖ω‖=1)
    (hPower:∀w∈ball (0:ℂ) 1,C₂.ψ (F (C₁.φ w))=ω*w^d)
    (hInj:InjOn F W){y:ℂ}(hy:y∈V)(hy0:y≠F b):
    ∃z∈U,z∉W∧F z=y:=by
  obtain ⟨x,hx,z,hz,hne,hFx,hFz⟩:=actual_power_return_two_preimages hd hF C₁ C₂ hω hPower hy hy0
  by_cases H:x∈W
  · refine ⟨z,hz,?_,hFz⟩
    intro H'
    exact hne (hInj H H' (hFx.trans hFz.symm))
  · exact ⟨x,hx,H,hFx⟩

end GeneralMultibrot.ActualCircleEnergySeparation

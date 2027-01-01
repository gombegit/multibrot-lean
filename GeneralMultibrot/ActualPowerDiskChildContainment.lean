/- Source disk containment of every true child ordinary disk. The
proof is uniform in the number of disjoint children and the period. -/
module
public import GeneralMultibrot.ActualReturnDiskScaleControl
public import GeneralMultibrot.ActualOrdinaryExteriorMonotone
public import GeneralMultibrot.ActualExteriorPowerComparison
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualReturnDiskNormalForm
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_ordinary_norm_mono_full {A B:Set ℂ}{φA θA φB θB:ℂ→ ℂ}
    (hA:IsCompact A)(hAB:A⊆B)(EA:ExteriorPair A φA θA)(EB:ExteriorPair B φB θB)
    (z:ℂ):ordinaryNorm B θB z≤ordinaryNorm A θA z:=by
  by_cases hz:z∈B
  · rw [ordinaryNorm,if_pos hz]
    exact ordinaryNorm_ge_one EA z
  · have hAz:z∉A:=fun h=>hz (hAB h)
    simp only [ordinaryNorm,if_neg hz,if_neg hAz]
    exact actual_ordinary_exterior_norm_mono hA hAB EA EB hz

theorem actual_power_disk_child_containment {d:ℕ}(hd:0<d)
    {K U:Set ℂ}{φ θ:ℂ→ ℂ}(hK:IsCompact K)(hKn:K.Nonempty)
    (EK:ExteriorPair K φ θ)
    {F:ℂ→ ℂ}(hF:Differentiable ℂ F)(hFK:MapsTo F K K)
    {b:ℂ}{V:Set ℂ}(hMap:MapsTo F U V)
    (C₁:DiskCoordinates U b)(C₂:DiskCoordinates V (F b))
    {ω:ℂ}(hω:‖ω‖=1)
    (hPower:∀z∈ball (0:ℂ) 1,C₂.ψ (F (C₁.φ z))=ω*z^d)
    {R₀ Rparent Rtarget r₀ ρ σ t:ℝ}(hR₀:1<R₀)(hR₀p:R₀<Rparent)
    (hρ:1<ρ)(hρ₀:ρ<R₀)(hr₀:1<r₀)(ht:0<t)(ht1:t<1)
    (hσ:σ<t^d)
    (hU:roundInside K θ Rparent⊆U)
    (hTarget:V=roundInside K θ Rtarget)(hRt:1<Rtarget)
    (hInner:∀y∈closedOrdinaryDisk K θ r₀,‖C₂.ψ y‖≤σ)
    {m:ℕ}(hm:Rtarget≤R₀^m)(hρm:ρ^m≤r₀)
    {Y:Set ℂ}{φY θY:ℂ→ ℂ}(hY:IsCompact Y)(hYK:Y⊆K)
    (EY:ExteriorPair Y φY θY):
    closedOrdinaryDisk Y θY ρ⊆C₁.φ '' ball (0:ℂ) t:=by
  have hLarge:∀z:ℂ,ordinaryNorm K θ z≤R₀→ ordinaryNorm K θ (F z)≤R₀^m:=by
    intro z hz
    have hzU:z∈U:=hU (by rw [ordinaryNorm_roundInside_eq (hR₀.trans hR₀p)];exact hz.trans_lt hR₀p)
    have H:=hMap hzU
    rw [hTarget,ordinaryNorm_roundInside_eq hRt] at H
    exact H.le.trans hm
  have hComp:=actual_exterior_power_comparison hK hK EK EK hF hFK hR₀ hKn hLarge
  intro z hz
  have hzρ:ordinaryNorm K θ z≤ρ:=
    (actual_ordinary_norm_mono_full hY hYK EY EK z).trans hz
  have hzU:z∈U:=hU (by rw [ordinaryNorm_roundInside_eq (hR₀.trans hR₀p)];exact hzρ.trans_lt (hρ₀.trans hR₀p))
  have hFz: F z∈closedOrdinaryDisk K θ r₀:=
    (hComp z (hzρ.trans hρ₀.le)).trans
      ((pow_le_pow_left₀ (zero_le_one.trans (ordinaryNorm_ge_one EK z)) hzρ m).trans hρm)
  have hP:=hPower _ (C₁.ψb.mapsTo hzU)
  rw [C₁.left z hzU] at hP
  have hN:‖C₁.ψ z‖^d=‖C₂.ψ (F z)‖:=by rw [hP,norm_mul,hω,one_mul,norm_pow]
  refine ⟨C₁.ψ z,mem_ball_zero_iff.2 ?_,C₁.left z hzU⟩
  by_contra! H
  have hh:=pow_le_pow_left₀ ht.le H d
  exact (not_le.2 hσ) (hh.trans (by rw [hN];exact hInner _ hFz))

end GeneralMultibrot.ActualCircleEnergySeparation

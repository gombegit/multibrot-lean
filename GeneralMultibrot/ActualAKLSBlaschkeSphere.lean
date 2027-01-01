/- The marked inverse section takes the actual unit circle
bijectively onto that circle. This identifies the disk boundary
marking of the ambient full-ring QC extension. -/
module
public import GeneralMultibrot.ActualAKLSExtendedBlaschke
public import GeneralMultibrot.ActualJordanCollarFilling

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped ComplexConjugate
open GeneralMultibrot.UnboundedA2 GeneralMultibrot.ActualAKLSBlaschkeCollar
open GeneralMultibrot.ActualAKLSClosedPick GeneralMultibrot.ActualAKLSExtendedBlaschke
namespace GeneralMultibrot.ActualAKLSBlaschkeSphere
set_option maxHeartbeats 1600000

theorem actual_marked_collar_bijOn_sphere {d:ℕ}(hd:0 < d){ρ:ℝ}(hρ:0 ≤ ρ)(hρ₁:ρ < 1)
    {u η:ℂ}(hu:‖u‖^d ≤ ρ)(hη:‖η‖=1):
    BijOn (markedCollar d u η) (sphere (0:ℂ) 1) (sphere 0 1):=by
  let S:=sphere (0:ℂ) 1
  have hC(w:ℂ)(hw:w∈S):w∈extendedDomain d ρ u η∧‖markedCollar d u η w‖=1:=by
    have he:=mem_sphere_zero_iff_norm.1 hw
    have h:=actual_closed_collar_covered hd hρ hρ₁ hu hη (w:=w)
      (by rw [he,one_pow];exact hρ₁) he.le
    exact ⟨h.1,h.2.2 he⟩
  refine ⟨fun w hw=>mem_sphere_zero_iff_norm.2 (hC w hw).2,
    (actual_extended_collar_inj hd hρ hρ₁ hu hη).mono (fun w hw=>(hC w hw).1),?_⟩
  intro z hz
  let a:=(-u)^d
  let q:=Pick.φ u z
  let y:=markedBlaschke d u η z
  have hu₁:‖u‖ < 1:=by
    by_contra! h
    exact not_lt_of_ge ((one_le_pow₀ h (n:=d)).trans hu) hρ₁
  have ha:‖a‖ < 1:=by dsimp [a];rw [norm_pow,norm_neg];exact hu.trans_lt hρ₁
  have hqn:‖q‖=1:=Pick_norm_eq_one_circle hu₁ (mem_sphere_zero_iff_norm.1 hz)
  have hqN:‖q^d‖=1:=by rw [norm_pow,hqn,one_pow]
  have hyN:‖y‖=1:=by
    change ‖η^d*Pick.φ a (q^d)‖=1
    rw [norm_mul,norm_pow,hη,one_pow,one_mul,Pick_norm_eq_one_circle ha hqN]
  obtain ⟨w,hw⟩:=IsAlgClosed.exists_pow_nat_eq y hd
  have hwN:‖w‖=1:=by
    have h:=congrArg norm hw
    rw [norm_pow,hyN] at h
    rcases lt_trichotomy ‖w‖ 1 with h'|h'|h'
    · exact False.elim ((pow_lt_one₀ (norm_nonneg _) h' hd.ne').ne h)
    · exact h'
    · exact False.elim ((one_lt_pow₀ h' hd.ne').ne' h)
  have hwS:w∈S:=mem_sphere_zero_iff_norm.2 hwN
  let R:=collarPowerRoot d u η w
  have hη0:η ≠ 0:=norm_ne_zero_iff.1 (hη.trans_ne one_ne_zero)
  have hRPow:R^d=q^d:=by
    have hP:=actual_wide_collar_power hd hρ hρ₁ hu hη
      (w:=w) (by rw [hwN,one_pow];exact hρ₁) (by rw [hwN,one_pow,mul_one];exact hρ₁)
    change R^d=Pick.φ (-a) ((w/η)^d) at hP
    rw [div_pow,hw] at hP
    have hy:y=η^d*Pick.φ a (q^d):=rfl
    rw [hy,mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ hη0),Pick_inverse_closed ha hqN.le] at hP
    exact hP
  let ζ:=q/R
  have hq0:q ≠ 0:=norm_ne_zero_iff.1 (hqn.trans_ne one_ne_zero)
  have hR0:R ≠ 0:=by intro he;rw [he,zero_pow hd.ne'] at hRPow;exact pow_ne_zero d hq0 hRPow.symm
  have hζ:ζ^d=1:=by dsimp [ζ];rw [div_pow,hRPow,div_self (pow_ne_zero _ hq0)]
  have hζN:‖ζ‖=1:=by
    have h:=congrArg norm hζ
    rw [norm_pow,norm_one] at h
    rcases lt_trichotomy ‖ζ‖ 1 with h'|h'|h'
    · exact False.elim ((pow_lt_one₀ (norm_nonneg _) h' hd.ne').ne h)
    · exact h'
    · exact False.elim ((one_lt_pow₀ h' hd.ne').ne' h)
  refine ⟨w*ζ,mem_sphere_zero_iff_norm.2 (by rw [norm_mul,hwN,hζN,mul_one]),?_⟩
  have hRoot:collarPowerRoot d u η (w*ζ)=q:=by
    have he:(w*ζ/η)^d=(w/η)^d:=by rw [div_pow,mul_pow,hζ,mul_one,div_pow]
    change (w*ζ/η)*exp ((log (1+a/(w*ζ/η)^d)-log (1+conj a*(w*ζ/η)^d))/(d:ℂ))=q
    rw [he]
    have hRfactor:R=(w/η)*exp ((log (1+a/(w/η)^d)-log (1+conj a*(w/η)^d))/(d:ℂ)):=rfl
    calc _=ζ*R:=by rw [hRfactor];ring
         _=q:=by dsimp [ζ];exact div_mul_cancel₀ _ hR0
  unfold markedCollar
  rw [hRoot]
  exact Pick_inverse_closed hu₁ (mem_sphere_zero_iff_norm.1 hz).le

/-- The true ambient full-circle collar QC map fixes the entire
round disk as a domain, with actual inverse. -/
theorem actual_full_collar_homeomorph_disk {d:ℕ}(hd:0 < d){ρ:ℝ}(hρ:0 ≤ ρ)(hρ₁:ρ < 1)
    {u η:ℂ}(hu:‖u‖^d ≤ ρ)(hη:‖η‖=1)(Ω:ℂ≃ₜℂ)(h0:Ω 0=0)
    (hEq:∀w∈sphere (0:ℂ) 1,Ω w=markedCollar d u η w):
    BijOn Ω (sphere (0:ℂ) 1) (sphere 0 1)∧BijOn Ω (ball (0:ℂ) 1) (ball 0 1):=by
  have hB:=actual_marked_collar_bijOn_sphere hd hρ hρ₁ hu hη
  have hS:BijOn Ω (sphere (0:ℂ) 1) (sphere 0 1):=by
    refine ⟨fun w hw=>by rw [hEq w hw];exact hB.mapsTo hw,Ω.injective.injOn,?_⟩
    intro z hz
    obtain ⟨w,hw,he⟩:=hB.surjOn hz
    exact ⟨w,hw,(hEq w hw).trans he⟩
  exact ⟨hS,GeneralMultibrot.ActualJordanCollarFilling.actual_homeomorph_unit_disk h0 hS⟩

end GeneralMultibrot.ActualAKLSBlaschkeSphere

/-
Private general-degree Multibrot.
The actual finite universal annular cover inherits physical winding
minus one around every point of its marked compact hole. This uses the
proved normalized exterior conformal chart winding and the exact
logarithmic deck phase, not topological boundary extension.
-/
module
public import GeneralMultibrot.CanonicalUniversalEnd
public import GeneralMultibrot.CanonicalInnerTurn
public import GeneralMultibrot.ExteriorWinding

@[expose] public section
open Set Filter Topology Complex Metric Function
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalWinding
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.BoundedLocalBranches (holomorphic_log)
open GeneralMultibrot.ExteriorWinding (exterior exterior_winding_from_normalization)
open GeneralMultibrot.AnnularCollarCover (annularExp)
open GeneralMultibrot.AnnularMarking (WindingWitness)

def half : Set ℂ := re ⁻¹' Ioi (0:ℝ)
lemma half_open : IsOpen half := isOpen_Ioi.preimage continuous_re
lemma half_convex : Convex ℝ half := (convex_Ioi (0:ℝ)).linear_preimage Complex.reLm
lemma half_shift {s : ℂ} (hs : s ∈ half) : s+2*π*I ∈ half := by simpa [half] using hs
lemma half_unshift {s : ℂ} (hs : s ∈ half) : s-2*π*I ∈ half := by simpa [half] using hs
lemma exp_half_exterior {s : ℂ} (hs : s ∈ half) : exp s ∈ exterior := by
  change 1 < ‖exp s‖
  rw [Complex.norm_exp,Real.one_lt_exp_iff]
  exact hs

/-- Holomorphic logarithm in the ordinary exterior strip: its increment
is +2πi exactly because the normalized exterior map winds once. -/
theorem exterior_log_increment {φ : ℂ → ℂ} {a lam : ℂ}
    (φd : DifferentiableOn ℂ φ exterior) (φn : ∀ z ∈ exterior, φ z ≠ a)
    (hlam : lam ≠ 0)
    (φinf : Tendsto (fun z => φ z/z) (Bornology.cobounded ℂ) (𝓝 lam)) :
    ∃ l : ℂ → ℂ, DifferentiableOn ℂ l half ∧
      (∀ s ∈ half, exp (l s) = φ (exp s)-a) ∧
      ∀ s ∈ half, l (s+2*π*I) = l s+2*π*I := by
  have hm : MapsTo exp half exterior := fun _ hs => exp_half_exterior hs
  have hd : DifferentiableOn ℂ (fun s => φ (exp s)-a) half :=
    (φd.comp differentiable_exp.differentiableOn hm).sub_const a
  have hn : (1:ℂ) ∈ half := by simp [half]
  have : ContractibleSpace half := half_convex.contractibleSpace ⟨1,hn⟩
  have hsc : IsSimplyConnected half := (inferInstance : SimplyConnectedSpace half)
  obtain ⟨l,ld,le⟩ := holomorphic_log half_open hsc hd
    (fun s hs => sub_ne_zero.mpr (φn _ (hm hs)))
  let t₀ : ℂ := ((1/(2*π):ℝ):ℂ)
  have ht₀ : 0 < t₀.re := by simp [t₀]; positivity
  obtain ⟨L,hL⟩ := exterior_winding_from_normalization φd φn hlam φinf ht₀
  have hpath (t : ℝ) : (1:ℂ)+2*π*t*I ∈ half := by simp [half]
  have hE : ∀ (t : ℝ), annularExp (t₀+(t:ℂ)*I) = exp (1+2*π*t*I) := by
    intro t
    unfold annularExp t₀
    congr 1
    push_cast
    field_simp
  have hk := wind_eq (J := fun t : ℝ => φ (annularExp (t₀+(t:ℂ)*I))) (q:=a)
    hL.cont hL.log_eq
  have hw : wind (fun t : ℝ => φ (annularExp (t₀+(t:ℂ)*I))) a = 1 := by
    rw [hL.delta] at hk
    apply mul_left_cancel₀ two_pi_I_ne_zero
    linear_combination -hk
  have hlog := wind_eq (J:=fun t : ℝ => φ (annularExp (t₀+(t:ℂ)*I))) (q:=a)
    (L:=fun t : ℝ => l (1+2*π*t*I))
    (ld.continuousOn.comp (by fun_prop) fun t _ => hpath t)
    (fun t _ => by rw [le _ (hpath t),hE])
  rw [hw] at hlog
  simp only [ofReal_one,ofReal_zero,mul_one,mul_zero,zero_mul,add_zero] at hlog
  refine ⟨l,ld,le,fun s hs => ?_⟩
  have h := log_unique half_convex.isPreconnected
    (L₁:=fun s => l (s+2*π*I)) (L₂:=l)
    (ld.continuousOn.comp (by fun_prop) fun s hs => half_shift hs) ld.continuousOn
    (fun s hs => by rw [le _ (half_shift hs),le _ hs]
                    congr 1
                    rw [exp_add, exp_two_pi_mul_I, mul_one]) hn hs
  linear_combination h + hlog

/-- Universal annular end winds -1 about any physically omitted point a
for which the ordinary exterior inverse is normalized at infinity. -/
theorem UniversalEnd.physical_winding {Y : Set ℂ} {N : Filter ℂ} {θ P : ℂ → ℂ} {h : ℝ}
    (U : UniversalEnd Y N θ P h) {φ : ℂ → ℂ} {a lam : ℂ}
    (θnorm : ∀ z ∈ Y, 1 < ‖θ z‖) (hInv : ∀ z ∈ Y, φ (θ z)=z)
    (φd : DifferentiableOn ℂ φ exterior) (φn : ∀ z ∈ exterior, φ z ≠ a)
    (hlam : lam ≠ 0)
    (φinf : Tendsto (fun z => φ z/z) (Bornology.cobounded ℂ) (𝓝 lam))
    (y : ℝ) (hy : 0 < y) (hyh : y < h) :
    wind (fun t : ℝ => P (t+y*I)) a = -1 := by
  obtain ⟨M,Md,Me,Mp⟩ := exterior_log_increment φd φn hlam φinf
  obtain ⟨l,ld,le,lp⟩ := U.log_mark
  have lm : MapsTo l (S h) half := fun z hz => by
    have h1 := θnorm _ (U.af.maps hz)
    rw [← le z hz,Complex.norm_exp,Real.one_lt_exp_iff] at h1
    exact h1
  have hm : ∀ z ∈ S h, exp (M (l z)) = P z-a := fun z hz => by
    rw [Me _ (lm hz),le z hz,hInv _ (U.af.maps hz)]
  have hp : ∀ z ∈ S h, M (l (z+1)) = M (l z)-2*π*I := fun z hz => by
    rw [lp z hz]
    have h := Mp _ (half_unshift (lm hz))
    have e : l z-2*π*I+2*π*I = l z := by ring
    rw [e] at h
    linear_combination -h
  have ht (t : ℝ) : (t+y*I:ℂ) ∈ S h := by
    change 0 < (_:ℂ).im ∧ (_:ℂ).im < h
    simp [hy,hyh]
  have h := wind_eq (J:=fun t : ℝ=>P (t+y*I)) (q:=a)
    (L:=fun t : ℝ=>M (l (t+y*I)))
    ((Md.continuousOn.comp ld.continuousOn lm).comp (by fun_prop) fun t _ => ht t)
    (fun t _=>hm _ (ht t))
  have e : ((1:ℝ):ℂ)+y*I = ((0:ℝ):ℂ)+y*I+1 := by push_cast; ring
  rw [e,hp _ (ht 0)] at h
  apply mul_left_cancel₀ two_pi_I_ne_zero
  linear_combination -h

end GeneralMultibrot.CanonicalDeckStrip

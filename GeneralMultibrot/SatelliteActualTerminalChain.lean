/- Uniform terminal-chain theorem with the actual physical Section 18
inputs discharged. Remaining Ray record must be the true parameter ray. -/
module
public import GeneralMultibrot.SatelliteActualRootAssembly
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.SatelliteTwoCoords GeneralMultibrot.SatelliteActualRootAssembly
open GeneralMultibrot.UnboundedNearRoot (f)
namespace GeneralMultibrot.SatelliteActualTerminalChain
open GeneralMultibrot.SatelliteChains
variable [Deg:CuspDegree]
variable {C Λ:ℝ}
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

private lemma root_maxC {f:ℂ→ℂ}{n:ℕ}{Ψ φ:ℂ→ℂ}{D:Set ℂ}{Ω:ℤ→ℝ→Set ℂ}
    {cΩ aΩ CΩ Y:ℝ}(H:SatelliteChains.Root f n Ψ φ D Ω cΩ aΩ CΩ Y):
    SatelliteChains.Root f n Ψ φ D Ω cΩ aΩ (max CΩ 0) Y where
  f_diff:=H.f_diff
  isOpen_D₀:=H.isOpen_D₀
  maps:=H.maps
  zero_mem:=H.zero_mem
  φ_diff:=H.φ_diff
  φ_zero:=H.φ_zero
  φ_add:=H.φ_add
  Ω_open:=H.Ω_open
  Ω_conf:=H.Ω_conf
  Ω_mono:=H.Ω_mono
  Ψ_diff:=H.Ψ_diff
  Ψ_semi:=H.Ψ_semi
  branch:=H.branch
  one_le:=H.one_le
  upper:=H.upper
  lower:=H.lower
  decay:=H.decay
  pull:=fun a m l ha hm hml p hp=>by
    obtain ⟨hV,hS⟩:=H.pull a m l ha hm hml p hp
    refine ⟨hV,fun z hz w hw=>?_⟩
    obtain ⟨k,L,hk,hL⟩:=hS z hz w hw
    exact ⟨k,L,hk,hL.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  post:=H.post

theorem actual_terminal_chain_from_ray (hC:0<C){ι:Type*}(Z:ι→Visits.Sat C Λ)
    (hcycle:∀ i,∃ p:ℕ, ∃ b:ℂ,(Z i).n=(Z i).k*p ∧
      ExactPeriodicPoint Deg.d ((Z i).ψ 1) b p ∧
      IsPrimitiveRoot (cycleMultiplier Deg.d ((Z i).ψ 1) b p) (Z i).k)
    (K:Consts) :
    ∃ p₀ k₀:ℕ,∀ i,k₀≤(Z i).k→∀ p:ℕ,p₀≤p→∀ q:ℕ,
      ∀ chart ψS:ℂ→ℂ,∀ c:ℝ→ℂ,∀ land:ℂ,∀ pos:ℕ→ℝ→ℂ,∀ AJ:ℝ→ℂ→ℂ,∀ b:ℝ→ℂ,
      Ray K p q (f (rt (Z i)).c) (rt (Z i)).n
        (cm (Z i) 0).psi (cm (Z i) 0).phi
        (fun a r=>Om ((rt (Z i)).D 0) (cm (Z i) 0) a.toNat r) cOm
        chart ψS c land pos AJ b →
      (∀ t:ℝ,(q:ℝ)-4≤t→∃ T:ℂ,K.RT<‖T‖∧c t=chart T∧‖T-q‖<(q:ℝ)^(1/4:ℝ)) ∧
      ∃ T:ℂ,K.RT<‖T‖∧land=chart T∧‖T-q‖<(q:ℝ)^(1/4:ℝ) := by
  obtain ⟨aΩ,CΩ,Y,k₀,hRoot⟩:=actual_chains_root_julia hC Z hcycle
  obtain ⟨p₀,hTerm⟩:=SatelliteChains.Ray.prop_21_5 K cOm aΩ (max CΩ 0) Y cOm_pos
    (cOm_le.trans (by norm_num)) (le_max_right _ _)
  refine ⟨p₀,k₀,fun i hi p hp q chart ψS c land pos AJ b hR=>?_⟩
  exact hTerm p hp q _ _ _ _ _ _ chart ψS c land pos AJ b
    (root_maxC (hRoot i hi).1) (hRoot i hi).2 hR
end GeneralMultibrot.SatelliteActualTerminalChain

module
public import GeneralMultibrot.PolynomialCovering
public import GeneralMultibrot.FilledJulia
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.PowerCovering
namespace GeneralMultibrot.ActualPrimitivePowerCoreRotation
set_option maxHeartbeats 1000000

/-- A genuine degree-d hybrid model on the compact return core forces
complete d-th-power fibers in the original normalized core. This does
not assume rotation invariance of the initially chosen convergence
domain or of the original admissible filled set. -/
theorem actual_hybrid_power_core_complete {d : ℕ} (hd : 2 ≤ d)
    {K N : Set ℂ} (hKN : K ⊆ N) (h0 : 0 ∈ K)
    {g v : ℂ → ℂ} (hV : ∀ z ∈ N, g z = v (z ^ d))
    (hVi : InjOn v ((fun z : ℂ => z ^ d) '' N))
    {a : ℂ} {J : ℂ ≃ₜ ℂ} (hJ0 : J 0 = 0)
    (hJ : J '' K = filledJuliaSet d a)
    (hConj : ∀ z ∈ K, J (g z) = criticalIter d a (J z)) :
    (fun z : ℂ => z ^ d) ⁻¹' ((fun z : ℂ => z ^ d) '' K) = K := by
  have hd0 : 0 < d := by omega
  refine subset_antisymm ?_ ?_
  swap
  · intro x hx
    exact mem_image_of_mem _ hx
  intro x hx
  obtain ⟨z,hz,hzx⟩ := hx
  change z^d = x^d at hzx
  by_cases hz0 : z = 0
  · have hx0 : x = 0 := by
      have hxpow : x ^ d = 0 := by rw [←hzx,hz0,zero_pow hd0.ne']
      by_contra hne
      exact pow_ne_zero _ hne hxpow
    rwa [hx0]
  have hJz : J z ∈ filledJuliaSet d a := by rw [←hJ]; exact mem_image_of_mem J hz
  have hJz0 : J z ≠ 0 := by
    intro h
    exact hz0 (J.injective (h.trans hJ0.symm))
  let w := criticalIter d a (J z)
  have hw : w ≠ a := by
    have hp : (J z)^d ≠ 0 := pow_ne_zero _ hJz0
    intro he
    apply hp
    change (J z)^d + a = a at he
    exact add_right_cancel (he.trans (zero_add a).symm)
  have hwK : w ∈ filledJuliaSet d a := by
    change J z ∈ (criticalIter d a) ⁻¹' filledJuliaSet d a
    rwa [preimage_filledJuliaSet hd a]
  let R : Set ℂ := {u | criticalIter d a u = w}
  let S : Set ℂ := J.symm '' R
  let T : Set ℂ := {u | u^d = z^d}
  have hRK : R ⊆ filledJuliaSet d a := by
    intro u hu
    change criticalIter d a u = w at hu
    rw [←preimage_filledJuliaSet hd a]
    change criticalIter d a u ∈ filledJuliaSet d a
    rwa [hu]
  have hSK : S ⊆ K := by
    rintro u ⟨b,hb,rfl⟩
    have hb' := hRK hb
    rw [←hJ] at hb'
    obtain ⟨y,hy,rfl⟩ := hb'
    simpa
  have hST : S ⊆ T := by
    intro u hu
    have huK := hSK hu
    obtain ⟨b,hb,rfl⟩ := hu
    have hgu : g (J.symm b)=g z := J.injective (by
      rw [hConj _ huK,J.apply_symm_apply,hConj _ hz]
      exact hb)
    exact hVi (mem_image_of_mem _ (hKN huK))
      (mem_image_of_mem _ (hKN hz))
      ((hV _ (hKN huK)).symm.trans (hgu.trans (hV _ (hKN hz))))
  have hSc : S.ncard = d := by
    change (J.symm '' R).ncard = d
    rw [ncard_image_of_injective _ J.symm.injective]
    exact criticalIter_fiber_natCard d hd0 a w hw
  have hTc : T.ncard = d := powerFiber_natCard d hd0 (z^d) (pow_ne_zero _ hz0)
  have hTf : T.Finite := powerFiber_finite d hd0 (z^d) (pow_ne_zero _ hz0)
  have hSTeq : S=T := eq_of_subset_of_ncard_le hST (by rw [hSc,hTc]) hTf
  apply hSK
  rw [hSTeq]
  exact hzx.symm
end GeneralMultibrot.ActualPrimitivePowerCoreRotation

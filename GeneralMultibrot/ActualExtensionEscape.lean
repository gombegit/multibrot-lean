/-
Actual orbit boundedness for the global polynomial-like extension:
the finite-time departure from the embedded source is equivalent to
escape under its exact expanding exterior power formula.
-/
module
public import GeneralMultibrot.ActualPolynomialLikeExtension

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.QCPowerInvariantHolomorphy
noncomputable section
namespace GeneralMultibrot.ActualExtensionEscape
set_option maxHeartbeats 1000000

/-- Exact exterior expansion for parameters chosen in the analytic
straightening model. -/
theorem actual_extension_bounded_iff_trapped {Q:ℂ→ℂ} {A:Set ℂ} {d:ℕ} (hd:2≤d)
    {ρ c s:ℝ} (hc:0<c) (hcρ:c<ρ) (hs:0<s) (hρs:ρ<s^d)
    {ω:ℂ} (hω:‖ω‖=1)
    (hA:A⊆ball (0:ℂ) ρ)
    (hOutside:∀z:ℂ,ρ≤‖z‖→Q z=(ω*((s/c:ℝ):ℂ)^d)*z^d)
    (hExit:∀z∉A,s^d≤‖Q z‖) :
    ∀ z:ℂ,IsBounded (range fun n:ℕ=>Q^[n] z) ↔ ∀n:ℕ,Q^[n] z∈A := by
  have hρ : 0<ρ := hc.trans hcρ
  let β := (s^d/ρ)*(ρ/c)^d
  have hβ : 1<β := by
    have h1 := (one_lt_div hρ).mpr hρs
    have h2 := (one_lt_div hc).mpr hcρ
    have hpow : 1<(ρ/c)^d := one_lt_pow₀ h2 (by omega:d≠0)
    dsimp [β]
    nlinarith
  have hExpand : ∀w:ℂ,ρ≤‖w‖→β*‖w‖≤‖Q w‖ := by
    intro w hw
    rw [hOutside w hw,norm_mul,norm_mul,norm_pow,norm_pow,hω,Complex.norm_real,Real.norm_of_nonneg (div_nonneg hs.le hc.le),one_mul]
    have hd1 : d=d-1+1 := by omega
    have hpow : ρ^(d-1)≤‖w‖^(d-1) := pow_le_pow_left₀ hρ.le hw _
    have hβeq : β=(s/c)^d*ρ^(d-1) := by
      dsimp [β]
      rw [div_pow,div_pow,show ρ^d=ρ^(d-1)*ρ by conv_lhs=>rw [hd1,pow_succ]]
      field_simp
    rw [hβeq,mul_assoc,show ‖w‖^d=‖w‖^(d-1)*‖w‖ by conv_lhs=>rw [hd1,pow_succ]]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)) (by positivity)
  have hExpIter : ∀w:ℂ,ρ≤‖w‖→∀n:ℕ,
      ρ≤‖Q^[n] w‖ ∧ β^n*‖w‖≤‖Q^[n] w‖ := by
    intro w hw n
    induction n with
    | zero => simpa using hw
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have he := hExpand _ ih.1
      have hβpos : 0<β := zero_lt_one.trans hβ
      refine ⟨by nlinarith [ih.1,he],?_⟩
      calc β^(n+1)*‖w‖=β*(β^n*‖w‖) := by rw [pow_succ]; ring
        _≤β*‖Q^[n] w‖ := mul_le_mul_of_nonneg_left ih.2 hβpos.le
        _≤_ := he
  intro z
  constructor
  · intro hBound n
    by_contra! hn
    let w := Q^[n+1] z
    have hwρ : ρ≤‖w‖ := hρs.le.trans (by rw [show w=Q (Q^[n] z) by unfold w; rw [Function.iterate_succ_apply']]; exact hExit _ hn)
    have hsub : range (fun j:ℕ=>Q^[j] w) ⊆ range (fun j:ℕ=>Q^[j] z) := by
      rintro _ ⟨j,rfl⟩
      exact ⟨j+(n+1),by change Q^[j+(n+1)] z=Q^[j] w; rw [Function.iterate_add_apply]⟩
    obtain ⟨M,hM⟩ := (hBound.subset hsub).exists_norm_le
    have hM' : ∀j:ℕ,β^j*‖w‖≤M := fun j=>(hExpIter w hwρ j).2.trans (hM _ ⟨j,rfl⟩)
    have ht : Tendsto (fun j:ℕ=>β^j*‖w‖) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hβ).atTop_mul_const (hρ.trans_le hwρ)
    obtain ⟨j,hj⟩ := (ht.eventually_gt_atTop M).exists
    exact (not_lt_of_ge (hM' j)) hj
  · intro htrap
    apply isBounded_ball.subset
    rintro _ ⟨n,rfl⟩
    exact hA (htrap n)

end GeneralMultibrot.ActualExtensionEscape

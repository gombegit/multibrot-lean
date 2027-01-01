/- The actual branch near the identity lifts a near-identity inverse in
the d-th power plane. It intertwines *all* rotations at once and retains
uniform convergence on the complete compact preimage. -/
module
public import GeneralMultibrot.ActualPrimitiveUnitLinearFactor
public import GeneralMultibrot.ActualPrimitivePowerNeighborhood
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
@[expose] public section
noncomputable section
open Set Function Filter Topology Metric Complex Bornology
namespace GeneralMultibrot.ActualPrimitiveNearIdentityPowerRoot
open GeneralMultibrot.ActualPrimitiveUnitLinearFactor
open GeneralMultibrot.ActualPrimitivePowerNeighborhood
set_option maxHeartbeats 3000000

theorem actual_near_identity_power_root {d:ℕ}(hd:0<d)
    {O V:Set ℂ}(hO:IsOpen O) (hV:IsOpen V) (hO0:0∈O)
    (hVC:IsCompact (closure V)) (hVO:closure V⊆O)
    {u:ℕ→ℂ→ℂ}(hUd:∀ᶠ j in atTop,DifferentiableOn ℂ (u j) O)
    (hu0:∀ᶠ j in atTop,u j 0=0) (hu:TendstoLocallyUniformlyOn u id atTop O):
    let P:=fun z:ℂ=>z^d
    ∃ρ:ℕ→ℂ→ℂ,
      (∀j,ρ j 0=0)∧
      (∀(j:ℕ) (ω z:ℂ),ω^d=1→ρ j (ω*z)=ω*ρ j z)∧
      (∀ᶠ j in atTop,DifferentiableOn ℂ (ρ j) (P⁻¹'V))∧
      TendstoUniformlyOn ρ id atTop (P⁻¹'closure V)∧
      (∀ᶠ j in atTop,∀z∈P⁻¹'closure V,(ρ j z)^d=u j (z^d)):=by
  let P:ℂ→ℂ:=fun z=>z^d
  let q:=fun j=>linearFactor (u j)
  obtain ⟨hQ,hQL⟩:=actual_linear_factor_limit hO hO0 hUd hu0 hu
  let B:ℂ→ℂ:=fun y=>Complex.exp (Complex.log y/(d:ℂ))
  let ρ:ℕ→ℂ→ℂ:=fun j z=>z*B (q j (P z))
  have hB1:B 1=1:=by simp[B]
  have hBcont:ContinuousAt B 1:=((continuousAt_clog (by left;norm_num)).div_const _).cexp
  have hdC:(d:ℂ)≠0:=by exact_mod_cast hd.ne'
  have hQUnif:TendstoUniformlyOn q (fun _=>1) atTop (closure V):=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hVC).1 (hQL.mono hVO)
  have hNear:∀ᶠ j in atTop,∀w∈closure V, q j w∈slitPlane:=by
    filter_upwards[Metric.tendstoUniformlyOn_iff.1 hQUnif (1/2) (by norm_num)] with j hj w hw
    have hn:‖q j w-1‖<1/2:=by simpa[dist_eq_norm,norm_sub_rev] using hj w hw
    have hr:=Complex.abs_re_le_norm (q j w-1)
    rw[sub_re,one_re] at hr
    exact Or.inl (by linarith [neg_abs_le ((q j w).re-1)])
  have hPd:Differentiable ℂ P:=by unfold P;fun_prop
  have hPc:Continuous P:=hPd.continuous
  have hPD:IsOpen (P⁻¹'V):=hV.preimage hPc
  have hRhoD:∀ᶠ j in atTop,DifferentiableOn ℂ (ρ j) (P⁻¹'V):=by
    filter_upwards[hQ,hNear] with j hj hn
    have hM:MapsTo P (P⁻¹'V) O:=fun z hz=>hVO (subset_closure hz)
    have hD: DifferentiableOn ℂ (fun z=>q j (P z)) (P⁻¹'V):=hj.comp hPd.differentiableOn hM
    exact differentiableOn_id.mul (((hD.clog fun z hz=>hn _ (subset_closure hz)).div_const _).cexp)
  have hRhoU:TendstoUniformlyOn ρ id atTop (P⁻¹'closure V):=by
    have hC:IsCompact (P⁻¹'closure V):=actual_power_compact_preimage hd hVC
    obtain ⟨M,hM⟩:=hC.isBounded.exists_norm_le
    let A:=max 1 M
    have hA:0<A:=zero_lt_one.trans_le (le_max_left _ _)
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    obtain ⟨δ,hδ,hδB⟩:=Metric.continuousAt_iff.1 hBcont (ε/A) (div_pos hε hA)
    filter_upwards[Metric.tendstoUniformlyOn_iff.1 hQUnif δ hδ] with j hj z hz
    have hArg:dist (q j (P z)) 1<δ:=by simpa[dist_comm] using hj (P z) hz
    have hB:=hδB hArg
    have hBn:‖B (q j (P z))-1‖<ε/A:=by simpa[dist_eq_norm,hB1,norm_sub_rev] using hB
    have hZ:‖z‖≤A:=(hM _ hz).trans (le_max_right _ _)
    have hE:ρ j z-z=z*(B (q j (P z))-1):=by dsimp[ρ];ring
    rw[dist_comm,dist_eq_norm,show id z=z from rfl,hE,norm_mul]
    calc ‖z‖*‖B (q j (P z))-1‖≤A*‖B (q j (P z))-1‖:=mul_le_mul_of_nonneg_right hZ (norm_nonneg _)
      _<A*(ε/A):=mul_lt_mul_of_pos_left hBn hA
      _=ε:=by field_simp
  refine ⟨ρ,?_,?_,hRhoD,hRhoU,?_⟩
  · intro j;simp[ρ]
  · intro j ω z hω
    have he:P (ω*z)=P z:=by simp[P,mul_pow,hω]
    simp[ρ,he,mul_assoc]
  · filter_upwards[hNear,hu0] with j hj hzero z hz
    have hP:(B (q j (P z)))^d=q j (P z):=by
      unfold B
      rw[←Complex.exp_nat_mul,mul_div_cancel₀ _ hdC,Complex.exp_log (slitPlane_ne_zero (hj _ hz))]
    change (z*B (q j (P z)))^d=u j (z^d)
    rw[mul_pow,hP,←actual_linear_factor_eq hzero (z^d)]

end GeneralMultibrot.ActualPrimitiveNearIdentityPowerRoot

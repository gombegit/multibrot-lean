/- Actual long sibling external ray, in the same selected physical chart
as the extended collar of Lemma 2.4, not a second free function. -/
module
public import GeneralMultibrot.UnboundedSiblingActualLem24
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open ParamRays (Full coord Par Wk rayPt)
open UnboundedNearRoot.Cyc (Sat Entry diskRad sJ)
variable [Deg:CuspDegree] {C Λ:ℝ}
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

theorem actual_tail_in_physical_chart (hC:0<C){𝓒:Set (Sat C Λ)}(hE:Entry 𝓒)
    {η:ℝ}(hη:0<η):
    ∃ k₀:ℕ,∃ H:ℝ,1≤H∧∀ Y:Full C Λ,Y.sat∈𝓒→k₀≤Y.k→
      ∀ ψS A:ℂ→ℂ,AnalyticOnNhd ℂ ψS (ball 1 η)→
      (∃ s:ℝ,0<s∧EqOn (fun w:ℂ=>ψS (w^(Deg.d-1))) A (ball 1 s∩ball 0 1))→
      (∀ J:ℝ,0<J→(sJ J).re<Λ→Y.Y.ψ (Real.exp (-1/J))=A (diskRad J))→
      ∀ Φ:ℂ→ℂ,∀ α β γ:ℝ,∀ a:ℂ,Par Y Φ α β→Wk Y Φ α β a→γ=α∨γ=β→
      ∀ n q:ℕ,Y.n=n*q→0<q→∀ t:ℝ,H*Y.U*q≤t→
        ∃ w:ℂ,‖w‖≤(π+1/4)/⌊t/q/2⌋₊∧rayPt Φ n γ t=ψS (exp w) := by
  obtain ⟨k₀,K,hK,hTail⟩:=actual_tail_gam hC hE
  let r:=min η (Real.exp Λ)
  have hr:0<r:=lt_min hη (Real.exp_pos _)
  have hCont:ContinuousAt exp (0:ℂ):=Complex.continuous_exp.continuousAt
  have hEv:∀ᶠ w in 𝓝 (0:ℂ),exp w∈ball (1:ℂ) r:=by
    apply hCont.tendsto.eventually
    have hh : ∀ᶠ y in 𝓝 (1:ℂ), y ∈ ball (1:ℂ) r := ball_mem_nhds _ hr
    simpa only [Complex.exp_zero] using hh
  obtain ⟨δ,hδ,hSmall⟩:=Metric.mem_nhds_iff.1 hEv
  obtain ⟨N,hN⟩:=exists_nat_gt ((π+1/4)/δ)
  have hNr:0<(N:ℝ):=(by positivity:0<(π+1/4)/δ).trans hN
  let H:=max K (2*(N:ℝ))
  refine ⟨k₀,H,hK.trans (le_max_left _ _),?_⟩
  intro Y hY hk ψS A hψS hPower hRad Φ α β γ a hPar hWake hγ n q hn hq t ht
  obtain ⟨s,hs,hPow⟩:=hPower
  have hEq:=root_branch_agreement_of_radial Y hη hs hψS hPow hRad
  have hU:1≤Y.U:=Y.one_le
  have hqR:0<(q:ℝ):=Nat.cast_pos.2 hq
  have hKbound:K*Y.U*q≤t:=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) hqR.le).trans ht
  obtain ⟨w,hw,hRay⟩:=hTail Y hY hk Φ α β γ a hPar hWake hγ n q hn hq t hKbound
  have hHbound:2*(N:ℝ)*Y.U*q≤t:=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) hqR.le).trans ht
  have hNbound:(N:ℝ)≤t/q/2:=by
    rw [le_div_iff₀ (by norm_num:0<(2:ℝ)),le_div_iff₀ hqR]
    have hh:=mul_le_mul_of_nonneg_right hU (mul_nonneg (by norm_num:0≤(2:ℝ)) hNr.le)
    simp only [one_mul,mul_comm Y.U] at hh
    nlinarith [mul_le_mul_of_nonneg_right hh hqR.le]
  have hFloor:N≤⌊t/q/2⌋₊:=Nat.le_floor hNbound
  have hFloorR:(N:ℝ)≤(⌊t/q/2⌋₊:ℝ):=by exact_mod_cast hFloor
  have hFloorPos:0<(⌊t/q/2⌋₊:ℝ):=hNr.trans_le hFloorR
  have hδFloor:(π+1/4)<δ*(⌊t/q/2⌋₊:ℝ):=by
    calc
      _<(N:ℝ)*δ:=(div_lt_iff₀ hδ).1 hN
      _≤(⌊t/q/2⌋₊:ℝ)*δ:=mul_le_mul_of_nonneg_right hFloorR hδ.le
      _=δ*(⌊t/q/2⌋₊:ℝ):=mul_comm _ _
  have hW:‖w‖<δ:=hw.trans_lt (by rw [div_lt_iff₀ hFloorPos];linarith)
  refine ⟨w,hw,hRay.trans ?_⟩
  exact (hEq (hSmall (mem_ball_zero_iff.2 hW))).symm
end GeneralMultibrot.ActualSibling21

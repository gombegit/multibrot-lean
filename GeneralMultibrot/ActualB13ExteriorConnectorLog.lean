/- A genuine finite physical exterior connector has a continuous
positive-half-plane log lift pinned at its chosen high mark.
Its ending logarithm differs from an already fixed true log
mark by ONE literal integer deck translation. -/
module
public import GeneralMultibrot.ActualCanonicalExteriorPair
public import GeneralMultibrot.CanonicalWinding
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualCanonicalExteriorPair
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1400000

theorem actual_exterior_connector_log {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {Γ:ℝ→ℂ}(hC:ContinuousOn Γ (Icc 0 1))(hM:MapsTo Γ (Icc 0 1) (filledJuliaSet d c)ᶜ)
    {A B:ℂ}(hA:0<A.re)(hB:0<B.re)
    (h0:Γ 0=globalChi d hd c (exp A))(h1:Γ 1=globalChi d hd c (exp B)):
    ∃L:ℝ→ℂ,∃k:ℤ,ContinuousOn L (Icc 0 1) ∧
      (∀t∈Icc (0:ℝ) 1,0<(L t).re∧globalChi d hd c (exp (L t))=Γ t)∧
      L 0=A∧L 1=B+(k:ℂ)*(2*(Real.pi:ℂ)*I):=by
  let E:=actual_global_exterior_pair hd hc
  let F:=globalPhi d hd c∘Γ
  have hFc:ContinuousOn F (Icc 0 1):=E.theta_diff.continuousOn.comp hC hM
  have hN:∀t∈Icc (0:ℝ) 1,1<‖F t‖:=fun t ht=>E.theta_maps (hM ht)
  obtain ⟨W,hW,hWE⟩:=CanonicalWinding.exists_log_path hFc (q:=0)
    (fun t ht=>norm_ne_zero_iff.1 (zero_lt_one.trans (hN t ht)).ne')
  have hE:∀t∈Icc (0:ℝ) 1,exp (W t)=F t:=fun t ht=>by simpa using hWE t ht
  have hEA:exp A∈exterior:=by change 1<‖exp A‖;rw[norm_exp,Real.one_lt_exp_iff];exact hA
  have hEB:exp B∈exterior:=by change 1<‖exp B‖;rw[norm_exp,Real.one_lt_exp_iff];exact hB
  have hF0:F 0=exp A:=by change globalPhi d hd c (Γ 0)=_;rw[h0,E.left _ hEA]
  have hF1:F 1=exp B:=by change globalPhi d hd c (Γ 1)=_;rw[h1,E.left _ hEB]
  let L:=fun t=>W t+(A-W 0)
  have h0':(0:ℝ)∈Icc 0 1:=⟨le_rfl,zero_le_one⟩
  have h1':(1:ℝ)∈Icc 0 1:=⟨zero_le_one,le_rfl⟩
  have hL:∀t∈Icc (0:ℝ) 1,exp (L t)=F t:=by
    intro t ht
    have hD:exp (A-W 0)=1:=by rw[exp_sub,hE _ h0',hF0,div_self (exp_ne_zero _)]
    simp only[L,exp_add,hE _ ht,hD,mul_one]
  have hL0:L 0=A:=by dsimp[L];ring
  have hL1:exp (L 1)=exp B:=(hL _ h1').trans hF1
  obtain ⟨k,hk⟩:=exp_eq_exp_iff_exists_int.1 hL1
  refine ⟨L,k,hW.add_const _,?_,hL0,hk⟩
  intro t ht
  have h:=hN t ht
  rw[←hL _ ht,norm_exp,Real.one_lt_exp_iff] at h
  refine ⟨h,?_⟩
  rw[hL _ ht]
  exact E.right _ (hM ht)

end GeneralMultibrot.ActualNormalizedFilledEnd

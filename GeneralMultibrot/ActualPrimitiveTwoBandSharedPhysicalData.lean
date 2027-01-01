/- Exact common physical data for two independently constructed
projectors of the SAME nearby input on nested domains. The common
inverse branch is a consequence of actual closed-disk uniqueness
and uniform matching convergence. The upper return images lie
above both cutoffs by the literal Green multiplication law.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveNestedPhysicalBranch
public import GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveNestedPhysicalBranch
namespace GeneralMultibrot.ActualPrimitiveTwoBandSharedPhysicalData
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem actual_two_band_shared_physical_data
    {d:ℕ}(hd:2≤d){y:ℂ}(H:ℂ≃ₜℂ)
    {a' a b₁ b₂ c₁ c₂ s l v:ℝ}
    (haa:a'<a)(hal:a<l)(hls:s<l)(hlv:l<v)
    (hvb:v≤min b₁ b₂)(hcb₁:b₁<c₁)(hcb₂:b₂<c₂)
    (hPow:max c₁ c₂<(d:ℝ)*l)
    {X:Set ℂ}{r:ℝ}(hr:0<r)
    {f₁ f₂:ℕ→ℂ→ℂ}{f₀:ℂ→ℂ}
    {M₁ M₂:ℕ→ℂ→ℂ}{Φ₁ Φ₂:ℕ→ℂ≃ₜℂ}{χ₁ χ₂:ℂ→ℝ}
    (hEq:∀j,EqOn (f₁ j) (f₂ j) X)
    (hDisk:∀z,matedGreen d y H z∈Icc a' c₂→closedBall z r⊆X)
    (hM₁:∀j z,matedGreen d y H z∈Icc a' c₁→f₁ j (M₁ j z)=f₀ z)
    (hM₂:∀j z,matedGreen d y H z∈Icc a' c₂→
      ∀w∈closedBall z r,f₂ j w=f₀ z→w=M₂ j z)
    (hMlim:TendstoUniformlyOn M₁ id atTop {z:ℂ|matedGreen d y H z∈Icc a' c₁})
    (hΦ₁:∀j z,Φ₁ j z=z+χ₁ z •(M₁ j z-z))
    (hΦ₂:∀j z,Φ₂ j z=z+χ₂ z •(M₂ j z-z))
    (hLow:∀z,matedGreen d y H z≤a'→χ₁ z=0∧χ₂ z=0)
    (hCut:∀z,matedGreen d y H z≤min b₁ b₂→χ₁ z=χ₂ z)
    (hHigh₁:∀z,c₁≤matedGreen d y H z→χ₁ z=0)
    (hHigh₂:∀z,c₂≤matedGreen d y H z→χ₂ z=0):
    ∀ᶠ j in atTop,
      (∀z,greenPotential d y z≤s→Φ₁ j (H z)=Φ₂ j (H z))∧
      (∀z,l<greenPotential d y z→ greenPotential d y z<v→
        Φ₁ j (H z)=Φ₂ j (H z)∧
        Φ₁ j (H (criticalIter d y z))=Φ₂ j (H (criticalIter d y z))):=by
  let τ:=matedGreen d y H
  let K:={z:ℂ|τ z∈Icc a' (min c₁ c₂)}
  have hK:IsCompact K:=isCompact_matedGreenSet hd y H isCompact_Icc
  have hK₁:K⊆{z:ℂ|τ z∈Icc a' c₁}:=fun z hz=>⟨hz.1,hz.2.trans (min_le_left _ _)⟩
  have hK₂:K⊆{z:ℂ|τ z∈Icc a' c₂}:=fun z hz=>⟨hz.1,hz.2.trans (min_le_right _ _)⟩
  have hM:=actual_nested_physical_branch_common (d:=d) hK r hr hEq
    (fun z hz=>hDisk z (hK₂ hz)) (fun j z hz=>hM₁ j z (hK₁ hz))
    (fun j z hz=>hM₂ j z (hK₂ hz)) (hMlim.mono hK₁)
  filter_upwards[hM] with j hj
  have hBelow:∀z,τ z≤v→Φ₁ j z=Φ₂ j z:=by
    intro z hz
    by_cases hzA:τ z≤a'
    · obtain ⟨h₁,h₂⟩:=hLow z hzA
      rw[hΦ₁,hΦ₂,h₁,h₂,zero_smul,zero_smul]
    · have hk:z∈K:=by
        refine ⟨(lt_of_not_ge hzA).le,le_min ?_ ?_⟩
        · exact hz.trans ((hvb.trans (min_le_left _ _)).trans hcb₁.le)
        · exact hz.trans ((hvb.trans (min_le_right _ _)).trans hcb₂.le)
      rw[hΦ₁,hΦ₂,hCut z (hz.trans hvb),hj z hk]
  constructor
  · intro z hz
    apply hBelow
    change greenPotential d y (H.symm (H z))≤v
    rw[H.symm_apply_apply]
    exact hz.trans (hls.trans hlv).le
  · intro z hzL hzV
    have hSame:Φ₁ j (H z)=Φ₂ j (H z):=hBelow (H z) (by
      change greenPotential d y (H.symm (H z))≤v
      rw[H.symm_apply_apply]
      exact hzV.le)
    refine ⟨hSame,?_⟩
    have hImage:max c₁ c₂<τ (H (criticalIter d y z)):=by
      change max c₁ c₂<greenPotential d y (H.symm (H (criticalIter d y z)))
      rw[H.symm_apply_apply,greenPotential_step d hd]
      exact hPow.trans (mul_lt_mul_of_pos_left hzL (by positivity:(0:ℝ)<d))
    rw[hΦ₁,hΦ₂,hHigh₁ _ ((le_max_left _ _).trans hImage.le),
      hHigh₂ _ ((le_max_right _ _).trans hImage.le),zero_smul,zero_smul]
end GeneralMultibrot.ActualPrimitiveTwoBandSharedPhysicalData

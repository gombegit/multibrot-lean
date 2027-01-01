/- Matching physical inverse branch on the common lower collar of
two nested analytic input slices. The larger branch is evaluated
only inside the smaller domain whenever uniqueness is used.
No continuation beyond the smaller Tan domain. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveCommonPhysicalCollar
public import GeneralMultibrot.ActualPrimitiveMatingJointLimits
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.ActualPrimitiveBanachSlice
namespace GeneralMultibrot.ActualPrimitiveNestedPhysicalBranch
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem actual_nested_physical_branch_common
    {d:ℕ}{V K:Set ℂ}(hK:IsCompact K)(r:ℝ)(hr:0<r)
    {f g:ℕ→ℂ→ℂ}{f₀:ℂ→ℂ}{H₁ H₂:ℕ→ℂ→ℂ}
    (hEq:∀j,EqOn (f j) (g j) V)
    (hDisk:∀x∈K,closedBall x r⊆V)
    (h₁:∀j,∀x∈K,f j (H₁ j x)=f₀ x)
    (h₂:∀j,∀x∈K,∀v∈closedBall x r,g j v=f₀ x→v=H₂ j x)
    (hLim:TendstoUniformlyOn H₁ id atTop K):
    ∀ᶠ j in atTop,∀x∈K,H₁ j x=H₂ j x:=by
  have he:=Metric.tendstoUniformlyOn_iff.1 hLim r hr
  filter_upwards[he] with j hj
  intro x hx
  have hNear:H₁ j x∈closedBall x r:=by
    exact mem_closedBall.2 (by simpa [dist_comm] using (hj x hx).le)
  apply h₂ j x hx _ hNear
  rw[←hEq j (hDisk x hx hNear),h₁ j x hx]

/-- Once the two exact physical displacements use the same inverse
branch below the common upper plateau and the same fixed lower
cutoff, their entire lower cap agrees, and both are identity at
the d-power image of the common annulus. -/
theorem actual_nested_interpolation_agree
    {Φ₁ Φ₂ H₁ H₂:ℂ→ℂ}{χ₁ χ₂ τ:ℂ→ℝ}
    {a' s c₁ c₂:ℝ}
    (hΦ₁:∀z,Φ₁ z=z+χ₁ z • (H₁ z-z))
    (hΦ₂:∀z,Φ₂ z=z+χ₂ z • (H₂ z-z))
    (hZero:∀z,τ z≤a'→χ₁ z=0∧χ₂ z=0)
    (hCut:∀z,a'<τ z→τ z≤s→χ₁ z=χ₂ z)
    (hEq:∀z,a'<τ z→τ z≤s→H₁ z=H₂ z)
    (hOut₁:∀z,c₁<τ z→χ₁ z=0)
    (hOut₂:∀z,c₂<τ z→χ₂ z=0):
    (∀z,τ z≤s→Φ₁ z=Φ₂ z)∧
    (∀z,max c₁ c₂<τ z→Φ₁ z=Φ₂ z):=by
  constructor
  · intro z hz
    by_cases ha:τ z≤a'
    · obtain ⟨e₁,e₂⟩:=hZero z ha
      rw[hΦ₁,hΦ₂,e₁,e₂,zero_smul,zero_smul]
    · have ha':a'<τ z:=lt_of_not_ge ha
      rw[hΦ₁,hΦ₂,hCut z ha' hz,hEq z ha' hz]
  · intro z hz
    rw[hΦ₁,hΦ₂,hOut₁ z ((le_max_left _ _).trans_lt hz),
      hOut₂ z ((le_max_right _ _).trans_lt hz),zero_smul,zero_smul]

end GeneralMultibrot.ActualPrimitiveNestedPhysicalBranch

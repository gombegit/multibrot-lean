/- Actual small-residue internal link. Its degree-dependent length is
the one used by the strong, not binary, six-piece budget. -/
module
public import GeneralMultibrot.UnboundedShortenAngleCalibration
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate UpperHalfPlane ENNReal
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.UnboundedFiniteOrbitArea
namespace GeneralMultibrot.UnboundedShorten
variable [D:DynamicsDegree]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

theorem actual_small_link {d n:ℕ}(hd:2≤d){c:ℂ}(hc:IsCenter d c n)
    {G:MarkedPhaseFamily d n c}{τ:ℕ}{K C₀ s δ ε₁ ε₂:ℝ}{g:ℕ→ℂ→ℂ}
    (HS:PhysicalSetup d n c G τ K C₀ s δ ε₁ ε₂ g)
    {i:ℕ}(hi:i<n){φ φ' r r':ℝ}(hr:0<r)(hrr:r≤r')(hSmall:r'≤ε₂/4)
    (hNear:|φ-φ'|≤ε₂/4)
    (hLogR:-Real.log r≤(d:ℝ)*τ+3)(hLogR':-Real.log r'≤(d:ℝ)*τ+3)
    {P:ℂ→ℂ}{F:ℍ→ℂ}(hF:Continuous F)(hFB:∀v,‖F v‖<1)
    (hProj:∀v,P (F v)=G.H i (ee v)):
    Good {w|greenPotential d c w<(d:ℝ)^(-s)} (fun l=>g (phaseIndex n l)) P univ
      (F (pt φ r)) (F (pt φ' r')) (96*ε₂*(2*(d:ℝ)*τ+7)):=by
  let y:=ε₂/4
  have hε:0<ε₂:=HS.e1.trans_le HS.e12
  have hy:0<y:=by dsimp [y];positivity
  have hy1:y≤1:=by dsimp [y];linarith [HS.e2]
  have hr':0<r':=hr.trans_le hrr
  obtain ⟨κ,hκ,hHeight⟩:=exists_link φ φ' hr hr' (hrr.trans hSmall) hSmall
  let L:=Real.log y-Real.log r+|φ-φ'|/y+(Real.log y-Real.log r')
  have hL:0≤L:=by
    dsimp [L]
    have h1:=Real.log_le_log hr (hrr.trans hSmall)
    have h2:=Real.log_le_log hr' hSmall
    linarith [div_nonneg (abs_nonneg (φ-φ')) hy.le]
  have hMod:∀t,1-2*ε₂≤‖ee (κ t)‖:=by
    intro t
    rw [norm_ee,UpperHalfPlane.coe_im]
    have hE:=Real.add_one_le_exp (-(2*π*(κ t).im))
    have hH:=mul_le_mul_of_nonneg_left (hHeight t) (show 0≤2*π by positivity)
    have hPi:2*π*y≤2*ε₂:=by
      dsimp [y]
      nlinarith [mul_le_mul_of_nonneg_left Real.pi_le_four hε.le]
    change 2*π*(κ t).im≤2*π*y at hH
    linarith
  have hGood:=actual_good_basin hd hc HS hi κ hL hκ HS.e12 HS.e2
    (J:=univ) (fun _ _ _ t=>hMod t) hF hFB hProj
  have hLogY:Real.log y≤0:=Real.log_nonpos hy.le hy1
  have hQ:|φ-φ'|/y≤1:=(div_le_one hy).2 hNear
  have hLL:L≤2*(d:ℝ)*τ+7:=by dsimp [L];linarith
  exact hGood.mono (mul_le_mul_of_nonneg_left hLL (mul_nonneg (by norm_num) hε.le))

end GeneralMultibrot.UnboundedShorten

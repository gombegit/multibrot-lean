/- Exact physical phase direction control for radial link endpoints. -/
module
public import GeneralMultibrot.UnboundedActualShortenPieces
public import GeneralMultibrot.UnboundedShortenMultiMark
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate UpperHalfPlane ENNReal
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.UnboundedFiniteOrbitArea
namespace GeneralMultibrot.UnboundedShorten
variable [D:DynamicsDegree]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

lemma dir_ee_phase (z:ℂ):dir (ee z)=phaseAngle z.re:=by
  have e:ee z=(Real.exp (-(2*π*z.im)):ℝ)*exp ((2*π*z.re:ℝ)*I):=by
    rw [ee,ofReal_exp,←exp_add]
    congr 1
    apply Complex.ext <;> simp
  rw [e,dir_mul_exp (Real.exp_pos _),phaseAngle]

/-- Actual radial segment from r to the reference GMap cross-section y.
No boundary chart or artificial endpoint direction is assumed. -/
theorem actual_radial_direction {d n:ℕ}(hd:2≤d){c:ℂ}(hc:IsCenter d c n)
    {G:MarkedPhaseFamily d n c}{τ:ℕ}{K C₀ s δ ε₁ ε₂:ℝ}{g:ℕ→ℂ→ℂ}
    (H:PhysicalSetup d n c G τ K C₀ s δ ε₁ ε₂ g)
    {i:ℕ}(hi:i<n){φ r y:ℝ}(hr:0<r)(hry:r≤y)
    (hY:Real.exp (-(2*π*y))=1-2*ε₁)
    {P:ℂ→ℂ}(hP:ContinuousOn P (ball 0 1))
    {F:ℍ→ℂ}(hF:Continuous F)(hFB:∀v,‖F v‖<1)
    (hProj:∀v,P (F v)=G.H i (ee v)):
    ‖dir (g i (P (F (pt φ r))))-phaseAngle φ‖≤96*ε₁*(Real.log y-Real.log r)+4*ε₁:=by
  have hy:0<y:=hr.trans_le hry
  obtain ⟨γ,hγ,hHeight⟩:=exists_vertical φ hr hy
  have hℓ:0≤Real.log y-Real.log r:=sub_nonneg.2 (Real.log_le_log hr hry)
  have hVar:eVariationOn γ univ≤ENNReal.ofReal (Real.log y-Real.log r):=by
    rwa [abs_sub_comm,abs_of_nonneg hℓ] at hγ
  have hMax:∀t,(γ t).im≤y:=fun t=> (hHeight t).2.2.trans_eq (max_eq_right hry)
  have hMod:∀t,1-2*ε₁≤‖ee (γ t)‖:=by
    intro t
    rw [←hY,norm_ee,Real.exp_le_exp,UpperHalfPlane.coe_im]
    have h:=mul_le_mul_of_nonneg_left (hMax t) (show 0≤2*π by positivity)
    linarith
  have hGood:=actual_good_basin hd hc H hi γ hℓ hVar le_rfl (H.e12.trans H.e2)
    (J:=univ) (fun _ _ _ t=>hMod t) hF hFB hProj
  have hDir:=hGood.dir hP (l:=(i:ℤ)) (mem_univ _) (by rw [phaseIndex_nat hi];exact (H.maps i hi).diff.continuousOn)
  simp only [phaseIndex_nat hi] at hDir
  let w:=ee (pt φ y)
  have hw:‖w‖=1-2*ε₁:=by
    dsimp [w];rw [norm_ee,UpperHalfPlane.coe_im,pt_im hy,hY]
  have hClose:‖g i (G.H i w)-w‖≤ε₁:=(H.maps i hi).close ε₁ H.e1
    (by linarith [H.e12,H.e2]) H.hδ w hw.le
  have hgw:g i (G.H i w)≠0:=by
    intro he
    rw [he,zero_sub,norm_neg,hw] at hClose
    linarith [H.e12,H.e2]
  have hDirClose:=dir_close (u:=w) (v:=g i (G.H i w)) (by rw [hw];linarith [H.e12,H.e2]) hgw
  have hwPhase:dir w=phaseAngle φ:=by dsimp [w];rw [dir_ee_phase,UpperHalfPlane.coe_re,pt_re hy]
  rw [hwPhase] at hDirClose
  have hDirClose':‖dir (g i (P (F (pt φ y))))-phaseAngle φ‖≤4*ε₁:=by
    rw [hProj]
    rw [norm_sub_rev]
    exact hDirClose.trans (mul_le_mul_of_nonneg_left (by simpa only [norm_sub_rev w (g i (G.H i w))] using hClose) (by norm_num))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hDir hDirClose')

end GeneralMultibrot.UnboundedShorten

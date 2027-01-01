/- Physical five-piece phase calibration across two actual center basins:
the nonquadratic conclusion is a nearby integer residue. -/
module
public import GeneralMultibrot.UnboundedShortenPhysicalStrand
public import GeneralMultibrot.UnboundedActualShortenStrongSetup
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate UpperHalfPlane ENNReal
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedFiniteOrbitArea
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedActualCenterNetLift
namespace GeneralMultibrot.UnboundedShorten
variable [D:DynamicsDegree]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

lemma seven_chord_sum (a b₁ b₂ b₃ b₄ b₅ b₆ b₇:ℂ):
    ‖a-b₇‖≤‖a-b₁‖+‖b₁-b₂‖+‖b₂-b₃‖+‖b₃-b₄‖+‖b₄-b₅‖+‖b₅-b₆‖+‖b₆-b₇‖:=by
  have h:=norm_sub_le_norm_sub_add_norm_sub a b₁ b₇
  have h1:=norm_sub_le_norm_sub_add_norm_sub b₁ b₂ b₇
  have h2:=norm_sub_le_norm_sub_add_norm_sub b₂ b₃ b₇
  have h3:=norm_sub_le_norm_sub_add_norm_sub b₃ b₄ b₇
  have h4:=norm_sub_le_norm_sub_add_norm_sub b₄ b₅ b₇
  have h5:=norm_sub_le_norm_sub_add_norm_sub b₅ b₆ b₇
  linarith

lemma phase_difference_chord {d:ℕ}(hd:2≤d)(φ:ℝ):
    ‖phaseAngle (((d-1:ℕ):ℝ)*φ)-1‖=‖phaseAngle φ-phaseAngle ((d:ℝ)*φ)‖:=by
  have he:phaseAngle ((d:ℝ)*φ)=phaseAngle φ*phaseAngle (((d-1:ℕ):ℝ)*φ):=by
    unfold phaseAngle
    rw [←exp_add]
    congr 1
    rw [Nat.cast_sub (by omega:1≤d),Nat.cast_one]
    push_cast;ring
  rw [he,show phaseAngle φ-phaseAngle φ*phaseAngle (((d-1:ℕ):ℝ)*φ)=phaseAngle φ*(1-phaseAngle (((d-1:ℕ):ℝ)*φ)) by ring,
    norm_mul,norm_phaseAngle,one_mul,norm_sub_rev]

/-- For two genuine phase strands whose actual projections agree at
current and previous levels, the residue of the first anchor is
controlled. Each Good input is a true lifted strand piece. The link
is constructed in the other physical basin. -/
theorem actual_angle_calibration {d n:ℕ}(hd:2≤d){c:ℂ}(hc:IsCenter d c n)
    {G:MarkedPhaseFamily d n c}{τ:ℕ}{K C₀ s δ ε₁ ε₂:ℝ}{g:ℕ→ℂ→ℂ}
    (H₀:StrongPhysicalSetup d n c G τ K C₀ s δ ε₁ ε₂ g)
    {i j:ℕ}(hi:i<n)(hj:j<n)(hij:i≠j)
    {Q P A B:ℂ→ℂ}(hQ:Univ (centerMarks d c)ᶜ Q)(hP:Univ (centerMarks d c)ᶜ P)
    (hAc:ContinuousOn A H)(hAm:∀y∈H,‖A y‖<1)(hAe:∀y∈H,Q (A y)=G.H i (exp (-y)))
    (hBc:ContinuousOn B H)(hBm:∀y∈H,‖B y‖<1)(hBe:∀y∈H,P (B y)=G.H j (exp (-y)))
    {φ ψ r r' y:ℝ}(hψ:|ψ|≤1/2)(hr:0<r)(hrr:r≤r')(hrY:r'≤y)(hY1:y≤1)
    (hy:Real.exp (-(2*π*y))=1-2*ε₁)
    (hLogR:-Real.log r≤(d:ℝ)*τ+3)(hLogR':-Real.log r'≤(d:ℝ)*τ+3)
    {u v u' v':ℂ}(he:Q u=P v)(he':Q u'=P v')
    (g1:Good {w|greenPotential d c w<(d:ℝ)^(-s)} (fun l=>g (phaseIndex n l)) Q univ
      (physicalArm A (pt φ r)) u (96*ε₁*(2*K+2)))
    (g2:Good {w|greenPotential d c w<(d:ℝ)^(-s)} (fun l=>g (phaseIndex n l)) P univ
      v (physicalArm B (pt ψ r)) (96*ε₁*(2*K+2)))
    (g3:Good {w|greenPotential d c w<(d:ℝ)^(-s)} (fun l=>g (phaseIndex n l)) P univ
      (physicalArm B (pt ((d:ℝ)*ψ) r')) v' (96*ε₁*(2*K+2)))
    (g4:Good {w|greenPotential d c w<(d:ℝ)^(-s)} (fun l=>g (phaseIndex n l)) Q univ
      u' (physicalArm A (pt ((d:ℝ)*φ) r')) (96*ε₁*(2*K+2))):
    ∃a:ℤ,|((d-1:ℕ):ℝ)*φ-a|≤ε₂/4:=by
  let HS:=H₀.toPhysicalSetup
  have hr':0<r':=hr.trans_le hrr
  have hy0:0<y:=hr'.trans_le hrY
  have hLogY:Real.log y≤0:=Real.log_nonpos hy0.le hY1
  have hA:=physicalArm_cont hAc
  have hB:=physicalArm_cont hBc
  have hPA:=physicalArm_proj G hAe
  have hPB:=physicalArm_proj G hBe
  have r1:=actual_radial_direction hd hc HS hi hr (hrr.trans hrY) hy hQ.diff.continuousOn hA
    (physicalArm_mem hAm) hPA (φ:=φ)
  have r2:=actual_radial_direction hd hc HS hi hr' hrY hy hQ.diff.continuousOn hA
    (physicalArm_mem hAm) hPA (φ:=(d:ℝ)*φ)
  have hCG:ContinuousOn (g (phaseIndex n (i:ℤ))) {w|greenPotential d c w<(d:ℝ)^(-s)}:=by
    rw [phaseIndex_nat hi];exact (HS.maps i hi).diff.continuousOn
  have d1:=g1.dir hQ.diff.continuousOn (l:=(i:ℤ)) (mem_univ _) hCG
  have d2:=g2.dir hP.diff.continuousOn (l:=(i:ℤ)) (mem_univ _) hCG
  have d3:=g3.dir hP.diff.continuousOn (l:=(i:ℤ)) (mem_univ _) hCG
  have d4:=g4.dir hQ.diff.continuousOn (l:=(i:ℤ)) (mem_univ _) hCG
  simp only [phaseIndex_nat hi] at d1 d2 d3 d4
  rw [he] at d1
  rw [he'] at d4
  obtain ⟨κ,hκ,_⟩:=exists_link ψ ((d:ℝ)*ψ) hr hr' (hrr.trans (hrY.trans hY1)) (hrY.trans hY1)
  let L:=Real.log 1-Real.log r+|ψ-(d:ℝ)*ψ|/1+(Real.log 1-Real.log r')
  have hL:0≤L:=by
    dsimp [L]
    have h1:=Real.log_le_log hr (hrr.trans (hrY.trans hY1))
    have h2:=Real.log_le_log hr' (hrY.trans hY1)
    linarith [abs_nonneg (ψ-(d:ℝ)*ψ)]
  have hG:=actual_good_basin hd hc HS hj κ hL hκ le_rfl (HS.e12.trans HS.e2)
    (J:={(i:ℤ)}) (by
      intro l hl hli t
      rw [mem_singleton_iff.1 hl,phaseIndex_nat hi] at hli
      exact (hij hli).elim) hB (physicalArm_mem hBm) hPB
  have d5:=hG.dir hP.diff.continuousOn (l:=(i:ℤ)) (mem_singleton _) hCG
  simp only [phaseIndex_nat hi] at d5
  have hdR:(2:ℝ)≤d:=by exact_mod_cast hd
  have hτ:1≤(τ:ℝ):=by exact_mod_cast HS.hτ
  have hAbs:|ψ-(d:ℝ)*ψ|≤((d:ℝ)-1)/2:=by
    rw [show ψ-(d:ℝ)*ψ=-( (d:ℝ)-1)*ψ by ring,abs_mul,abs_neg,abs_of_nonneg (by linarith)]
    nlinarith
  have hLL:L≤3*(d:ℝ)*τ+8:=by
    dsimp [L];simp only [Real.log_one,zero_sub,div_one]
    nlinarith
  have hε0:0≤96*ε₁:=mul_nonneg (by norm_num) HS.e1.le
  have e1:96*ε₁*(Real.log y-Real.log r)+4*ε₁≤96*ε₁*((d:ℝ)*τ+3)+4*ε₁:=by
    linarith [mul_le_mul_of_nonneg_left (show Real.log y-Real.log r≤(d:ℝ)*τ+3 by linarith) hε0]
  have e2:96*ε₁*(Real.log y-Real.log r')+4*ε₁≤96*ε₁*((d:ℝ)*τ+3)+4*ε₁:=by
    linarith [mul_le_mul_of_nonneg_left (show Real.log y-Real.log r'≤(d:ℝ)*τ+3 by linarith) hε0]
  have e5:=mul_le_mul_of_nonneg_left hLL hε0
  have hTri:=seven_chord_sum (phaseAngle φ)
    (dir (g i (Q (physicalArm A (pt φ r))))) (dir (g i (P v)))
    (dir (g i (P (physicalArm B (pt ψ r)))))
    (dir (g i (P (physicalArm B (pt ((d:ℝ)*ψ) r')))))
    (dir (g i (P v'))) (dir (g i (Q (physicalArm A (pt ((d:ℝ)*φ) r'))))) (phaseAngle ((d:ℝ)*φ))
  have hTri':‖phaseAngle φ-phaseAngle ((d:ℝ)*φ)‖≤
      ‖dir (g i (Q (physicalArm A (pt φ r))))-phaseAngle φ‖+
      ‖dir (g i (Q (physicalArm A (pt φ r))))-dir (g i (P v))‖+
      ‖dir (g i (P v))-dir (g i (P (physicalArm B (pt ψ r))))‖+
      ‖dir (g i (P (physicalArm B (pt ψ r))))-dir (g i (P (physicalArm B (pt ((d:ℝ)*ψ) r'))))‖+
      ‖dir (g i (P (physicalArm B (pt ((d:ℝ)*ψ) r'))))-dir (g i (P v'))‖+
      ‖dir (g i (P v'))-dir (g i (Q (physicalArm A (pt ((d:ℝ)*φ) r'))))‖+
      ‖dir (g i (Q (physicalArm A (pt ((d:ℝ)*φ) r'))))-phaseAngle ((d:ℝ)*φ)‖:=by
    rw [norm_sub_rev (dir (g i (Q (physicalArm A (pt φ r))))) (phaseAngle φ)]
    exact hTri
  have hBound:‖phaseAngle φ-phaseAngle ((d:ℝ)*φ)‖≤ε₂:=by
    apply hTri'.trans
    have hBig:96*ε₁*(8*K+5*(d:ℝ)*τ+22)+8*ε₁≤ε₂:=
      (by
        have hle:8*K+5*(d:ℝ)*τ+22≤8*K+8*(d:ℝ)*τ+40:=by nlinarith
        linarith [H₀.angle_budget,mul_le_mul_of_nonneg_left hle hε0])
    have d5' := d5.trans e5
    nlinarith [r1.trans e1,r2.trans e2,d1,d2,d3,d4,d5']
  exact phase_chord_near_integer (HS.e1.le.trans HS.e12) (by rwa [phase_difference_chord hd])

end GeneralMultibrot.UnboundedShorten

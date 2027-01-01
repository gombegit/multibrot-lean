/- Construction of real Section 9 strands from the actual infimal
admissible pair path, by a true universal-cover deck isometry. -/
module
public import GeneralMultibrot.UnboundedShortenAgreement
public import GeneralMultibrot.UnboundedActualProp95b
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ComplexConjugate UpperHalfPlane ENNReal
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterContactDynamics
open GeneralMultibrot.UnboundedFiniteOrbitArea GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.UnboundedActualRayPairEnd GeneralMultibrot.UnboundedActualPairPath
open GeneralMultibrot.UnboundedShortenDiskAdapter GeneralMultibrot.UnboundedActualProp95b
namespace GeneralMultibrot.UnboundedShorten
variable [D:DynamicsDegree]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

/-- Actual physical strand construction: a path witnessing the real
PairLen at the centered forward phase is deck shifted to d^τ φ;
the result retains length/admissibility and its final inverse return
is exactly the originally selected physical external ray. -/
theorem actual_strand_from_pair_len {d n:ℕ}(hd:2≤d){c:ℂ}(hc:IsCenter d c n)
    (G:MarkedPhaseFamily d n c){j:ℕ}(hj:j<n)
    {Q A:ℂ→ℂ}(hQ:Univ (centerMarks d c)ᶜ Q)
    (hAc:ContinuousOn A H)(hAm:∀y∈H,‖A y‖<1)
    (hAe:∀y∈H,Q (A y)=G.H j (exp (-y)))(hA0:A 0=0)
    (hMark:G.H j 1∈phaseContacts d c n j)
    {K C₀:ℝ}(hK:2≤K)(τ:ℕ)
    {φ β θ s:ℝ}{r:ℤ}{L L':ℝ→ℂ}(hφ:|φ|≤1/2)
    (hβ:(d:ℝ)^τ*φ=β+r)
    (hL:End d hd c Q A φ θ L)
    (hL':End d hd c Q A β ((d:ℝ)^(τ*n)*θ) L')
    (hLen:PairLen d n c G Q A β L' (s-(τ*n:ℕ)) K)
    (hRoom:∀z z':ℍ,dist z z'≤2→PhysicalAdmissible d n c G (Q (ycay UpperHalfPlane.I z'))→
      greenPotential d c (Q (ycay UpperHalfPlane.I z))≤C₀ ∧
      ∀l<n,∀b:ℂ,‖b‖<1→G.H l b=Q (ycay UpperHalfPlane.I z)→Real.exp (-C₀)≤‖b‖):
    ∃ S:PhysicalStrand d n c G τ K C₀ j,S.Q=Q∧S.A=A∧S.φ=φ∧S.J τ S.b=L s:=by
  obtain ⟨R,hRd,hRm,_,hRe,hRA⟩:=actual_full_arm_inverse hd hc G hj hQ hAc hAm hAe hA0
  obtain ⟨T,hTd,hTm,hTe,hTi,hTA,hEnd⟩:=actual_pair_end_return hd hc G hj hQ hAc hAm hAe hRd hRm hRe hRA τ r hβ hL hL'
  let p:=fun v:ℍ=>toHp (T (ycay UpperHalfPlane.I v))
  have hParg:∀v,T (ycay UpperHalfPlane.I v)∈ball (0:ℂ) 1:=fun v=>hTm (mem_ball_zero_iff.2 (norm_ycay_lt _ _))
  have hpY:∀v,ycay UpperHalfPlane.I (p v)=T (ycay UpperHalfPlane.I v):=
    fun v=>toHp_ycay _ (mem_ball_zero_iff.1 (hParg v))
  have hPc:Continuous p:=by
    have h1:=hTd.continuousOn.comp_continuous
      (show Continuous (fun v:ℍ=>ycay UpperHalfPlane.I v) from
        continuous_subtype_val.comp (diskHomeomorph UpperHalfPlane.I).continuous)
      (fun v=>mem_ball_zero_iff.2 (norm_ycay_lt _ _))
    let p':ℍ→ball (0:ℂ) 1:=fun v=>⟨T (ycay UpperHalfPlane.I v),hParg v⟩
    have hP':Continuous p':=h1.subtype_mk _
    have hC:Continuous ((diskHomeomorph UpperHalfPlane.I).symm ∘ p') :=
      (diskHomeomorph UpperHalfPlane.I).symm.continuous.comp hP'
    apply hC.congr
    intro v
    apply ycay_inj UpperHalfPlane.I
    rw [hpY]
    exact (congrArg Subtype.val ((diskHomeomorph UpperHalfPlane.I).apply_symm_apply (p' v)))
  have hPi:∀z w,dist (p z) (p w)=dist z w:=by
    intro z w
    rw [←dd_ycay UpperHalfPlane.I (p z) (p w),hpY,hpY,
      hTi _ _ (norm_ycay_lt _ _) (norm_ycay_lt _ _),dd_ycay]
  obtain ⟨γ,hVar,hAdm⟩:=hLen (2*K) (by linarith)
  let γ':=γ.map hPc
  have γVar:eVariationOn γ' univ≤ENNReal.ofReal (2*K):=
    (var_map (fun z w=>(hPi z w).le) γ).trans hVar
  have γAdm:∀t,PhysicalAdmissible d n c G (Q (ycay UpperHalfPlane.I (γ' t))):=by
    intro t
    change PhysicalAdmissible d n c G (Q (ycay UpperHalfPlane.I (p (γ t))))
    rw [hpY,hTe _ (norm_ycay_lt _ _)]
    exact hAdm t
  have hβ0:((Real.log 2:ℂ)+angleLog β)∈H:=by
    change 0≤((Real.log 2:ℂ)+angleLog β).re
    rw [add_re,angleLog_re,ofReal_re,add_zero]
    positivity
  have hStart:ycay UpperHalfPlane.I (p (toHp (A ((Real.log 2:ℂ)+angleLog β))))=
      physicalArm A (pt ((d:ℝ)^τ*φ) sh):=by
    rw [hpY,toHp_ycay _ (hAm _ hβ0),hTA _ hβ0,physicalArm_pt sh_pos]
    congr 1
    have hsh:2*π*sh=Real.log 2:=by unfold sh;field_simp
    rw [hsh,hβ,angleLog_add]
    ring
  have hFinish:R^[τ] (ycay UpperHalfPlane.I (p (toHp (L' (s-(τ*n:ℕ))))))=L s:=by
    rw [hpY,toHp_ycay _ (mem_ball_zero_iff.1 (hL'.lift _).1),←hEnd]
    congr 1
    ring
  let S:PhysicalStrand d n c G τ K C₀ j :=
    { Q:=Q
      A:=A
      R:=R
      φ:=φ
      a:=p (toHp (A ((Real.log 2:ℂ)+angleLog β)))
      b:=p (toHp (L' (s-(τ*n:ℕ))))
      path:=γ'
      cov:=hQ
      Ac:=hAc
      Am:=hAm
      Ae:=hAe
      A0:=hA0
      mark:=hMark
      Rd:=hRd
      Rm:=hRm
      Re:=hRe
      RA:=hRA
      small:=hφ
      var:=γVar
      start:=hStart
      room:=fun v t hv=>hRoom v (γ' t) hv (γAdm t) }
  exact ⟨S,rfl,rfl,rfl,hFinish⟩

end GeneralMultibrot.UnboundedShorten

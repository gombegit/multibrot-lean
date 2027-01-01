/- The physical positive sibling attachment, with exact period and
correctly rooted normalized child disk chart in every degree. -/
module
public import GeneralMultibrot.UnboundedActualSiblingBinAtAttachment
public import GeneralMultibrot.UnboundedActualDelayChain
public import GeneralMultibrot.HyperbolicBoundaryJordan
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedSiblingChildChart
open ParameterRaysCore ActualParameterBoettcher ActualDynamicalRayOrder ActualRayReturnOrder
open UnboundedActualSiblingBinAtAttachment UnboundedActualDelayChain
set_option maxHeartbeats 2200000

/-- Rotation of a normalized degree-(d−1) multiplier parameter, by a root
of unity. The power chart and actual hyperbolic component are unchanged. -/
def rotate_multiplier_chart {d p:ℕ}{c:ℂ}(A:HyperbolicMultiplierChart d p c)
    {η:ℂ}(hη:‖η‖=1)(hPow:η^(d-1)=1):HyperbolicMultiplierChart d p c:=by
  have hne:η≠0:=by intro h;rw [h,norm_zero] at hη;norm_num at hη
  have hmap:MapsTo (fun z:ℂ=>η*z) (ball 0 1) (ball 0 1):=by
    intro z hz;simpa [mem_ball_zero_iff,norm_mul,hη] using hz
  have hmap':MapsTo (fun z:ℂ=>η⁻¹*z) (ball 0 1) (ball 0 1):=by
    intro z hz;simpa [mem_ball_zero_iff,norm_mul,norm_inv,hη] using hz
  refine ⟨A.center,A.center_mem,A.center_exact,(fun z=>A.ψ (η*z)),(fun z=>η⁻¹*A.χ z),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [mul_zero,A.ψ_zero]
  · intro z hz
    exact (A.ψ_analytic _ (hmap hz)).comp (analyticAt_const.mul analyticAt_id)
  · intro z hz
    have he:HasDerivAt (fun z:ℂ=>A.ψ (η*z)) (deriv A.ψ (η*z)*η) z:=
      ((A.ψ_analytic _ (hmap hz)).differentiableAt.hasDerivAt).comp z (by simpa using (hasDerivAt_id z).const_mul η)
    rw [he.deriv];exact mul_ne_zero (A.ψ_deriv_ne _ (hmap hz)) hne
  · intro z hz;exact A.ψ_maps (hmap hz)
  · intro z hz;exact analyticAt_const.mul (A.χ_analytic _ hz)
  · intro z hz;exact hmap' (A.χ_maps hz)
  · intro z hz;change η⁻¹*A.χ (A.ψ (η*z))=z
    rw [A.left_inverse (hmap hz),←mul_assoc,inv_mul_cancel₀ hne,one_mul]
  · intro z hz;change A.ψ (η*(η⁻¹*A.χ z))=z
    rw [←mul_assoc,mul_inv_cancel₀ hne,one_mul,A.right_inverse hz]
  · intro z hz;rw [A.normalize _ (hmap hz),mul_pow,hPow,one_mul]

/-- Positive parent coordinate at exactly rational numerator one. -/
theorem positive_child_parent_mark {d n q:ℕ}(hd:2≤d)(hq:2≤q)
    {c:ℂ}(hc:IsCenter d c n)(A:HyperbolicMultiplierChart d n c)
    {F:ℂ→ℂ}(hF:ContinuousOn F (closedBall 0 1))(hEq:EqOn F A.ψ (ball 0 1))
    (hRel:∀η∈closedBall (0:ℂ) 1,∃ z,PeriodicPointOfPeriod d (F η) z n∧cycleMultiplier d (F η) z n=η^(d-1)):
    let ζ:=phaseAngle (1/((q:ℝ)*((d-1:ℕ):ℝ)))
    ‖ζ‖=1 ∧ IsPrimitiveRoot (ζ^(d-1)) q ∧
    ∃ b,ExactPeriodicPoint d (F ζ) b n ∧ cycleMultiplier d (F ζ) b n=ζ^(d-1):=by
  intro ζ
  have hζ:‖ζ‖=1:=norm_phaseAngle _
  have hq0:0<q:=by omega
  have hd1:((d-1:ℕ):ℝ)≠0:=by exact_mod_cast (show d-1≠0 by omega)
  have hqR:(q:ℝ)≠0:=by exact_mod_cast hq0.ne'
  have hp:ζ^(d-1)=phaseAngle (1/(q:ℝ)):=by
    change (phaseAngle (1/((q:ℝ)*((d-1:ℕ):ℝ))))^(d-1)=_
    rw [←phaseAngle_pow]
    congr 1
    field_simp
  have hPrim:IsPrimitiveRoot (ζ^(d-1)) q:=hp.symm ▸ phase_positive_primitive q hq0
  obtain ⟨b,hbP,hbM⟩:=hRel ζ (mem_closedBall_zero_iff.2 hζ.le)
  have hBPrim:IsPrimitiveRoot (cycleMultiplier d (F ζ) b n) q:=hbM.symm ▸ hPrim
  have hMu:‖cycleMultiplier d (F ζ) b n‖=1:=Complex.norm_eq_one_of_pow_eq_one hBPrim.pow_eq_one hq0.ne'
  have hMne:cycleMultiplier d (F ζ) b n≠1:=by
    intro he
    have hh:=(hBPrim.pow_eq_one_iff_dvd 1).1 (by rw [pow_one,he])
    have hq1:=Nat.le_of_dvd (by norm_num:0<1) hh
    omega
  have hbCl:=A.neutral_boundary_phase_closure hd (actual_center_mem_locus hd hc) hF hEq hζ hbP hMu.le
  let m:=minimalPeriod (criticalIter d (F ζ)) b
  have hbE:ExactPeriodicPoint d (F ζ) b m:=periodicPoint_minimalPeriod hbP
  have hm:n=m:=by
    rcases exact_period_of_neutral_phase_closure hbE hbP hbCl with he|⟨l,hl,hPrim',hEq'⟩
    · exact he
    · apply False.elim
      apply hMne
      rw [hEq',cycleMultiplier_multiple hbE.periodic,hPrim'.pow_eq_one]
  exact ⟨hζ,hPrim,b,hm.symm ▸ hbE,hbM⟩

/-- The named attachment becomes the actual root ζ=1 of the chosen child
chart by a legal (d−1)-root-of-unity rotation. No choice of a wrong co-root. -/
theorem actual_child_root_chart {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    {c r b:ℂ}(hc:IsCenter d c (p*q))
    (hr:r∈closure (connectedComponentIn (hyperbolicLocus d) c))
    (hb:ExactPeriodicPoint d r b p)(hPrim:IsPrimitiveRoot (cycleMultiplier d r b p) q):
    ∃ (A:HyperbolicMultiplierChart d (p*q) c) (F:ℂ→ℂ), A.ψ 0=c ∧
      ContinuousOn F (closedBall 0 1)∧EqOn F A.ψ (ball 0 1)∧InjOn F (closedBall 0 1)∧F 1=r∧
      F '' closedBall 0 1=closure (connectedComponentIn (hyperbolicLocus d) c)∧
      (∀η∈closedBall (0:ℂ) 1,∃ z,PeriodicPointOfPeriod d (F η) z (p*q)∧cycleMultiplier d (F η) z (p*q)=η^(d-1)):=by
  have hcP:=actual_center_mem_locus hd hc
  obtain ⟨A⟩:=hyperbolicComponent_biholomorphic_multiplier_chart hd hcP
  obtain ⟨F,hF,hEq,hImg,hFront,hRel⟩:=A.continuous_closedDisk_extension hd hcP
  have hInj:=A.closedDisk_extension_injective hd hcP hF hEq hFront hRel
  have hm:∃ η∈closedBall (0:ℂ) 1,F η=r:=by rw [←hImg] at hr;exact hr
  obtain ⟨η,hη,hFη⟩:=hm
  obtain ⟨x,hx,hxM⟩:=hRel η hη
  have hbN:PeriodicPointOfPeriod d r b (p*q):=⟨by have:=hb.1;positivity,
    (show IsPeriodicPt (criticalIter d r) p b from hb.periodic.2).mul_const q⟩
  have hbM:cycleMultiplier d r b (p*q)=1:=by rw [cycleMultiplier_multiple hb.periodic,hPrim.pow_eq_one]
  have hxP:PeriodicPointOfPeriod d r x (p*q):=hFη ▸ hx
  have hxM':cycleMultiplier d r x (p*q)=η^(d-1):=hFη ▸ hxM
  have hxN:‖cycleMultiplier d r x (p*q)‖≤1:=by
    rw [hxM',norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hη)
  have hPow:η^(d-1)=1:=hxM'.symm.trans ((nonrepelling_same_period_multiplier_unique hd hxP hbN hxN (by rw [hbM,norm_one])).trans hbM)
  have hηN:‖η‖=1:=Complex.norm_eq_one_of_pow_eq_one hPow (by omega:d-1≠0)
  let A':=rotate_multiplier_chart A hηN hPow
  let F':ℂ→ℂ:=fun z=>F (η*z)
  have hrot:MapsTo (fun z:ℂ=>η*z) (closedBall 0 1) (closedBall 0 1):=by intro z hz;simpa [mem_closedBall_zero_iff,norm_mul,hηN] using hz
  have hrot':MapsTo (fun z:ℂ=>η*z) (ball 0 1) (ball 0 1):=by intro z hz;simpa [mem_ball_zero_iff,norm_mul,hηN] using hz
  have hη0:η≠0:=by intro he;rw [he,norm_zero] at hηN;norm_num at hηN
  have hAc:A.ψ 0=c:=by
    rw [A.ψ_zero]
    exact (A.center_unique hd (mem_connectedComponentIn (hc.hasAttractingCycle hd)) ((attractingMultiplier_eq_of_exact_attracting hd hc (by rw [hc.multiplier_zero hd,norm_zero];norm_num)).trans (hc.multiplier_zero hd))).symm
  refine ⟨A',F',?_,hF.comp (by fun_prop) hrot,?_,?_,?_,?_,?_⟩
  · change A.ψ (η*0)=c;simpa using hAc
  · intro z hz;exact hEq (hrot' hz)
  · intro x hx y hy he;exact mul_left_cancel₀ hη0 (hInj (hrot hx) (hrot hy) he)
  · change F (η*1)=r;simpa using hFη
  · rw [←hImg]
    ext x;constructor
    · rintro ⟨z,hz,rfl⟩;exact ⟨η*z,hrot hz,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      refine ⟨η⁻¹*z,?_,?_⟩
      · simpa [mem_closedBall_zero_iff,norm_mul,norm_inv,hηN] using hz
      · change F (η*(η⁻¹*z))=F z
        rw [←mul_assoc,mul_inv_cancel₀ hη0,one_mul]
  · intro ζ hζ
    obtain ⟨z,hz,hm⟩:=hRel (η*ζ) (hrot hζ)
    refine ⟨z,hz,?_⟩
    change cycleMultiplier d (F (η*ζ)) z (p*q)=ζ^(d-1)
    rw [hm,mul_pow,hPow,one_mul]

end GeneralMultibrot.UnboundedSiblingChildChart

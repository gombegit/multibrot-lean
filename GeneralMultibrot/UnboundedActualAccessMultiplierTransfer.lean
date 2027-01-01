/- Exact boundary derivative transport through the genuine unit
rotation of rational returns. A closed circle identity is enough;
the proof differentiates through the interior approach. -/
module
public import GeneralMultibrot.UnboundedActualLinearizedBoundaryMark
public import GeneralMultibrot.UnboundedSiblingMovingAccessSeed
public import GeneralMultibrot.UnboundedActualFamilyNormalizedCircle
public import GeneralMultibrot.UnboundedSiblingBlaschkeAngular
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualAccessMultiplierTransfer
open UnboundedSiblingMovingAccess UnboundedActualLinearizedBoundaryMark
open UnboundedSiblingBlaschkePolynomials
set_option maxHeartbeats 1800000

theorem derivative_eq_closed_disk {f g:ℂ→ℂ} {a x y:ℂ} (ha:‖a‖=1)
    (hf:HasDerivAt f x a) (hg:HasDerivAt g y a)
    (hEq:EqOn f g (closedBall (0:ℂ) 1)):x=y:=by
  have ha0:a≠0:=norm_ne_zero_iff.1 (by rw [ha];exact one_ne_zero)
  let w:ℝ→ℂ:=fun r=>(r:ℂ)*a
  have hW:Tendsto w (𝓝[<] (1:ℝ)) (𝓝 a):=
    (by simpa [w] using (Complex.continuous_ofReal.continuousAt (x:=(1:ℝ))).tendsto.mul_const a : Tendsto w (𝓝 (1:ℝ)) (𝓝 a)).mono_left nhdsWithin_le_nhds
  have hInt:∀ᶠ r:ℝ in 𝓝[<] (1:ℝ),r∈Ioo 0 1:=Ioo_mem_nhdsLT zero_lt_one
  have hNorm(r:ℝ)(hr:0≤r):‖w r‖=r:=by dsimp [w];rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr,ha,mul_one]
  have hNe:∀ᶠ r:ℝ in 𝓝[<] (1:ℝ),w r≠a:=hInt.mono fun r hr he=>by
    have hh:=congrArg norm he
    rw [hNorm r hr.1.le,ha] at hh
    exact hr.2.ne hh
  have hWp:Tendsto w (𝓝[<] (1:ℝ)) (𝓝[≠] a):=tendsto_nhdsWithin_iff.2 ⟨hW,hNe⟩
  have hS1:=hf.tendsto_slope.comp hWp
  have hS2:=hg.tendsto_slope.comp hWp
  have hEqS:∀ᶠ r:ℝ in 𝓝[<] (1:ℝ),slope f a (w r)=slope g a (w r):=by
    filter_upwards [hInt] with r hr
    have hWa:w r∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.2 (by rw [hNorm r hr.1.le];exact hr.2.le)
    rw [slope_def_field,slope_def_field,hEq hWa,hEq (mem_closedBall_zero_iff.2 ha.le)]
  exact tendsto_nhds_unique (hS1.congr' hEqS) hS2

theorem rotated_iterate_boundary_deriv {k q:ℕ}(hk:0<k) (P:Product k)
    {η a:ℂ} (hη:‖η‖=1) (ha:‖a‖=1) (haFix:P.B^[q] a=a)
    {F:ℂ→ℂ} {ℓ:ℂ} (hF:HasDerivAt F ℓ (η*a))
    (hRot:∀ z∈closedBall (0:ℂ) 1,F (η*z)=η*(P.B^[q] z)):
    ℓ=(P.densityIter a q:ℂ) := by
  have hη0:η≠0:=norm_ne_zero_iff.1 (by rw [hη];exact one_ne_zero)
  have ha0:a≠0:=norm_ne_zero_iff.1 (by rw [ha];exact one_ne_zero)
  have hP:HasDerivAt (P.B^[q]) (P.densityIter a q:ℂ) a:=by
    have h:=P.iterate_circle_deriv ha q
    rwa [haFix,div_self ha0,one_mul] at h
  have hLin:HasDerivAt (fun z:ℂ=>η*z) η a:=by simpa using (hasDerivAt_id a).const_mul η
  have hLeft:HasDerivAt (fun z=>F (η*z)) (ℓ*η) a:=hF.comp a hLin
  have hRight:=hP.const_mul η
  have hh:=derivative_eq_closed_disk ha hLeft hRight hRot
  rw [mul_comm ℓ η] at hh
  exact mul_left_cancel₀ hη0 hh

theorem Access.actual_multiplier_upper (D:Access) {d m:ℕ} (hd:2≤d) (hm:0<m) {c:ℂ}
    (hPhysical:D.physical=(criticalIter d c)^[m])
    (hi:InjOn D.ψ (ball 0 1)) (hK:MapsTo D.ψ (ball 0 1) (filledJuliaSet d c)):
    ‖cycleMultiplier d c D.z m‖≤D.β^5:=by
  have hSemi:∀ z∈ball (0:ℂ) 1,(criticalIter d c)^[m] (D.ψ z)=D.ψ (D.G z):=by
    rw [←hPhysical]
    exact D.semi
  obtain ⟨z,_,_,_,hBound,hLand⟩:=actual_linearized_boundary_mark hd hm D.βgt D.bnorm
    D.LA D.L0 D.LD D.lin D.sign D.holo hi hK hSemi
  rw [←tendsto_nhds_unique hLand D.land] 
  exact hBound

end GeneralMultibrot.UnboundedActualAccessMultiplierTransfer

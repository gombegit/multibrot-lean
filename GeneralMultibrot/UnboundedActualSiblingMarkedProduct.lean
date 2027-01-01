/- The selected product model is exactly the genuine moving
critical-value attracting Fatou return, including its complex
multiplier and actual critical radius. -/
module
public import GeneralMultibrot.UnboundedSiblingBlaschkeModel
public import GeneralMultibrot.CriticalValueBlaschkeMotion
public import GeneralMultibrot.UnboundedSiblingBlaschkeAngular
public import GeneralMultibrot.UnboundedSiblingReturnMultiplier
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped BigOperators
namespace GeneralMultibrot.UnboundedActualSiblingMarkedProduct
open GeneralMultibrot.CriticalValueBlaschkeMotion GeneralMultibrot.ActualBasinBlaschke
open GeneralMultibrot.AttractingBasinImmediate GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.CenterBasinChart
open GeneralMultibrot.UnboundedSiblingBlaschkePolynomials GeneralMultibrot.UnboundedSiblingBlaschkeModel
open GeneralMultibrot.UnboundedActualComplexBasinFactor GeneralMultibrot.BasinCriticalRadius
open GeneralMultibrot.BasinBlaschkeReal GeneralMultibrot.UnboundedSiblingRootProduct
open GeneralMultibrot.UnboundedSiblingReturnMultiplier GeneralMultibrot.UnboundedComplexTransfer
set_option maxHeartbeats 2800000

/-- For any genuine attracting critical-value basin at any nonzero
complex multiplier, actual rational index selection applies with
the exact physical multiplier; the disk return is not imposed. -/
theorem actual_family_marked_product {k p:ℕ} (hk:0<k) {H:Set ℂ}
    (F:Family (k+1) p H) (s:H)
    (hμ:cycleMultiplier (k+1) (s:ℂ) (F.a s) p≠0):
    ∃ η κ:ℂ,‖η‖=1 ∧ ‖κ‖=1 ∧ 0<‖F.u s‖ ∧ ‖F.u s‖<1 ∧
      ‖cycleMultiplier (k+1) (s:ℂ) (F.a s) p‖=criticalMultiplier (k+1) ‖F.u s‖ ∧
      F.u s=η*(‖F.u s‖:ℂ) ∧
      κ=cycleMultiplier (k+1) (s:ℂ) (F.a s) p / ‖cycleMultiplier (k+1) (s:ℂ) (F.a s) p‖ ∧
      ∃ P:Product k,
        P.μ=cycleMultiplier (k+1) (s:ℂ) (F.a s) p ∧
        (∀ j,P.a j=rootZero ‖F.u s‖ (ω j.succ)) ∧
        (∀ z∈closedBall (0:ℂ) 1,P.B z=κ*complexReturn (k+1) (‖F.u s‖:ℂ) z) ∧
        ∀ z∈ball (0:ℂ) 1,
          orbitPoint (k+1) (s:ℂ) ((F.G s).ψ (η*z)) p=(F.G s).ψ (η*P.B z) := by
  let d:=k+1
  have hd:2≤d:=by dsimp [d];omega
  let c:ℂ:=s
  let a:=F.a s
  let G:=F.G s
  let U:=fatouComponent d c c
  let R:ℂ→ℂ:=(criticalIter d c)^[p]
  let B:=G.φ∘R∘G.ψ
  have hUo:IsOpen U:=fatouComponent_isOpen d c c
  obtain ⟨ha,haP,haM⟩:=F.a_spec s
  obtain ⟨_,_,_,_,hc,hU,hmin⟩:=actual_attracting_criticalValue_period hd haP haM
  obtain ⟨hu,hv,hχ,hvC,hCrit,hV,hData⟩:=F.data s
  have hF:MapsTo R U U:=by
    intro z hz;have h:=mem_image_of_mem R hz
    change R '' U=U at hU
    rwa [hU] at h
  have hBh:DifferentiableOn ℂ B (ball 0 1):=G.normφ.differentiableOn.comp
    ((iterate_holo d c p).differentiableOn.comp G.ψholo (mapsTo_univ _ _)) (hF.comp G.ψbij.mapsTo)
  have hB0:B 0=0:=by change G.φ (R (G.ψ 0))=0;rw [G.ψ0,show R a=a from haP.periodic.2,G.normφ.map_base]
  have hBd:deriv B 0=cycleMultiplier d c a p:=by
    rw [show deriv B 0=deriv R a from chart_multiplier hUo G (iterate_holo d c p).differentiableOn haP.periodic.2,
      show deriv R a=cycleMultiplier d c a p from deriv_iterate_eq_cycleMultiplier _ _ _ _]
  have hEq:∀ z∈ball (0:ℂ) 1,B z=m (-F.v s) (F.χ s*(m (F.u s) z)^d):=hData
  have hRel (w:ℂ) (hw:w∈ball 0 1): m (F.v s) (B w)=F.χ s*(m (F.u s) w)^d:=by
    have hW:F.χ s*(m (F.u s) w)^d∈ball (0:ℂ) 1:=by
      rw [mem_ball_zero_iff,norm_mul,hχ,one_mul,norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 (m_maps hu hw)) (by omega)
    have hnv:‖-F.v s‖<1:=by simpa
    rw [hEq w hw,show m (F.v s) (m (-F.v s) (F.χ s*(m (F.u s) w)^d))=F.χ s*(m (F.u s) w)^d by
      simpa using m_inv hnv hW]
  obtain ⟨η,κ,hη,hκ,hu0,hrEq,huEq,hRot⟩:=actual_rotating_factor_direction hd hu hv hχ hV hBh hB0
    (by rwa [hBd]) hRel hEq
  obtain ⟨P,hPzeros,hPB⟩:=actual_product_model hk hu0 hu hκ
  have hPC : ∀ z∈ball (0:ℂ) 1,B (η*z)=η*P.B z:=by
    intro z hz
    rw [hRot z hz,hPB z (ball_subset_closedBall hz)]
    simp [d,mul_assoc]
  have hμEq:P.μ=cycleMultiplier d c a p:=by
    have hη0:η≠0:=norm_ne_zero_iff.1 (by rw [hη];exact one_ne_zero)
    have hLeft:HasDerivAt (fun z=>B (η*z)) (deriv B 0*η) 0:=by
      have hLin:HasDerivAt (fun z:ℂ=>η*z) η 0:=by convert (hasDerivAt_id (0:ℂ)).const_mul η using 1 <;> simp <;> rfl
      have hDer:=((hBh.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt)
      rw [show (0:ℂ)=η*0 by simp] at hDer
      convert hDer.comp 0 hLin using 1 <;> simp [Function.comp_def]
    have hRight := P.B_zero_deriv.const_mul η
    have hE:(fun z=>η*P.B z)=ᶠ[𝓝 (0:ℂ)] fun z=>B (η*z):=
      (show ∀ᶠ z:ℂ in 𝓝 0,z∈ball 0 1 from ball_mem_nhds _ one_pos).mono fun z hz=>(hPC z hz).symm
    have he:deriv B 0*η=η*P.μ:=(hLeft.congr_of_eventuallyEq hE).unique hRight
    rw [hBd,mul_comm] at he
    exact (mul_left_cancel₀ hη0 he).symm
  have hDerP:=P.B_zero_deriv
  have hDerR:HasDerivAt (fun z=>κ*complexReturn (k+1) (‖F.u s‖:ℂ) z)
      (κ*(criticalMultiplier (k+1) ‖F.u s‖:ℂ)) 0:=(complex_return_zero_deriv hd hu0.le hu).const_mul κ
  have hEqPR:P.B=ᶠ[𝓝 (0:ℂ)] fun z=>κ*complexReturn (k+1) (‖F.u s‖:ℂ) z:=
    (show ∀ᶠ z:ℂ in 𝓝 0,z∈ball 0 1 from ball_mem_nhds _ one_pos).mono fun z hz=>hPB z (ball_subset_closedBall hz)
  have hh:= (hDerR.congr_of_eventuallyEq hEqPR).unique hDerP
  have hrEq':‖cycleMultiplier d c a p‖=criticalMultiplier d ‖F.u s‖:=by rwa [hBd] at hrEq
  have hκEq:κ=cycleMultiplier d c a p/‖cycleMultiplier d c a p‖:=by
    apply (eq_div_iff (by exact_mod_cast norm_ne_zero_iff.2 hμ)).2
    rw [hrEq']
    exact hh.trans hμEq
  refine ⟨η,κ,hη,hκ,hu0,hu,hrEq',huEq,hκEq,P,hμEq,hPzeros,hPB,?_⟩
  intro z hz
  have hzD:η*z∈ball (0:ℂ) 1:=by rw [mem_ball_zero_iff,norm_mul,hη,one_mul];exact mem_ball_zero_iff.1 hz
  have he:=hPC z hz
  change G.φ (R (G.ψ (η*z)))=η*P.B z at he
  change R (G.ψ (η*z))=G.ψ (η*P.B z)
  rw [←he,G.inv.2 (hF (G.ψbij.mapsTo hzD))]

end GeneralMultibrot.UnboundedActualSiblingMarkedProduct

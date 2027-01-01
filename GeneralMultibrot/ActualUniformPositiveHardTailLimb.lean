/- Uniform actual whole closed satellite-limb contraction in the
positive root-near hard record branch, all unicritical degrees.
Every geometric and analytic profile is instantiated from a genuine
fixed-base satellite tail and named physical satellite link. -/
module
public import GeneralMultibrot.ActualUniformPositiveHardLimb
public import GeneralMultibrot.ActualHardTailRecordLimbTransfer
public import GeneralMultibrot.UnboundedActualHardTailTarget
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open UnboundedActualDelayChain UnboundedActualTailDelay
open ActualSatelliteClosedLimb ActualHardLimbSideTransfer
open ActualDynamicalRayOrder ActualDynamicalBoettcher ParameterRaysCore UnramifiedRaySwitch
open ActualParameterSectorSeparation ActualParameterShiftedModel
open ActualParamRayExterior
open UnboundedHardBarrierCore
open UnboundedParameterChart (T)
variable [Deg:CuspDegree]
set_option maxHeartbeats 3500000

/-- The genuine designated root branch is normalized at ζ=1. All
earlier denominators are ≤Q; the last one satisfies q²≤k≤Q.
For every actual next satellite attached at positive multiplier
rotation 0<τ≤Q^(−θ) on this same branch, its ENTIRE closed limb has
diameter ≤C_d s_H/q. In particular any actual little copy contained
there has the same bound. No additional ray-profile premise. -/
theorem actual_uniform_positive_hard_tail_limbs {pBase:ℕ}{cBase:ℂ}(hcBase:IsCenter Deg.d cBase pBase) (E:ExteriorData Deg.d)
    (hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)
    {Φ:ℂ→ℂ}(hΦ:ExtMap Deg.hd Φ){θ:ℝ}(hθ:0<θ)(hθ1:θ<1):
    ∃ C:ℝ,0<C ∧ ∃ Qmin:ℕ,∀ Q p k:ℕ,Qmin≤Q→k≤Q→
      let q:=⌊(Q:ℝ)^(θ/2)⌋₊
      q^2≤k→∀ a c:ℂ,Tail Deg.d Q pBase cBase p a→Link Deg.d p k a c→
      ∃ (A:HyperbolicMultiplierChart Deg.d (p*k) c) (F:ℂ→ℂ),
      A.ψ 0=c∧ContinuousOn F (closedBall (0:ℂ) 1)∧EqOn F A.ψ (ball 0 1)∧
      InjOn F (closedBall (0:ℂ) 1)∧
      F '' closedBall 0 1=closure (connectedComponentIn (hyperbolicLocus Deg.d) c)∧
      F 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) a)∧
      (∃ z:ℂ,ExactPeriodicPoint Deg.d (F 1) z p∧IsPrimitiveRoot (cycleMultiplier Deg.d (F 1) z p) k)∧
      ∀ τ:ℝ,0<τ→τ≤(Q:ℝ)^(-θ)→∀ m:ℕ,2≤m→∀ c':ℂ,IsCenter Deg.d c' (p*k*m)→
        let r:=F (phaseAngle (τ/((Deg.d-1:ℕ):ℝ)))
        ∀ z:ℂ,ExactPeriodicPoint Deg.d r z (p*k)→
        IsPrimitiveRoot (cycleMultiplier Deg.d r z (p*k)) m→
        r∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c')→
        ∃ α β:ℝ,α<β∧β<α+1∧PeriodicLanded E r (phaseAngle α)∧PeriodicLanded E r (phaseAngle β)∧
        c'∈Wake E α β r (parameterStrip E (1,(α+β)/2))∧
        let N:=Limb E α β r (parameterStrip E (1,(α+β)/2))
        ∀ x∈N,∀ y∈N,‖x-y‖≤C*‖deriv A.ψ 0‖/(q:ℝ):=by
  obtain ⟨ε,K,C₂,B,RTnamed,ρ,l,M,t,RT,Cg,K₀,b,Q₀,Q₁,J₀,hε,hε1,hK,hC₂,hB,hRTnamed,hρ,hl,hM,hεt,htρ,
    hRT,hSmall,hCg,hK₀,hb,hRoot,hFamily⟩:=actual_uniform_hard_tail_record_family hcBase E hE hΦ hθ hθ1
  have hrt:0<RT:=hRTnamed.trans hRT
  obtain ⟨δ,hδ,hδε,hδhalf,hLog⟩:=exists_local_log_radius hε hrt
  obtain ⟨Q₂,hNum⟩:=actual_hard_target_numeric_cutoff hθ hθ1 hδ hb
  let C:=24*Real.pi*C₂
  have hC:0<C:=by dsimp [C];positivity [show 0<C₂ by linarith]
  refine ⟨C,hC,max Q₁ Q₂,?_⟩
  intro Q p k hQ hkQ q hqk a c hChain hLink
  obtain ⟨S⟩:=hFamily Q p k ((le_max_left _ _).trans hQ) hkQ hqk a c hChain hLink
  obtain ⟨hq100,hδq,hπq,hbq,hNt⟩:=hNum Q ((le_max_right _ _).trans hQ)
  have hq2:2≤q:=by exact_mod_cast (show (2:ℝ)≤q by linarith)
  have hq0:0<(q:ℝ):=by linarith
  let R:=S.R
  have hPrim:IsPrimitiveRoot (cycleMultiplier Deg.d (R.F 1) R.b p) k:=R.hMultiplier.symm ▸ R.hPrim
  let η:=phaseAngle (1/((q:ℝ)*((Deg.d-1:ℕ):ℝ)))
  have hEtaEq:R.F η=coord R.X.Y.ψ (q:ℂ):=by
    have hh:=hRoot R.X R.A.ψ_analytic R.hF R.hEq R.hRad (1/(q:ℝ))
      (by rwa [abs_of_nonneg (by positivity)])
    have hEta:η=phaseAngle ((1/(q:ℝ))/((Deg.d-1:ℕ):ℝ)):=by dsimp [η];congr 1;ring
    rw [hEta,hh]
    unfold coord phaseAngle T
    congr 2
    push_cast
    field_simp [show (q:ℂ)≠0 from Nat.cast_ne_zero.2 (by omega)]
  -- The ancestor closure and true sibling closure are both actual
  -- images of their normalized closed component charts.
  have hAnc:R.F 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) a):=by
    rw [R.hAttach,←R.parComponent]
    have hC:ContinuousOn R.FPar (closure (ball (0:ℂ) 1)):=by
      rw [closure_ball _ (by norm_num:(1:ℝ)≠0)];exact R.hFPar
    have hI:=hC.image_closure
    have hζ:R.ζ∈closure (ball (0:ℂ) 1):=by
      rw [closure_ball _ (by norm_num:(1:ℝ)≠0)];exact mem_closedBall_zero_iff.2 R.hζ.le
    apply closure_mono _ (hI ⟨R.ζ,hζ,rfl⟩)
    rintro x ⟨w,hw,rfl⟩
    rw [R.hEqPar hw];exact R.APar.ψ_maps hw
  refine ⟨R.A,R.F,R.hA0,R.hF,R.hEq,R.hFInj,R.hImg,hAnc,⟨R.b,R.hPeriod,hPrim⟩,?_⟩
  intro τ hτ hτQ m hm c' hc' r z hz hPrim' hr'
  obtain ⟨hτb,hτq,hτhalf,hξ,hξne,hRight⟩:=hNt τ hτ hτQ
  obtain ⟨hAnc',hSib,hTarget,hTargetRoot,hSibRoot,hTargetSib⟩:=
    actual_named_hard_tail_target_placement R hq2 hτ hτq
  have hAttach:R.X.Y.ψ (phaseAngle τ)=r:=
    (hRoot R.X R.A.ψ_analytic R.hF R.hEq R.hRad τ (by rwa [abs_of_pos hτ])).symm
  have hSib':coord R.X.Y.ψ (q:ℂ)∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c):=hEtaEq ▸ hSib
  have hSibNe:coord R.X.Y.ψ (q:ℂ)≠r:=by rw [←hEtaEq];exact hTargetSib.symm
  obtain ⟨α,β,hAB,hB1,hAL,hBL,hInside,_,hDiam⟩:=actual_closed_limb_of_hard_tail_record E hE S hε hC₂ hB.le hRTnamed hRT hCg hSmall hLink.hk
    hLink.ha hAnc hm hc' hz hPrim' hTarget hr' hTargetRoot.symm hSib' hSibNe
    hδ hδε hδhalf hLog hδq hπq hξ hAttach hRight
  exact ⟨α,β,hAB,hB1,hAL,hBL,hInside,hDiam⟩

end GeneralMultibrot.ActualSibling21

/-
All physical finite-center Frame fields of a true satellite component,
with a single degree-dependent constant and the exact prescribed
modular numerator inverse labeling. No quantitative center-frame
axiom, schematic satellite contact or arbitrary physical arm marking.
-/
module
public import GeneralMultibrot.UnboundedActualCenterFrameAssembly
public import GeneralMultibrot.UnboundedActualCenterMultiplier
public import GeneralMultibrot.ActualSatelliteNoSecondChildLimit
public import GeneralMultibrot.UnboundedActualCenterPortraitRotation

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped ComplexConjugate
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterFrameAssembly
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.UnboundedActualCenterMultiplier
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.ActualSatelliteNoSecondChildLimit GeneralMultibrot.UnboundedActualCenterPortraitRotation
open GeneralMultibrot.CenterContactDynamics GeneralMultibrot.CenterContactClassification
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.UnboundedParameterChart
open GeneralMultibrot.ParameterRaysCore
namespace GeneralMultibrot.UnboundedActualUniformSatelliteFrame
set_option maxHeartbeats 2600000

theorem actual_uniform_physical_satellite_center_frame {d:ℕ} (hd:2≤d)
    (E:ExteriorData d) (hE:∀c,E.chart c=parameterPhi d hd c):
    letI:CuspDegree:=⟨d,hd⟩
    ∃ C:ℝ,1≤C∧∀ m k:ℕ,2≤k→∀ cPar c:ℂ,cPar∈attractingPeriodLocus d m→
      ∀ hc:IsCenter d c (m*k),
      ∀ APar:HyperbolicMultiplierChart d m cPar,∀ A:HyperbolicMultiplierChart d (m*k) c,
      ∀ FPar F:ℂ→ℂ,
      ContinuousOn FPar (closedBall (0:ℂ) 1)→EqOn FPar APar.ψ (ball 0 1)→
      ContinuousOn F (closedBall (0:ℂ) 1)→EqOn F A.ψ (ball 0 1)→
      InjOn F (closedBall (0:ℂ) 1)→F 1∈closure (connectedComponentIn (hyperbolicLocus d) c)→
      ∀ ζ:ℂ,‖ζ‖=1→IsPrimitiveRoot (ζ^(d-1)) k→F 1=FPar ζ→
      ∀ ν:ℕ,∀ ν':ℤ,ζ^(d-1)=phaseAngle ((ν:ℝ)/k)→(k:ℤ)∣(ν:ℤ)*ν'-1→
      ∃ D:Frame C,D.k=k∧D.nm=m∧D.ν=(ν:ℤ)∧D.ν'=ν' ∧
        (∀i:ℤ,D.w i=orbitPoint d c 0 (idx (k*m) i))∧
        ((D.S:Set ℂ)=centerMarks d c)∧
        (∀i:ℤ,D.P i 0∈phaseContacts d c (k*m) (idx (k*m) i))∧
        ∃ (G:MarkedPhaseFamily d (k*m) c) (T:ℤ→CuspTuple),
          (∀i,GoodCusp d (k*m) c G (idx (k*m) i) (D.P i) (T i))∧
          (∀i,D.F i=G.H (idx (k*m) i))∧
          (∀i,(T i).η=D.η i ∧ (T i).y=D.y i ∧ (T i).τ=D.τ i):=by
  letI:CuspDegree:=⟨d,hd⟩
  obtain ⟨C,hC,hBound⟩:=actual_uniform_satellite_center_inverse_multiplier hd E hE
  refine ⟨C,hC,?_⟩
  intro m k hk cPar c hcPar hc APar A FPar F hFPar hEqPar hF hEq hFInj hrCl ζ hζ hPrim hAttach ν ν' hν hInv
  have hζM:ζ^(d-1)≠1:=by
    intro he
    exact (by omega:¬k≤1) (Nat.le_of_dvd one_pos (hPrim.dvd_of_pow_eq_one _ (by rw [pow_one,he])))
  obtain ⟨b,hb,hbμ,_⟩:=boundary_tracked_nonparabolic_point hd hcPar APar hFPar hEqPar hζ hζM
  have hb':ExactPeriodicPoint d (F 1) b m:=hAttach.symm ▸ hb
  have hbμ':cycleMultiplier d (F 1) b m=ζ^(d-1):=hAttach.symm ▸ hbμ
  have hPrim':IsPrimitiveRoot (cycleMultiplier d (F 1) b m) k:=hbμ'.symm ▸ hPrim
  have hContact:=actual_satellite_center_has_contact hd hk E hE hc hrCl hb' hPrim'
  obtain ⟨q₀,g,hg,hgN,hgDiv,hgRep,hQ,_⟩:=actual_center_contact_classification hd hc hContact
  obtain ⟨q₁,hq₁,hq₁M,hRot⟩:=actual_satellite_center_contact_rotation hd hk E hE hc hContact hrCl hb'
    hPrim' (hbμ'.trans hν) hInv
  have hq₁Eq:q₁=orbitPoint d c q₀ 1:=by rw [hQ 1] at hq₁;exact hq₁
  have hq₁P':ExactPeriodicPoint d c (orbitPoint d c q₀ 1) m:=hq₁Eq ▸ hq₁M
  have hgEq:g=m:=(exact_periodic_shift hg 1).2.symm.trans hq₁P'.2
  have hqM:ExactPeriodicPoint d c q₀ m:=hgEq ▸ hg
  have hqShift:orbitPoint d c q₁ (m-1)=q₀:=by
    rw [hq₁Eq,←orbitPoint_add,show m-1+1=m by have :=hqM.1;omega,hqM.periodic.2]
  have hθ:∀j:ℕ,∃ θ:ℤ→ℝ,StrictMono θ∧(∀r,θ (r+k)=θ r+1)∧
      (∀r,∃ b:ℤ,(d:ℝ)^m*θ r=θ (r+ν)+b)∧
      (∀r,θ r∈landingAngles d hd c (orbitPoint d c q₀ j)):=by
    intro j
    obtain ⟨θ,hθm,hθP,hθR,hθL⟩:=hRot (j+(m-1))
    rw [orbitPoint_add,hqShift] at hθL
    exact ⟨θ,hθm,hθP,hθR,hθL⟩
  obtain ⟨hDer,hDerK,_⟩:=hBound m k hk cPar c hcPar hc APar A FPar F
    hFPar hEqPar hF hEq hFInj hrCl ζ hζ hPrim hAttach q₁ hq₁
  have hqμ:cycleMultiplier d c q₁ m=cycleMultiplier d c q₀ m:=by rw [hq₁Eq,cycleMultiplier_periodic_shift hqM.periodic]
  rw [hqμ] at hDer hDerK
  have hξN:‖ζ^(d-1)‖=1:=by rw [norm_pow,hζ,one_pow]
  have hInvPrim:IsPrimitiveRoot (conj (ζ^(d-1))) k:=Complex.inv_eq_conj hξN ▸ hPrim.inv
  have hc':IsCenter d c (k*m):=by rw [mul_comm k m];exact hc
  have hContacts:∀j,orbitPoint d c q₀ j∈phaseContacts d c (k*m) j:=by
    intro j
    rw [mul_comm k m,hQ j]
    exact mem_singleton _
  exact actual_center_frame_from_mark_der hd hb'.1 hk hInv hInvPrim hc' hqM hContacts hθ hC hDer hDerK

end GeneralMultibrot.UnboundedActualUniformSatelliteFrame

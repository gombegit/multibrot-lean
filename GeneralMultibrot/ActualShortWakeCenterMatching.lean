/-
A genuine parabolic root with the same two actual short periodic
parameter rays has the same chosen short wake, independent of real
turns. The degree-general center radial witness is thereby identified
with the prescribed source parameter portrait by exact two-ray
census and component root uniqueness, without a tuning theorem.
-/
module
public import GeneralMultibrot.ActualCharacteristicCenterRealization

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualCharacteristicCenterRealization
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualRepellingColandingLocus GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualRootDoubleRayUnique GeneralMultibrot.ActualCenterRayWitness
noncomputable section
namespace GeneralMultibrot.ActualShortWakeCenterMatching
set_option maxHeartbeats 1500000

/-- A circle with no more than two given points determines its unique
short (<half-turn) ordered interval up to one common integral shift. -/
theorem same_short_pair_turn {A B P Q:ℝ}
    (hAB:A<B)(hShort:B-A<1/2)(hPQ:P<Q)(hShort':Q-P<1/2)
    (hP:phaseAngle P=phaseAngle A∨phaseAngle P=phaseAngle B)
    (hQ:phaseAngle Q=phaseAngle A∨phaseAngle Q=phaseAngle B):
    ∃ k:ℤ,P=A+k∧Q=B+k := by
  have hne:=phaseAngle_ne_of_strict_turn hPQ (by linarith)
  rcases hP with hp|hp <;> rcases hQ with hq|hq
  · exact (hne (hp.trans hq.symm)).elim
  · obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 hp
    obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 hq
    have hlo:(-1:ℝ)<((k-j:ℤ):ℝ):=by push_cast;linarith
    have hhi:((k-j:ℤ):ℝ)<1:=by push_cast;linarith
    have hlo':-1<k-j:=by exact_mod_cast hlo
    have hhi':k-j<1:=by exact_mod_cast hhi
    have he:k=j:=by omega
    exact ⟨j,hj,he ▸ hk⟩
  · obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 hp
    obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 hq
    have hlo:(0:ℝ)<((k-j:ℤ):ℝ):=by push_cast;linarith
    have hhi:((k-j:ℤ):ℝ)<1:=by push_cast;linarith
    have hlo':0<k-j:=by exact_mod_cast hlo
    have hhi':k-j<1:=by exact_mod_cast hhi
    omega
  · exact (hne (hp.trans hq.symm)).elim

/-- The exact two-ray census at an actual multiplier-one parameter
identifies every pair of true short wakes, not just their endpoints. -/
theorem actual_equal_short_wake {d n:ℕ}(hd:2≤d)(hn:0<n)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c){r:ℂ}(hr:r∈parabolicReturnParameters d n)
    {A B P Q:ℝ}(hAB:A<B)(hShort:B-A<1/2)(hPQ:P<Q)(hShort':Q-P<1/2)
    (hA:PeriodicLanded E r (phaseAngle A))(hB:PeriodicLanded E r (phaseAngle B))
    (hP:PeriodicLanded E r (phaseAngle P))(hQ:PeriodicLanded E r (phaseAngle Q)):
    (∃ k:ℤ,P=A+k∧Q=B+k) ∧
      connectedComponentIn (actualClosedParameterRay E P r∪actualClosedParameterRay E Q r)ᶜ
        (parameterStrip E (1,(P+Q)/2))=
      connectedComponentIn (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ
        (parameterStrip E (1,(A+B)/2)):=by
  have hne:=phaseAngle_ne_of_strict_turn hAB (by linarith)
  obtain ⟨u,v,hAll⟩:=actual_periodic_ray_fibers_at_most_two hd hn E hE r hr
  have hClass(w:ℂ)(hw:PeriodicLanded E r w):w=phaseAngle A∨w=phaseAngle B:=by
    rcases hAll _ hA with ha|ha <;> rcases hAll _ hB with hb|hb
    · exact (hne (ha.trans hb.symm)).elim
    · simpa only [←ha,←hb] using hAll w hw
    · rcases hAll w hw with h|h
      · exact Or.inr (h.trans hb.symm)
      · exact Or.inl (h.trans ha.symm)
    · exact (hne (ha.trans hb.symm)).elim
  obtain ⟨k,hkP,hkQ⟩:=same_short_pair_turn hAB hShort hPQ hShort' (hClass _ hP) (hClass _ hQ)
  refine ⟨⟨k,hkP,hkQ⟩,?_⟩
  rw [closedParameterRay_eq_phase hd E,closedParameterRay_eq_phase hd E,
    closedParameterRay_eq_phase hd E,closedParameterRay_eq_phase hd E,hkP,hkQ,phaseAngle_add_int,phaseAngle_add_int,
    show (A+(k:ℝ)+(B+(k:ℝ)))/2=(A+B)/2+k by ring,parameterStrip_turn]

/-- Realization of the supplied true short radial pair at ANY
actual exact-period-n component center sharing its boundary
parameter. The center's own independent radial mark has exactly
these two global phases and the physically identical short wake. -/
theorem actual_supplied_short_wake_center {d n:ℕ}(hd:2≤d)(hn:2≤n)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a r:ℂ}(ha:IsCenter d a n)
    (hr:r∈closure (connectedComponentIn (hyperbolicLocus d) a))
    (hPar:r∈parabolicReturnParameters d n)
    {A B:ℝ}(hAB:A<B)(hShort:B-A<1/2)
    (hA:PeriodicLanded E r (phaseAngle A))(hB:PeriodicLanded E r (phaseAngle B)):
    ∃ D:CenterWakeData hd E a n,D.r=r∧phaseAngle D.A=phaseAngle A∧phaseAngle D.B=phaseAngle B∧
      A∈landingAngles d hd a D.y∧B∈landingAngles d hd a D.y∧
      a∈connectedComponentIn (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ
        (parameterStrip E (1,(A+B)/2)):=by
  obtain ⟨D⟩:=actual_center_short_wake_data hd E hE ha hn
  have he:D.r=r:=actual_two_ray_boundary_unique hd (by omega:0<n) E hE ha (by omega:1<n) D.hr hr D.hPar hPar
    ⟨phaseAngle D.A,phaseAngle D.B,phaseAngle_ne_of_strict_turn D.hAB D.hB1,D.hLA,D.hLB⟩
    ⟨phaseAngle A,phaseAngle B,phaseAngle_ne_of_strict_turn hAB (by linarith),hA,hB⟩
  obtain ⟨⟨k,hkA,hkB⟩,hW⟩:=actual_equal_short_wake hd (by omega:0<n) E hE hPar hAB hShort D.hAB D.hShort hA hB
    (he ▸ D.hLA) (he ▸ D.hLB)
  have hPA:phaseAngle D.A=phaseAngle A:=by rw [hkA,phaseAngle_add_int]
  have hPB:phaseAngle D.B=phaseAngle B:=by rw [hkB,phaseAngle_add_int]
  have hAL:A∈landingAngles d hd a D.y:=by
    change Tendsto (rayPt (fun (v : ℂ × ℂ) => globalChi d hd v.1 v.2) a (phaseAngle A)) (𝓝[>] 0) (𝓝 D.y)
    rw [←hPA]
    exact D.hA
  have hBL:B∈landingAngles d hd a D.y:=by
    change Tendsto (rayPt (fun (v : ℂ × ℂ) => globalChi d hd v.1 v.2) a (phaseAngle B)) (𝓝[>] 0) (𝓝 D.y)
    rw [←hPB]
    exact D.hB
  have hSide:=D.hSide
  rw [he,hW] at hSide
  exact ⟨D,he,hPA,hPB,hAL,hBL,hSide⟩

end GeneralMultibrot.ActualShortWakeCenterMatching

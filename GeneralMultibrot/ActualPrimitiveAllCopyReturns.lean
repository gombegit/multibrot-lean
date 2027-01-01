/- Genuine all-copy primitive return classification. The full-period
characteristic divider is excluded from every different physical phase,
using exact ray-side separation and the actual intermediate noncritical
return homeomorphism. No tuning, parameter rigidity, or uniform bounds
are assumed. -/
module
public import GeneralMultibrot.ActualPrimitivePortraitTwoPhases
public import GeneralMultibrot.ActualMarkedReturnPhaseSeparation
public import GeneralMultibrot.ActualRawStripRelativeFiber
public import GeneralMultibrot.ActualGRLocalReturnShrink
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.ActualRawStripRelativeFiber GeneralMultibrot.ActualMarkedReturnPhaseSeparation
open GeneralMultibrot.ActualPrimitiveFullWakeNarrowReturn GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualNarrowCopyReturn GeneralMultibrot.ActualCharacteristicOrbitSurvivors
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.PreperiodicParameterLanding GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.UnramifiedRaySwitch GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualNarrowSampleComponent GeneralMultibrot.ActualWakeNarrowCopyReturn
namespace GeneralMultibrot.ActualPrimitiveAllCopyReturns
set_option maxHeartbeats 2700000

/-- A genuine full-period characteristic mark forces the physical little
filled phases to be pairwise disjoint, including THEIR boundaries. -/
theorem actual_primitive_marked_phases_disjoint {d p:ℕ}(hd:2≤d)(hp:2≤p){c y:ℂ}
    (hc:c∈multibrotSet d)(hy:ExactPeriodicPoint d c y p)
    (R:MarkedReturnData d p c){A B:ℝ}
    (hA:A∈landingAngles d hd c y)(hB:B∈landingAngles d hd c y)
    (hAvoid:∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c y j),
      Disjoint (actualClosedRay hd c α (orbitPoint d c y j))
        (connectedComponentIn (actualClosedRay hd c A y∪actualClosedRay hd c B y)ᶜ
          (physicalStrip hd c (1,(A+B)/2))))
    (hSide:(criticalIter d c ''littleFill R.L)⊆closure
        (connectedComponentIn (actualClosedRay hd c A y∪actualClosedRay hd c B y)ᶜ
          (physicalStrip hd c (1,(A+B)/2))))
    (hSep:∀ i : ℕ,0 < i→i<p→
      (criticalIter d c ''littleFill R.L)∩((criticalIter d c)^[i] ''(criticalIter d c ''littleFill R.L))⊆{y}):
    ∀i<p,∀j<p,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L) ((criticalIter d c)^[j] ''littleFill R.L):=by
  let f:=criticalIter d c
  let S:=littleFill R.L
  let K:=f '' S
  let Q:=actualClosedRay hd c A y∪actualClosedRay hd c B y
  let U:=connectedComponentIn Qᶜ (physicalStrip hd c (1,(A+B)/2))
  have hKfill:K⊆filledJuliaSet d c:=by
    rintro z ⟨w,hw,rfl⟩
    exact littleCycle_subset_filled hy.1 R.L (mem_littleCycle.2 ⟨1,by omega,w,hw,by simp [f]⟩)
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hB
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  have hRet:f^[p] '' S=S:=actual_return_image_little_fill hd R.L R.component R.connected R.bounded R.zero
  have hRetK:f^[p] '' K=K:=by
    unfold K
    rw [image_image,show (fun x=>f^[p] (f x))=(fun x=>f (f^[p] x)) by
      funext x;rw [←iterate_succ_apply,iterate_succ_apply'],←image_image,hRet]
  have hFixK:MapsTo (f^[p]) K K:=fun z hz=>hRetK ▸ mem_image_of_mem _ hz
  have hNoOrbit(j:ℕ)(hj:0<j)(hjp:j<p):orbitPoint d c y j∉K:=by
    intro hz
    have hne:orbitPoint d c y j≠y:=by
      intro he
      have hm:Function.minimalPeriod f y≤j:=(show IsPeriodicPt f j y from he).minimalPeriod_le hj
      rw [show Function.minimalPeriod f y=p from hy.2] at hm
      omega
    have hzQ:orbitPoint d c y j∈U∪Q:=CutTopology.closure_comp hLine.1 _ (hSide hz)
    rcases hzQ with hU|hQ
    · have ha:=phase_lands_iterate hd hc hA j
      have hRay:orbitPoint d c y j∈actualClosedRay hd c ((d:ℝ)^j*A) (orbitPoint d c y j):=⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
      exact disjoint_left.1 (hAvoid j _ ha) hRay hU
    · exact hne (mem_singleton_iff.1 (hLine.2 ▸ ⟨hKfill hz,hQ⟩))
  have hDis₀:∀ i : ℕ, 0 < i → i < p → Disjoint K (f^[i] '' K):=by
    intro i hi hip
    apply disjoint_left.2
    intro z hz hz'
    have hzy:z=y:=mem_singleton_iff.1 (hSep i hi hip ⟨hz,hz'⟩)
    obtain ⟨u,hu,huZ⟩:=hz'
    have huY:f^[i] u=y:=huZ.trans hzy
    have hInj:=actual_value_phase_shift_inj hd hy.1 hip R.L R.component R.connected R.bounded R.full R.skip R.zero
    have hUF:f^[p] u=u:=by
      apply hInj (hFixK hu) hu
      rw [←iterate_add_apply,Nat.add_comm i p,iterate_add_apply,huY]
      exact hy.periodic.2
    have huOrb:orbitPoint d c y (p-i)=u:=by
      change f^[p-i] y=u
      rw [←huY,←iterate_add_apply,Nat.sub_add_cancel hip.le,hUF]
    exact hNoOrbit (p-i) (by omega) (by omega) (huOrb.symm ▸ hu)
  have hDisAll:∀ i<p,∀ j<p,i≠j→Disjoint (f^[i] ''K) (f^[j] ''K):=by
    have hOrd:∀ i j:ℕ,i<j→j<p→Disjoint (f^[i] ''K) (f^[j] ''K):=by
      intro i j hij hj
      apply disjoint_left.2
      rintro z ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
      let m:=p-j+i
      have hm:0<m:=by dsimp [m];omega
      have hmp:m<p:=by dsimp [m];omega
      have h1:f^[p-j] (f^[i] u)∈K:=by rw [←he,←iterate_add_apply,Nat.sub_add_cancel hj.le];exact hFixK hv
      have h2:f^[p-j] (f^[i] u)∈f^[m] ''K:=⟨u,hu,by dsimp [m];rw [iterate_add_apply]⟩
      exact disjoint_left.1 (hDis₀ m hm hmp) h1 h2
    intro i hi j hj hne
    rcases lt_or_gt_of_ne hne with hij|hji
    · exact hOrd i j hij hj
    · exact (hOrd j i hji hi).symm
  let J:=fun i:ℕ=>if i=0 then p-1 else i-1
  have hJlt:∀i<p,J i<p:=by intro i hi;dsimp[J];split_ifs <;> omega
  have hJeq:∀i<p,f^[i] '' S=f^[J i] '' K:=by
    intro i hi
    by_cases hh:i=0
    · subst i
      simp only [J,if_true,iterate_zero,image_id]
      rw [show K=f '' S from rfl,image_image,show (fun x=>f^[p-1] (f x))=f^[p] by funext z;rw [←iterate_succ_apply,show (p-1).succ=p by omega],hRet]
    · simp only [J,if_neg hh]
      rw [show K=f '' S from rfl,image_image,show (fun x=>f^[i-1] (f x))=f^[i] by funext z;rw [←iterate_succ_apply,show (i-1).succ=i by omega]]
  intro i hi j hj hij
  have hne:J i≠J j:=by dsimp [J];split_ifs <;> omega
  rw [hJeq i hi,hJeq j hj]
  exact hDisAll _ (hJlt i hi) _ (hJlt j hj) hne


/-- Every point of the literal compact narrow primitive copy other
than its attaching root has a genuine globally disjoint phase return.
The root is treated subsequently by compact-continuity, not assumed
to have the same repelling portrait. -/
theorem actual_wake_primitive_narrow_copy_disjoint_returns {d p:ℕ}(hd:2≤d)(hp:2≤p)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a x r:ℂ}(ha:a∈multibrotSet d)(hx:ExactPeriodicPoint d a x p)
    (hRep:1 < ‖cycleMultiplier d a x p‖)
    {A B:ℝ}(hAB:A < B)(hB1:B < A+1)
    (hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a x)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A)
    (hBP:(phaseAngle B)^(d^p)=phaseAngle B)
    (hAM:∀j:ℕ,0 < j→(phaseAngle A)^(d^j)=phaseAngle A→p≤j)
    (hMin:∀j:ℕ,∀α β,α∈landingAngles d hd a (orbitPoint d a x j)→
      β∈landingAngles d hd a (orbitPoint d a x j)→α < β→β < α+1→B-A≤β-α)
    (hEx:∀j:ℕ,∀α∈landingAngles d hd a (orbitPoint d a x j),α∉Ioo A B)
    (hrA:PeriodicLanded E r (phaseAngle A))(hrB:PeriodicLanded E r (phaseAngle B))
    (haW:a∈Wake E A B r (parameterStrip E (1,(A+B)/2)))
    (hW:let G:=actualClosedParameterRay E A r∪actualClosedParameterRay E B r
      let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      U\parabolicReturnParameters d p⊆repellingColandingLocus d hd p (phaseAngle A) (phaseAngle B)):
    ∀c∈actualNarrowCopy hd E p A B r,c≠r→
      ∃ y:ℂ,ExactPeriodicPoint d c y p∧1 < ‖cycleMultiplier d c y p‖∧
      A∈landingAngles d hd c y∧B∈landingAngles d hd c y∧
      (∀j:ℕ,landingAngles d hd a (orbitPoint d a x j)=landingAngles d hd c (orbitPoint d c y j))∧
      ∃ R:MarkedReturnData d p c,
        y∈criticalIter d c ''littleFill R.L∧c∈criticalIter d c ''littleFill R.L∧
        (∀i<p,∀j<p,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L) ((criticalIter d c)^[j] ''littleFill R.L)):=by
  have hn:0 < p:=hx.1
  intro c hc hne
  obtain ⟨hcM,hcW,hOrb⟩:c∈multibrotSet d∧c∈Wake E A B r (parameterStrip E (1,(A+B)/2))∧
      (∀k:ℕ,criticalOrbit d c (p*k+1)∈closure (narrowPuzzle hd c p A B)):=⟨hc.1,hc.2.resolve_left hne⟩
  obtain ⟨y,hy,hyRep,hyA,hyB,hSame,hcS,hyEx,hyAvoid⟩:=
    actual_wake_primitive_characteristic_full hd E hE ha hx hRep hAB hB1 hA hB hAP hBP hAM hMin hEx
      hrA hrB haW hW hcM hcW
  have hFix:(criticalIter d c)^[p] y=y:=hy.periodic.2
  have hRepN:1 < ‖cycleMultiplier d c y p‖:=hyRep
  let t:=narrowSample hd c p A B
  let F:=(criticalIter d c)^[p]
  let W:=connectedComponentIn (F⁻¹' (sectorBelow hd c A B 1 y)) t
  have ht: F t∈sectorBelow hd c A B 1 y:=actual_narrow_sample_in_raw_source hd hcM hAB hB1 hyA hyB hAP
  have hCon:y∈closure W:=actual_narrow_sample_contacts_mark hd hcM hAB hB1 one_pos hyA hyB hAP (a:=t)
    (mem_connectedComponentIn ht)
  have hEq:narrowPuzzle hd c p A B=W:=actual_narrow_puzzle_eq_raw_component hd hcM hAB hB1 hyA hyB hAP
  have hRec(k:ℕ):F^[k] c∈closure W:=by
    have he:F^[k] c=criticalOrbit d c (p*k+1):=by
      change ((criticalIter d c)^[p])^[k] c=(criticalIter d c)^[p*k+1] 0
      rw [←iterate_mul,iterate_succ_apply,criticalIter_zero (by omega:d>0)]
    rw [he,←hEq]
    exact hOrb k
  obtain ⟨L,hLU,hLc,hLb,hLf,hSkip,h0,hyL,hcL,hC,hC',hSide,hFull,hRet,hSep,hPer⟩:=
    actual_marked_return_separated_phases hd hn hcM hAB hB1 one_pos hyA hyB hAP hAM hFix hRepN
      hcS hyEx hyAvoid hCon hRec
  let R:MarkedReturnData d p c:=⟨L,hLU,hLc,hLb,hLf,hSkip,h0⟩
  have hDis:=actual_primitive_marked_phases_disjoint hd hp hcM hy R hyA hyB hyAvoid hSide hSep
  exact ⟨y,hy,hyRep,hyA,hyB,hSame,R,hyL,hcL,hDis⟩

end GeneralMultibrot.ActualPrimitiveAllCopyReturns

/- For a true fixed dividing portrait with satellite value recurrence,
all nontrivial residues modulo its exact ray period occupy genuinely
different sectors from the critical sector. This is a finite literal
portrait argument, valid in every unicritical degree. -/
module
public import GeneralMultibrot.ActualCharacteristicValueRecurrence
public import GeneralMultibrot.ActualPrimitiveFirstKingdomCompact
public import GeneralMultibrot.ActualSatelliteTwoSidedChild
public import GeneralMultibrot.ActualNoncentralFirstKingdom
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualFixedCharacteristicSectorDiagram
open GeneralMultibrot.ActualCharacteristicValueRecurrence GeneralMultibrot.ActualSatelliteTwoSidedChild
open GeneralMultibrot.ActualPrimitiveFirstKingdomCompact GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRawSectorTarget
namespace GeneralMultibrot.ActualSatelliteModelResidue
set_option maxHeartbeats 2000000

theorem actual_satellite_nonmultiple_residue_outside_critical_sector {d q:ℕ}(hd:2≤d)(hq:2≤q)
    {c b:ℂ}(hc:c∈multibrotSet d)(hFix:criticalIter d c b=b)(hRep:1<‖cycleMultiplier d c b 1‖)
    {A B:ℝ}(hG:NextGap (landingAngles d hd c b) A B)(hB1:B<A+1)
    (hCrit:c∈gapSector hd c b A B)(hAP:(phaseAngle A)^(d^q)=phaseAngle A)
    (hAM:∀j:ℕ,0 < j → (phaseAngle A)^(d^j)=phaseAngle A → q≤j)
    (hOrb:∀j:ℕ,((criticalIter d c)^[q])^[j] c∈gapSector hd c b A B):
    ∃C D:ℝ,NextGap (landingAngles d hd c b) C D∧D<C+1∧0∈gapSector hd c b C D∧
      ∀j:ℕ,¬q∣j → criticalOrbit d c j∉gapSector hd c b C D:=by
  let f:=criticalIter d c
  let S:=gapSector hd c b A B
  obtain ⟨α,β,hC,hD,hαβ,hBig,hLen,hβ,hα,h0,hComp,hBij,hMap⟩:=actual_fixed_portrait_sector_diagram hd hc hFix hRep hG hB1 hCrit
  have hInd:∀ i < q,∃ X Y:ℝ,NextGap (landingAngles d hd c b) X Y∧Y<X+1∧
      phaseAngle X=(phaseAngle A)^(d^i)∧BijOn (f^[i]) S (gapSector hd c b X Y):=by
    intro i hi
    induction i with
    | zero=>exact ⟨A,B,hG,hB1,by simp,by simpa only [iterate_zero] using bijOn_id S⟩
    | succ i ih=>
      obtain ⟨X,Y,hXY,hY1,hX,hBij'⟩:=ih (by omega)
      have hXne:phaseAngle X≠phaseAngle β:=by
        intro he
        have hP:(phaseAngle A)^(d^(i+1))=phaseAngle A:=by rw [pow_succ,pow_mul,←hX,he,hβ]
        exact (not_le_of_gt hi) (hAM (i+1) (by omega) hP)
      obtain ⟨_,P,Q,hPQ,hQ1,_,hP,_,_,hStep⟩:=hMap X Y hXY hY1 hXne
      have hPhase:phaseAngle P=(phaseAngle A)^(d^(i+1)):=by rw [pow_succ,pow_mul,←hX,hP]
      exact ⟨P,Q,hPQ,hQ1,hPhase,(show f^[i+1]=f ∘ f^[i] by rw [iterate_succ']).symm ▸ (hStep.comp hBij')⟩
  refine ⟨β,α+1,hC,by linarith,h0,?_⟩
  intro j hj hJ
  let r:=j%q
  let k:=j/q
  have hr0:0<r:=Nat.pos_of_ne_zero (fun he=>hj (Nat.dvd_of_mod_eq_zero he))
  have hrq:r<q:=Nat.mod_lt _ (by omega)
  have hjEq:j=q*k+r:=by dsimp[k,r];simpa only [add_comm] using (Nat.mod_add_div j q).symm
  obtain ⟨X,Y,hXY,hY1,hX,hIter⟩:=hInd (r-1) (by omega)
  have hXne:phaseAngle β≠phaseAngle X:=by
    intro he
    have hP:(phaseAngle A)^(d^r)=phaseAngle A:=by
      rw [show r=(r-1)+1 by omega,pow_succ,pow_mul,←hX,←he,hβ]
    exact (not_le_of_gt hrq) (hAM r hr0 hP)
  have hOpp:=other_adjacent_gap_in_opposite_side hd hc hC (by linarith:α+1<β+1) hXY hY1 hXne
  have hOrbK:f^[r-1] ((f^[q])^[k] c)∈gapSector hd c b X Y:=hIter.mapsTo (hOrb k)
  have he:f^[r-1] ((f^[q])^[k] c)=criticalOrbit d c j:=by
    change f^[r-1] ((f^[q])^[k] c)=f^[j] 0
    rw [←iterate_mul,←iterate_add_apply]
    have h0c:f 0=c:=PolynomialCovering.criticalIter_zero (by omega:0<d) c
    rw [←h0c,←iterate_succ_apply,show (r-1+q*k).succ=j by omega]
  rw [he] at hOrbK
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,β)) (𝓝[>]0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hC.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,α+1)) (𝓝[>]0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hC.2.1
  have hDis:Disjoint (gapSector hd c b β (α+1))
      (connectedComponentIn (actualClosedRay hd c β b∪actualClosedRay hd c (α+1) b)ᶜ (physicalStrip hd c (1,((α+1)+β+1)/2))):=
    (dynamical_ray_pair_two_components hd hc hC.2.2.1 (by linarith) hAL hBL).2.2.1
  exact disjoint_left.1 hDis hJ (hOpp hOrbK)

/-- In particular the full depth-zero physical portrait excludes every
nonmultiple of q from the critical central component. -/
theorem actual_satellite_nonmultiple_residue_outside_central_piece {d q:ℕ}(hd:2≤d)(hq:2≤q)
    {c b:ℂ}(hc:c∈multibrotSet d)(hFix:criticalIter d c b=b)(hRep:1<‖cycleMultiplier d c b 1‖)
    {A B:ℝ}(hG:NextGap (landingAngles d hd c b) A B)(hB1:B<A+1)
    (hCrit:c∈gapSector hd c b A B)(hAP:(phaseAngle A)^(d^q)=phaseAngle A)
    (hAM:∀j:ℕ,0 < j → (phaseAngle A)^(d^j)=phaseAngle A → q≤j)
    (hOrb:∀j:ℕ,((criticalIter d c)^[q])^[j] c∈gapSector hd c b A B){R:ℝ}(hR:0<R):
    ∀j:ℕ,¬q∣j → criticalOrbit d c j∉centralPiece hd c b R 0:=by
  obtain ⟨C,D,hG',hD,h0,hEx⟩:=actual_satellite_nonmultiple_residue_outside_critical_sector hd hq hc hFix hRep hG hB1 hCrit hAP hAM hOrb
  have hΘ0:pulledPhases d 0 (actualLandedPhases d hd c b)=actualLandedPhases d hd c b:=by
    ext u;simp only [pulledPhases,mem_setOf_eq,pow_zero,pow_one]
    exact ⟨fun h=>h.2,fun h=>⟨h.1,h⟩⟩
  have hCentral:centralPiece hd c b R 0=sectorBelow hd c C D R b:=by
    rw [centralPiece,hΘ0,pow_zero,div_one]
    exact actual_central_depth_zero_eq_critical_gap hd hc hR hG' hD h0
  intro j hj hJ
  rw [hCentral] at hJ
  exact hEx j hj hJ.1

end GeneralMultibrot.ActualSatelliteModelResidue

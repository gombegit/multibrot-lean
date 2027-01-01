/- One genuine normalized parent chart and one true relative
child level, shared by ALL physical old residues. The old
state contact is normalized to the fixed beta of angle zero.
The new divider is the distinct relative fixed alpha. All
source actual Mark contexts use this same J and model, rather
than unrelated choices of phase labels. -/
module
public import GeneralMultibrot.ActualDLFullNormalizedParentChart
public import GeneralMultibrot.ActualDLContextFromChildLevel
public import GeneralMultibrot.ActualDLReferenceContextAnchor
public import GeneralMultibrot.ActualDLPhysicalFatComponents
@[expose] public section
open Set Function Filter Topology Complex Bornology
open GeneralMultibrot
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLStateHostMaterial
open GeneralMultibrot.ActualDLFullNormalizedParentChart GeneralMultibrot.ActualDLContextFromChildLevel
open GeneralMultibrot.ActualDLRelativeModelLevel GeneralMultibrot.ActualDLStageGeometry
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRawStripNesting GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualOrbitPortraitUnlink
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2800000

theorem actual_H4_common_state_contexts {d p q:ℕ}(hd:2 ≤ d)(hp:0<p)(hq:2≤q)
    {c y:ℂ}(hc:c∈RepellingInfinite d)
    (O:MarkedReturnData d p c)(M:MarkedReturnData d (p*q) c)
    (hSub:littleFill M.L⊆littleFill O.L)
    {H:ℝ}(hH:0<H){X:Set ℂ}(St:CellSystem hd c H O.L X)
    {A B:ℝ}(G:Level (n:=p*q) hd c y A B (criticalIter d c ''littleFill M.L))
    (hy:ExactPeriodicPoint d c y p)(hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p*q≤k):
    ∃a:ℂ,∃P:MarkedReturnData d p c,∃J:ℂ≃ₜℂ,∃β α:ℂ,
      ∃L:LittleReturn d a q,∃C D:ℝ,∃N:Level (n:=q) hd a α C D (criticalIter d a ''littleFill L),
      ∃Cs:Fin p→Context d p q hd c a,
      a∈RepellingInfinite d ∧ littleFill P.L=littleFill O.L ∧
      J 0=0 ∧ (∀z∈P.L.U,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))∧
      J ''littleFill P.L=filledJuliaSet d a ∧
      β=J ((criticalIter d c)^[p-1] St.y)∧α=J ((criticalIter d c)^[p-1] y)∧
      (0:ℝ)∈landingAngles d hd a β∧criticalIter d a β=β∧β≠α∧
      L.U=connectedComponentIn (((criticalIter d a)^[q]) ⁻¹' L.V) 0∧
      IsPreconnected L.V∧IsBounded L.V∧IsPreconnected L.Vᶜ∧
      (∀z∈L.U,∀k:ℕ,0<k→k<q→(criticalIter d a)^[k] z≠0)∧(0:ℂ)∈littleFill L∧
      littleFill L=J ''littleFill M.L∧
      (phaseAngle C)^(d^q)=phaseAngle C∧(∀k:ℕ,0<k→(phaseAngle C)^(d^k)=phaseAngle C→q≤k)∧
      (∀i:Fin p,(Cs i).P=P∧(Cs i).J=J∧(Cs i).b=(criticalIter d c)^[p-1] y∧(Cs i).i=i∧
        (Cs i).K=(criticalIter d c)^[i.val+1] ''littleFill O.L∧
        (Cs i).H.symm β=(criticalIter d c)^[i.val] St.y):=by
  classical
  let f:=criticalIter d c
  let β₀:=f^[p-1] St.y
  let i₀:Fin p:=⟨p-1,by omega⟩
  have hβK:β₀∈littleFill O.L:=by
    have hmem:β₀∈X∩(f^[i₀.val+1] ''littleFill O.L):=(St.contact i₀).symm ▸ mem_singleton _
    have he:f^[i₀.val+1] ''littleFill O.L=littleFill O.L:=by
      rw [show i₀.val+1=p by dsimp [i₀];omega]
      exact actual_return_image_little_fill hd O.L O.component O.connected O.bounded O.zero
    exact he ▸ hmem.2
  let A₀:ℝ:=(d:ℝ)^(p-1)*St.A
  have hA₀:A₀∈landingAngles d hd c β₀:=actual_ray_shift_lands hd hc.1 St.gap.1
  have hA₀P:(phaseAngle A₀)^(d^p)=phaseAngle A₀:=by
    change (phaseAngle ((d:ℝ)^(p-1)*St.A))^(d^p)=phaseAngle ((d:ℝ)^(p-1)*St.A)
    rw [show (d:ℝ)^(p-1)=((d^(p-1):ℕ):ℝ) by simp,phaseAngle_pow,←pow_mul,Nat.mul_comm, pow_mul,St.phaseFixed]
  obtain ⟨P,a,J,slope,hP,ha,hJ0,hConj,hImg,hSlopeNe,hSlope,hβ0,hβ⟩:=actual_full_beta_normalized_parent_chart hd hp hc O hβK hA₀ hA₀P
  let β:=J β₀
  let α:=J (f^[p-1] y)
  have hαβ:β≠α:=by
    intro he
    have hw:β₀=f^[p-1] y:=J.injective he
    have hOldF:f β₀=St.y:=by
      change f (f^[p-1] St.y)=St.y
      rw [←iterate_succ_apply' f (p-1) St.y,show (p-1).succ=p by omega]
      exact St.returnFix
    have hNewF:f (f^[p-1] y)=y:=by
      rw [←iterate_succ_apply' f (p-1) y,show (p-1).succ=p by omega]
      exact hy.periodic.2
    have he':St.y=y:=hOldF.symm.trans ((congrArg f hw).trans hNewF)
    have hPer:(Function.minimalPeriod f St.y)=(Function.minimalPeriod f y):=congrArg (Function.minimalPeriod f) he'
    have hOld:Function.minimalPeriod f St.y=St.oldPeriod:=St.per.2
    have hNew:Function.minimalPeriod f y=p:=hy.2
    exact (Nat.ne_of_lt St.smaller) (hOld.symm.trans (hPer.trans hNew))
  have hSubP:littleFill M.L⊆littleFill P.L:=hP.symm ▸ hSub
  obtain ⟨C,D,L,hU,hVc,hVb,hVf,hSkip,h0,hChild,⟨N⟩,hCP,hCM,_⟩:=
    actual_relative_model_level hd hp hq hc ha P M hSubP J hJ0 hConj hImg G hy hAP hAM
  have hCs(i:Fin p):∃C:Context d p q hd c a,C.P=P∧C.J=J∧C.b=f^[p-1] y∧C.i=i:=
    actual_physical_mark_context_from_child_level hd hp hq hc ha P M hSubP J hJ0 hConj hImg G hy hAP hAM hSlopeNe hSlope i
  choose Cs hCs using hCs
  refine ⟨a,P,J,β,α,L,C,D,N,Cs,ha,hP,hJ0,hConj,hImg,rfl,rfl,hβ0,hβ,hαβ,hU,hVc,hVb,hVf,hSkip,h0,hChild,hCP,hCM,?_⟩
  intro i
  obtain ⟨hPi,hJi,hbi,hIi⟩:=hCs i
  have hFill:littleFill (Cs i).P.L=littleFill O.L:=by rw [hPi,hP]
  obtain ⟨hK,hαK,hEq,hβEq,hHost⟩:=actual_H4_context_state_anchor St (Cs i) hFill hIi hJi hc hH
  exact ⟨hPi,hJi,hbi,hIi,hK,hβEq⟩

end GeneralMultibrot.ActualDLRealAttachment

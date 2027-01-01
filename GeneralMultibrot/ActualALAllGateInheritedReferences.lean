/- Actual complete gate family: start with a genuine
rank-zero phase-one reference and same-class avoiding
geometric vertical. Its whole reference lies in the
characteristic old sector; all actual critical values are
retained in the complete new periodic flower union.
For each real old host gate choose the true prescribed
partial inverse and transport the SAME reference packet
through the actual one-step AL splice. The final reference
has the precise physical gate angle and is cut-free;
the geometric vertical has the same proper endpoints
up to its true lower marked side. Recovered source
awaiting fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALPrescribedGateInduction
public import GeneralMultibrot.ActualALStatePartialGateLift
public import GeneralMultibrot.ActualFilledFineObstacles
public import GeneralMultibrot.ActualOldCriticalGate

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualALStageFineSetup GeneralMultibrot.ActualALStageRegistry
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualGlobalGateCount
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualALStatePartialGateLift
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualPartialGateInterval
open GeneralMultibrot.ActualFilledFineObstacles GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalBoettcher
noncomputable section
open GeneralMultibrot.ActualDynamicalRayOrder (norm_phaseAngle phaseAngle)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.PolynomialCovering (criticalIter_zero criticalValueSet)
open GeneralMultibrot.RepellingLandingMotion (RepellingInfinite)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4200000

theorem actual_AL_zero_reference_characteristic {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    {c:ℂ}(hc:c∈RepellingInfinite d){H:ℝ}(hH:0<H){X:Set ℂ}
    (Lold:LittleReturn d c p)(L:LittleReturn d c (p*q))(O:ReturnGeom Lold)
    (St:CellSystem hd c H Lold X)(hSub:littleFill L⊆littleFill Lold)
    {a:ℂ}{i₀:Fin p}(K:StageStep hd c H L a i₀)
    (A:MarkedSystem {z|greenPotential d c z<H/(d:ℝ)} (fineIslands K))
    (B:MarkedSystem {z|greenPotential d c z<H} (actualFlower L))
    (G:StagePhysicalRegistry K A B){Bad:Set ℂ}{κ:Type*}{δ:κ→C(I,ℂ)}
    (P:PrescribedGatePair K A B G X Bad δ 1):
    ∃θ∈Ioo St.A St.B,∃γ:Path P.x (physicalStrip hd c (H,θ)),
      (∀t:I,γ t=P.ref t)∧P.x∈sectorBelow hd c St.A St.B H St.y∧
      (∀t∈Ioo (0:I) 1,γ t∈sectorBelow hd c St.A St.B H St.y):=by
  have hp:0<p:=by have h:=St.smaller;have h':=St.per.1;omega
  let i:Fin p:=⟨0,hp⟩
  have hY:St.y∈X∩((criticalIter d c)^[i.val+1] '' littleFill Lold):=by rw [St.contact i];simp [i]
  have hYcut:St.y∈oldCuts d hd c X:=mem_iUnion₂.2 ⟨St.y,hY.1,star_center_mem ⟨phaseAngle St.A,norm_phaseAngle _,St.gap.1⟩⟩
  have hxNe:P.x≠St.y:=fun he=>P.cutFree 0 (by rw [P.ref.source,he];exact hYcut)
  have hcK:c∈(criticalIter d c)^[i.val+1] '' littleFill Lold:=by
    refine ⟨0,O.zero,?_⟩
    simp [i,criticalIter_zero (by omega:d>0)]
  have hReserve:(St.marks i).x (St.reserved i)=St.y:=by simpa [i] using St.reserve i
  have hValue:((criticalIter d c)^[i.val+1] '' littleFill Lold) \ {St.y}⊆inside hd c St.y St.A St.B:=
    (global_value_raw_sector_general hd hc St.per St.gap St.gapWidth St.valueIn (St.marks i) hReserve hcK).2
  have hx:P.x∈inside hd c St.y St.A St.B:=hValue ⟨by
    change P.x∈(criticalIter d c)^[1] ''littleFill Lold
    exact image_mono hSub P.petal,hxNe⟩
  have hCut:cut hd c St.y St.A St.B⊆oldCuts d hd c X:=by
    intro w hw
    apply mem_iUnion₂.2
    refine ⟨St.y,hY.1,?_⟩
    exact hw.elim (fun h=>ray_sub_star hd St.gap.1 h) (fun h=>ray_sub_star hd St.gap.2.1 h)
  have hRange:range P.ref⊆(cut hd c St.y St.A St.B)ᶜ:=by
    rintro _ ⟨t,rfl⟩ he
    exact P.cutFree t (hCut he)
  have hIn:range P.ref⊆inside hd c St.y St.A St.B:=by
    have h:range P.ref⊆connectedComponentIn (cut hd c St.y St.A St.B)ᶜ P.x:=
      (isPreconnected_range P.ref.continuous).subset_connectedComponentIn ⟨0,P.ref.source⟩ hRange
    rwa [←connectedComponentIn_eq hx] at h
  obtain ⟨⟨u,θ⟩,hu,huG,huz⟩:=physicalStrip_onto hd hc.1 (P.cap.symm ▸ hH)
  have hU:u=H:=huG.trans P.cap
  subst u
  obtain ⟨m,hm⟩:=actual_inside_positive_angle_normalization hd hc.1 St.gap.2.2.1 St.gapWidth
    St.gap.1 St.gap.2.1 hH (huz.symm ▸ hIn ⟨1,P.ref.target⟩)
  let θ₀:=θ-(m:ℝ)
  have hθ₀:θ₀∈Ioo St.A St.B:=⟨by dsimp[θ₀];linarith[hm.1],by dsimp[θ₀];linarith[hm.2]⟩
  have hAngle:physicalStrip hd c (H,θ₀)=P.z:=by
    rw [←huz]
    apply (physicalStrip_fibers hd hc.1 hH hH).2
    exact ⟨rfl,m,by dsimp[θ₀];ring⟩
  let γ:Path P.x (physicalStrip hd c (H,θ₀)):=P.ref.cast rfl hAngle
  have hxG:greenPotential d c P.x=0:=greenPotential_zero_of_mem_filled hd (K.oldGlobal P.i P.coarse)
  refine ⟨θ₀,hθ₀,γ,fun _=>rfl,⟨hx,by change greenPotential d c P.x < H;rw [hxG];exact hH⟩,?_⟩
  intro t ht
  have hzY:P.ref t∈stageY L H:=by rw [P.refPhys t ht];exact (B.S.af (some P.i)).maps (P.α.interior t ht)
  exact ⟨hIn (mem_range_self t),hzY.1⟩

theorem actual_AL_stage_all_gate_references {d p q:ℕ}(hd:2≤d)(hq:2≤q)(hp:3≤p)
    {c a y:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p)
    {H:ℝ}(hH:0<H){X:Set ℂ}(Lold:LittleReturn d c p)(L:LittleReturn d c (p*q))
    (Lc:LittleReturn d a q)(O:ReturnGeom Lold)(R:ReturnGeom L)(S:CellSystem hd c H Lold X)
    (hSub:littleFill L⊆littleFill Lold)(hyK:y∈littleFill L)
    {J:ℂ→ℂ}{V₀:Set ℂ}(T:HybridGeom (a:=a) Lold J V₀)(hChildImg:J '' littleFill L=littleFill Lc)
    {u v:ℝ}(hu:u∈landingAngles d hd c y)(hv:v∈landingAngles d hd c y)(hNe:phaseAngle u≠phaseAngle v)
    (huP:(phaseAngle u)^(d^(p*q))=phaseAngle u)
    (huM:∀k:ℕ,0<k→(phaseAngle u)^(d^k)=phaseAngle u→p*q≤k)
    {b:ℂ}{i₀:Fin p}(St:StageStep hd c H L b i₀)
    (A:MarkedSystem {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St))
    (B:MarkedSystem {z|greenPotential d c z<H} (actualFlower L))
    (G:StagePhysicalRegistry St A B){Bad:Set ℂ}{κ:Type*}{δ:κ→C(I,ℂ)}
    (hStep:PrescribedStep (St:=St) (A:=A) (B:=B) (G:=G) (X:=X) (Bad:=Bad) (δ:=δ))
    (P:PrescribedGatePair St A B G X Bad δ 1)
    (i:Fin p)(g:↥(gatePairs hd c X (cell d hd c X H (S.sample i)) H)):
    ∃θ∈Ioo g.1.1 g.1.2,∃Q:PrescribedGatePair St A B G X Bad δ (p*q-(p-i.val)+1),
      Q.i=i∧Q.z=physicalStrip hd c (H,θ):=by
  obtain ⟨θ,hθ,γ,hγEq,hγ0,hγ⟩:=actual_AL_zero_reference_characteristic hd hq hc hH Lold L O S hSub St A B G P
  have hCV:∀t:ℕ,criticalValueSet d c t⊆stagePeriodic L:=by
    intro t z hz
    have h:=critical_values_in_actual_child_cycle (Nat.mul_pos (by omega:0<p) (by omega:0<q)) L R.zero t hz
    obtain ⟨j,hj,w,hw,rfl⟩:=mem_littleCycle.mp h
    obtain ⟨k,hk⟩:=actual_AL_periodic_petal_in_coarse hd (by omega:0<p) (by omega:0<q) hj L R
    exact mem_iUnion.2 ⟨k,hk (mem_image_of_mem _ hw)⟩
  have hAvoid:∀t:I,0<t→γ t∉criticalValueSet d c (p-i.val):=by
    intro t ht he
    have hP':P.ref t∈stagePeriodic L:=hγEq t ▸ hCV _ he
    by_cases h:t=1
    · subst t
      obtain ⟨j,hj⟩:=mem_iUnion.mp hP'
      rw [P.ref.target] at hj
      exact hH.ne' (P.cap.symm.trans (greenPotential_zero_of_mem_filled hd (St.oldGlobal j hj)))
    · have ht':t∈Ioo (0:I) 1:=⟨ht,lt_of_le_of_ne t.2.2 h⟩
      rw [P.refPhys t ht'] at hP'
      exact ((B.S.af (some P.i)).maps (P.α.interior t ht')).2 hP'
  obtain ⟨θ',hθ',x,β,hβ,hPet,hW,hCell,hI⟩:=actual_state_periodic_partial_gate_access hd hq hc hy hH Lold L Lc O R S
    hSub hyK T hChildImg hu hv hNe huP huM i g hθ γ (by simpa only [iterate_one] using P.petal)
    hγ0 hγ hAvoid
  let m:=p-i.val
  have hm:0<m:=by dsimp[m];have h:=i.isLt;omega
  have hm':m≤p*q:=(Nat.sub_le p _).trans (by simpa using Nat.mul_le_mul_left p (show 1≤q by omega))
  have hMap:∀t:I,(criticalIter d c)^[m] (β t)=P.ref t:=fun t=>(hβ t).trans (hγEq t)
  obtain ⟨Q,hQx,hQz⟩:=actual_AL_prescribed_full_gate_packet hc.1 hH R hStep hm hm' θ' hPet P β hMap
  have hN:p*q-(p-i.val)+1=(q-1)*p+i.val+1:=by
    rw [Nat.sub_mul,Nat.one_mul]
    have hpq:p≤p*q:=by simpa using Nat.mul_le_mul_left p (show 1≤q by omega)
    rw [Nat.mul_comm q p]
    have hi:=i.isLt
    omega
  have hK:Q.x∈actualFlower L i:=mem_iUnion.2 ⟨⟨q-1,by omega⟩,by rw [←hN];exact Q.petal⟩
  have hI':Q.i=i:=by
    by_contra he
    exact disjoint_left.1 (St.oldHoles.disj _ _ he) Q.coarse hK
  exact ⟨θ',hθ',Q,hI',hQz⟩

end GeneralMultibrot.ActualALMeasuredSelection

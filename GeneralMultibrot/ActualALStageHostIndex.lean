/- The true coarse periodic host in the one-step fine palette is
the unique actual identity rotation, or the whole critical inverse
component at the wrap. Literal trace and mark correspondence, with
both actual occupied sides of each coarse cusp. Reconstructed source
pending fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALStageContactGeometry
public import GeneralMultibrot.ActualALRelativeFlowerPairMaterial
public import GeneralMultibrot.ActualPeriodicAnchorRotate
public import GeneralMultibrot.CanonicalActualPairedCutConstruction
public import GeneralMultibrot.CanonicalActualPaddedSideMarks

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualALPhaseAFinePhysicalHoles
open GeneralMultibrot.ActualALOneStepPhysicalHoles GeneralMultibrot.ActualALStageFineSetup
open GeneralMultibrot.ActualALStageRegistry GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.ActualALRelativeFlowerPairMaterial GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualSortedDeckIndex GeneralMultibrot.CanonicalActualPaddedSideMarks
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualDynamicalBoettcher
noncomputable section
open GeneralMultibrot.ActualDynamicalSectorSeparation (actualClosedRay)
open GeneralMultibrot.PrimitiveHullInversion (stripExp stripExp_norm)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2700000

theorem actual_two_occupied_marks_count {d:ℕ}(hd:2≤d){c p:ℂ}(hc:c∈multibrotSet d)
    {K M:Set ℂ}{φ θ P:ℂ→ℂ}{h:ℝ}
    (E:ExteriorPair K φ θ)(R:ReflectedOrdinaryEnd θ P h)(hK:IsCompact K)
    (hKF:K⊆filledJuliaSet d c)(hp:p∈K)(hpM:p∈M)
    {a b:ℝ}(hab:a<b)(hb1:b<a+1)
    (ha:Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>] 0) (𝓝 p))
    (hb:Tendsto (fun t=>physicalStrip hd c (t,b)) (𝓝[>] 0) (𝓝 p))
    (hL:(K∩connectedComponentIn (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ
      (physicalStrip hd c (1,(a+b)/2))).Nonempty)
    (hR:(K∩connectedComponentIn (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ
      (physicalStrip hd c (1,(b+a+1)/2))).Nonempty)
    (num:ℕ)(r:ℕ→ℝ)
    (hMarks:∀x,x∈actualRealRayMarks hd c M R↔∃j:Fin num,∃n:ℤ,x=r j+n):
    2≤num:=by
  obtain ⟨C,hCa,hCb,hCp⟩:=actual_make_paired_cut hd hc hab hb1 ha hb E hK hKF hp hL hR
  obtain ⟨x,hx⟩:=R.axisPhase_onto_sphere C.qAN
  obtain ⟨y,hy⟩:=R.axisPhase_onto_sphere C.qBN
  have hp':C.p∈M:=hCp.symm ▸ hpM
  have hxM:x∈actualRealRayMarks hd c M R:=by
    refine ⟨stripExp (0,C.A),C.p,by rw [stripExp_norm];simp,hp',?_,?_⟩
    · simpa only [physicalStrip_as_ray] using C.landA
    · exact hx.symm ▸ actual_pair_arm_ordinary_limit hd C.limitA
  have hyM:y∈actualRealRayMarks hd c M R:=by
    refine ⟨stripExp (0,C.B),C.p,by rw [stripExp_norm];simp,hp',?_,?_⟩
    · simpa only [physicalStrip_as_ray] using C.landB
    · exact hy.symm ▸ actual_pair_arm_ordinary_limit hd C.limitB
  obtain ⟨i,n,hi⟩:=(hMarks x).1 hxM
  obtain ⟨j,m,hj⟩:=(hMarks y).1 hyM
  by_contra! hNum
  have hEq:i=j:=Fin.ext (by have:=i.isLt;have:=j.isLt;omega)
  apply C.qAB
  rw [←hx,←hy,hi,hj,hEq,R.axisPhase_period,R.axisPhase_period]

theorem actual_AL_active_side_short {ι:Type*}{b:ℕ}(num:ι→ℕ)(r:ι→ℕ→ℝ)
    (hr:∀e j,j<num e → r e j<r e (j+1))(hper:∀e,r e (num e)=r e 0+1)
    {e:ι}(hN:2≤num e)(v:Fin b)(n:ℤ)
    (hv:paddedLo num r e v<paddedHi num r e v):
    paddedHi num r e v+n<paddedLo num r e v+n+1:=by
  have hV: v.val<num e:=(actual_active_padded_side num r hr).1 hv
  have hLo(k:ℕ)(hk:k≤num e):r e 0≤r e k:=by
    by_cases he:k=0
    · simp [he]
    · exact (actual_sorted_mark_strict (r e) (hr e) hk (Nat.pos_of_ne_zero he)).le
  have hHi(k:ℕ)(hk:k≤num e):r e k≤r e 0+1:=by
    rw [←hper]
    rcases lt_or_eq_of_le hk with h|h
    · exact (actual_sorted_mark_strict (r e) (hr e) le_rfl h).le
    · rw [h]
  rw [paddedLo,paddedHi,if_pos hV,if_pos hV]
  by_cases hv₀:v.val=0
  · rw [hv₀]
    have hh:r e 1<r e 0+1:=by rw [←hper];exact actual_sorted_mark_strict (r e) (hr e) le_rfl (by omega)
    linarith
  · have h₁:r e 0<r e v.val:=actual_sorted_mark_strict (r e) (hr e) hV.le (Nat.pos_of_ne_zero hv₀)
    linarith [hHi (v.val+1) (by omega)]

variable {d p q:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{L:LittleReturn d c (p*q)}
    {a:ℂ}{i₀:Fin p}(St:StageStep hd c H L a i₀)

/-- Exact index of the actual periodic source flower in the
one-step complete fine physical palette. -/
def actualPeriodicHostIndex(j:Fin p):Fin (1+d*(p-1)):=
  if hj:j=i₀ then St.enum.symm none
  else St.enum.symm (some (⟨j,hj⟩,⟨1,one_pow d⟩))

theorem actual_periodic_host_phase(j:Fin p):
    finePhase St (actualPeriodicHostIndex St j)=finRotate p j:=by
  by_cases he:j=i₀
  · subst j
    rw [actualPeriodicHostIndex, dif_pos rfl]
    exact congrArg (fineTarget (d:=d) (finRotate p) i₀) (St.enum.apply_symm_apply none)
  · rw [actualPeriodicHostIndex, dif_neg he]
    exact congrArg (fineTarget (d:=d) (finRotate p) i₀)
      (St.enum.apply_symm_apply (some (⟨j,he⟩,⟨1,one_pow d⟩)))

theorem actual_noncritical_periodic_host_actual_eq(j:Fin p)(hj:j≠i₀):
    fineIslands St (actualPeriodicHostIndex St j)=actualFlower L j:=by
  rw [actualPeriodicHostIndex, dif_neg hj]
  have h : fineIslands St (St.enum.symm (some (⟨j,hj⟩,⟨1,one_pow d⟩))) =
      ActualPeriodicFanIncidence.rotate 1 (actualFlower L j) :=
    congrArg (fineHole (d:=d) (c:=c) (actualFlower L) (finRotate p) i₀)
      (St.enum.apply_symm_apply (some (⟨j,hj⟩,⟨1,one_pow d⟩)))
  rw [h]
  simp [ActualPeriodicFanIncidence.rotate]

theorem actual_critical_periodic_host_index:
    actualPeriodicHostIndex St i₀=St.enum.symm none:=by simp [actualPeriodicHostIndex]

theorem actual_periodic_host_index_injective:Injective (actualPeriodicHostIndex St):=by
  intro i j he
  exact (finRotate p).injective ((actual_periodic_host_phase St i).symm.trans
    ((congrArg (finePhase St) he).trans (actual_periodic_host_phase St j)))

theorem actual_periodic_host_marks_sub (ha:ExactPeriodicPoint d c a p)(j:Fin p)
    (hSub:actualFlower L j⊆fineIslands St (actualPeriodicHostIndex St j)):
    coarseMarkSet St j⊆fineMarkSet St (actualPeriodicHostIndex St j):=by
  rintro _ rfl
  refine ⟨hSub (St.oldMark j),?_⟩
  change criticalIter d c ((criticalIter d c)^[j.val] a)=(criticalIter d c)^[(finePhase St (actualPeriodicHostIndex St j)).val] a
  rw [actual_periodic_host_phase]
  simpa only [iterate_one] using actual_periodic_anchor_rotate ha.1 ha.periodic.2 1 j

end GeneralMultibrot.ActualALMeasuredSelection

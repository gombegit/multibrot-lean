/- An original dictionary of one antecedent per model phase
may choose different representatives at different depths.
The genuine finite ORIGINAL comparison grid must therefore
also contain ALL actual accumulated old phases, not just
the representatives selected by the final model dictionary.
The older literal cell graphs are then preserved by the
same Q even if antecedent selections differ. -/
module
public import GeneralMultibrot.ActualB13OriginalGridWithFullRawCuts
public import GeneralMultibrot.ActualB13OriginalOldOrbitAccumulation
public import GeneralMultibrot.ActualB13TrueFiniteRelativePuzzleTransfer
@[expose] public section
noncomputable section
open Set Topology Filter Function Complex
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualDividingPeriodicPhases GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualAKLSMarkedRayLift GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2000000

theorem actual_accumulated_physical_marks_mono (X₀:Set ℂ)(X:ℕ→Set ℂ):
    Monotone (accumulatedPhysicalMarks X₀ X):=by
  apply monotone_nat_of_le_succ
  intro n
  exact subset_union_left

theorem actual_original_phase_set_mono {d:ℕ}(hd:2≤d)(c:ℂ):
    Monotone (originalPhaseSet hd c):=by
  intro X Y hXY
  rintro v ⟨⟨u,w⟩,h,rfl⟩
  exact ⟨(u,w),⟨h.1,hXY h.2.1,h.2.2⟩,rfl⟩

theorem actual_original_all_old_phases_dividing {d Q:ℕ}(hd:2≤d)(hQ:0<Q)
    {a:ℂ}{X:Set ℂ}(hEnv:originalPhaseSet hd a X⊆eventualPhaseSet d 0 Q)
    (hTwo:∀x∈X,(actualLandedPhases d hd a x).Nontrivial):
    (originalPhaseSet hd a X).Finite∧originalPhaseSet hd a X⊆dividingPhases d hd a Q:=by
  refine ⟨(eventualPhaseSet_finite hd hQ).subset hEnv,?_⟩
  rintro v ⟨⟨u,x⟩,h,rfl⟩
  exact ⟨hEnv (mem_image_of_mem Prod.fst h),x,⟨h.1,h.2.2⟩,hTwo x h.2.1⟩

def OriginalAllGridIndex {d N:ℕ}{hd:2≤d}{a:ℂ}{K:LittleReturn d a N}
    {ι:Type}(B:ι→OriginalRawRankBand hd a K)(M:ℕ)(X:Set ℂ):Type:=
  Sum (OriginalFullGridIndex B M) (originalPhaseSet hd a X)

structure OriginalAllGrid {d N:ℕ}{hd:2≤d}{a:ℂ}{K:LittleReturn d a N}
    {ι:Type}{B:ι→OriginalRawRankBand hd a K}{S:OriginalForwardRankSeed hd a K}{M:ℕ}
    {G:OriginalGridRegistry B S M}(L:OriginalFullGrid B S M G)(X:Set ℂ) where
  u:OriginalAllGridIndex B M X→ℂ
  m:OriginalAllGridIndex B M X→ℕ
  q:OriginalAllGridIndex B M X→ℕ
  hq:∀i,0<q i
  grid:∀i,u i∈pulledPhases d (m i) (dividingPhases d hd a (q i))
  rank:∀i,u (Sum.inl i)=L.u i
  old:∀i:originalPhaseSet hd a X,u (Sum.inr i)=i.val

theorem actual_original_grid_with_all_old_phases {d N Q:ℕ}(hd:2≤d)(hQ:0<Q)
    {a:ℂ}{K:LittleReturn d a N}{ι:Type}
    {B:ι→OriginalRawRankBand hd a K}{S:OriginalForwardRankSeed hd a K}
    {M:ℕ}[Finite (OriginalFullGridIndex B M)]{G:OriginalGridRegistry B S M}
    (L:OriginalFullGrid B S M G)(X:Set ℂ)
    (hEnv:originalPhaseSet hd a X⊆eventualPhaseSet d 0 Q)
    (hTwo:∀x∈X,(actualLandedPhases d hd a x).Nontrivial):
    Finite (OriginalAllGridIndex B M X)∧Nonempty (OriginalAllGrid L X):=by
  obtain ⟨hFin,hGrid⟩:=actual_original_all_old_phases_dividing hd hQ hEnv hTwo
  letI:Finite (originalPhaseSet hd a X):=hFin
  have hFinite:Finite (OriginalAllGridIndex B M X):=by unfold OriginalAllGridIndex;infer_instance
  let u:OriginalAllGridIndex B M X→ℂ:=Sum.elim L.u Subtype.val
  let m:OriginalAllGridIndex B M X→ℕ:=Sum.elim L.m (fun _=>0)
  let q:OriginalAllGridIndex B M X→ℕ:=Sum.elim L.q (fun _=>Q)
  have h(i:OriginalAllGridIndex B M X):0<q i∧u i∈pulledPhases d (m i) (dividingPhases d hd a (q i)):=by
    cases i with
    |inl i=>exact ⟨L.hq i,L.grid i⟩
    |inr i=>exact ⟨hQ,⟨(hEnv i.property).1,by simpa [u,m,q] using hGrid i.property⟩⟩
  exact ⟨hFinite,⟨⟨u,m,q,fun i=>(h i).1,fun i=>(h i).2,fun _=>rfl,fun _=>rfl⟩⟩⟩

theorem actual_same_grid_transports_all_older_selected_dictionaries {d N:ℕ}{hd:2≤d}{a b:ℂ}
    {K:LittleReturn d a N}{ι:Type}{B:ι→OriginalRawRankBand hd a K}{S:OriginalForwardRankSeed hd a K}
    {M:ℕ}{G:OriginalGridRegistry B S M}{L:OriginalFullGrid B S M G}
    {X:Set ℂ}(A:OriginalAllGrid L X)(Q:ℂ≃ₜℂ)(hRay:exactRayMark d hd a b (range A.u) Q)
    (T:TrackedReturn d hd a N)(Ca:ModelChart T){κ:Type}
    (D:TrueFiniteRelativeMarks T Ca κ){Y:Set ℂ}(hYX:Y⊆X)(hD:∀i,D.za i∈Y):
    exactRayMark d hd a b (range L.u) Q∧exactRayMark d hd a b (range D.phase) Q:=by
  refine ⟨?_,?_⟩
  · rintro u ⟨i,rfl⟩
    exact hRay _ ⟨Sum.inl i,A.rank i⟩
  · rintro u ⟨i,rfl⟩
    have hP:D.phase i∈originalPhaseSet hd a X:=
      ⟨(D.phase i,D.za i),⟨D.unit i,hYX (hD i),D.zaLand i⟩,rfl⟩
    exact hRay _ ⟨Sum.inr ⟨D.phase i,hP⟩,A.old ⟨D.phase i,hP⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd

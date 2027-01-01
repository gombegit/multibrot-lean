/- Complete actual global ray transfer commutes with the
literal finite old-mark recursion of the SAME normalized
CellSystem tower. No model old mark is reselected: the
initial mark and every added actual divider orbit are exactly
the images supplied by the original physical Stage family. -/
module
public import GeneralMultibrot.ActualB13OriginalOldOrbitAccumulation
public import GeneralMultibrot.ActualB13TowerOldRayPairs
public import GeneralMultibrot.ActualB13PairedCompleteOldDictionaries
@[expose] public section
noncomputable section
open Set Topology Filter Function Complex Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualEventualPhaseForbidden
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000

theorem actual_true_global_mark_match_union {d:ℕ}(hd:2≤d){a b:ℂ}{J:ℂ→ℂ}
    {X Y X' Y':Set ℂ}(hX:TrueGlobalMarkMatch hd a b J X X')
    (hY:TrueGlobalMarkMatch hd a b J Y Y'):
    TrueGlobalMarkMatch hd a b J (X∪Y) (X'∪Y'):=by
  constructor
  · rintro ⟨u,z⟩ ⟨hu,hz,hL⟩
    rcases hz with hz|hz
    · obtain ⟨v,hv,hEq,hLim⟩:=hX.1 (u,z) ⟨hu,hz,hL⟩
      exact ⟨v,⟨hv.1,Or.inl hv.2.1,hv.2.2⟩,hEq,hLim⟩
    · obtain ⟨v,hv,hEq,hLim⟩:=hY.1 (u,z) ⟨hu,hz,hL⟩
      exact ⟨v,⟨hv.1,Or.inr hv.2.1,hv.2.2⟩,hEq,hLim⟩
  · rintro ⟨v,w⟩ ⟨hv,hw,hL⟩
    rcases hw with hw|hw
    · obtain ⟨u,hu,hEq,hLim⟩:=hX.2 (v,w) ⟨hv,hw,hL⟩
      exact ⟨u,⟨hu.1,Or.inl hu.2.1,hu.2.2⟩,hEq,hLim⟩
    · obtain ⟨u,hu,hEq,hLim⟩:=hY.2 (v,w) ⟨hv,hw,hL⟩
      exact ⟨u,⟨hu.1,Or.inr hu.2.1,hu.2.2⟩,hEq,hLim⟩

theorem actual_accumulated_old_global_match {d:ℕ}{hd:2≤d}{a c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(J:ℂ→ℂ)(X₀:Set ℂ)(X:ℕ→Set ℂ)
    (hBase:TrueGlobalMarkMatch hd a c J X₀ T.X₀)
    (hStage:∀j,TrueGlobalMarkMatch hd a c J (X j)
      (range (fun i:Fin (T.p j)=>(criticalIter d c)^[i.val] (T.y j)))):
    ∀n,TrueGlobalMarkMatch hd a c J (accumulatedPhysicalMarks X₀ X n)
      (marks d c T.p₀ T.q T.y T.X₀ n):=by
  intro n
  induction n with
  | zero=>exact hBase
  | succ n ih=>exact actual_true_global_mark_match_union hd ih (hStage n)

theorem actual_accumulated_physical_marks_subset {K X₀:Set ℂ}(X:ℕ→Set ℂ)
    (hBase:X₀⊆K)(hStage:∀j,X j⊆K):
    ∀n,accumulatedPhysicalMarks X₀ X n⊆K:=by
  intro n
  induction n with
  | zero=>exact hBase
  | succ n ih=>exact union_subset ih (hStage n)

theorem actual_paired_tower_complete_old_dictionaries {d N:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    {S:StrongPairedReturn d hd a b N}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j C.x→P.Ha j u=P.Hb j u)
    (hJa:IsHomeomorph C.Ca.J)(hJb:IsHomeomorph C.Cb.J)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInf:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hInG:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    {bound:ℕ}{W W':ℝ}
    (Ta:Tower hd C.Ca.a bound W)(Tb:Tower hd C.Cb.a bound W')
    (X₀ Y₀:Set ℂ)(X Y:ℕ→Set ℂ)
    (hX₀:X₀⊆littleFill S.base.left.L)(hY₀:Y₀⊆littleFill S.base.right.L)
    (hX:∀j,X j⊆littleFill S.base.left.L)(hY:∀j,Y j⊆littleFill S.base.right.L)
    (hBaseA:TrueGlobalMarkMatch hd a C.Ca.a C.Ca.J X₀ Ta.X₀)
    (hBaseB:TrueGlobalMarkMatch hd b C.Cb.a C.Cb.J Y₀ Tb.X₀)
    (hStageA:∀j,TrueGlobalMarkMatch hd a C.Ca.a C.Ca.J (X j)
      (range (fun i:Fin (Ta.p j)=>(criticalIter d C.Ca.a)^[i.val] (Ta.y j))))
    (hStageB:∀j,TrueGlobalMarkMatch hd b C.Cb.a C.Cb.J (Y j)
      (range (fun i:Fin (Tb.p j)=>(criticalIter d C.Cb.a)^[i.val] (Tb.y j))))
    (hBase:originalPhaseSet hd a X₀=originalPhaseSet hd b Y₀)
    (hStep:∀j,originalPhaseSet hd a (X j)=originalPhaseSet hd b (Y j))
    (n q₀ Q:ℕ)(hQ:0<Q)(q:ℕ→ℕ)
    (hBaseEnv:originalPhaseSet hd a X₀⊆eventualPhaseSet d 0 q₀)(hQ₀:q₀∣Q)
    (hEnv:∀j<n,originalPhaseSet hd a (X j)⊆eventualPhaseSet d 0 (q j))
    (hDiv:∀j<n,q j∣Q):
    let L:=marks d C.Ca.a Ta.p₀ Ta.q Ta.y Ta.X₀ n
    let M:=marks d C.Cb.a Tb.p₀ Tb.q Tb.y Tb.X₀ n
    let I:=actualRayLandingPairs hd C.Ca.a L
    I.Finite∧I.Nonempty∧
    ∃A:TrueFiniteRelativeMarks S.base.left C.Ca I,
    ∃B:TrueFiniteRelativeMarks S.base.right C.Cb I,
      A.phase=B.phase∧A.qa=B.qa∧
      range A.phase⊆eventualPhaseSet d 0 Q∧
      range A.qa=⋃x∈L,phases d hd C.Ca.a x∧range B.qa=⋃y∈M,phases d hd C.Cb.a y∧
      (∀i,A.za i∈accumulatedPhysicalMarks X₀ X n∧B.za i∈accumulatedPhysicalMarks Y₀ Y n):=by
  intro L M I
  let X':=accumulatedPhysicalMarks X₀ X n
  let Y':=accumulatedPhysicalMarks Y₀ Y n
  have hXA:=actual_accumulated_physical_marks_subset X hX₀ hX n
  have hYB:=actual_accumulated_physical_marks_subset Y hY₀ hY n
  have hA':=actual_accumulated_old_global_match Ta C.Ca.J X₀ X hBaseA hStageA n
  have hB':=actual_accumulated_old_global_match Tb C.Cb.J Y₀ Y hBaseB hStageB n
  have hOrig:=actual_original_accumulated_phase_family hd X Y hBase hStep n
  have hEvent:=actual_original_accumulated_phase_envelope hd X q hBaseEnv hQ₀ hEnv hDiv
  obtain ⟨hI,hIn,hTwo,hLph⟩:=actual_tower_complete_old_ray_pairs Ta C.Ca.ha n
  obtain ⟨_,_,_,hMph⟩:=actual_tower_complete_old_ray_pairs Tb C.Cb.ha n
  obtain ⟨A,B,hPhase,hQa,hZ,hAqa,hBqa⟩:=actual_paired_complete_old_dictionaries hd hQ ha hb hCut C P hAligned
    hJa hJb hα hβ hInf hInG hXA hYB hA' hB' hOrig hEvent hTwo
  refine ⟨hI,hIn,A,B,hPhase,hQa,?_,hAqa.trans hLph,hBqa.trans hMph,hZ⟩
  rintro u ⟨i,rfl⟩
  exact hEvent ⟨(A.phase i,A.za i),⟨A.unit i,(hZ i).1,A.zaLand i⟩,rfl⟩

end GeneralMultibrot.ActualNormalizedFilledEnd

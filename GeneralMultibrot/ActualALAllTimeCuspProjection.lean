/- Finite true marked cusp preimages through every relative depth,
projected to the SAME original measured family. Includes actual
next-gap cusp contacts at arbitrary physical time, without any
global injection assumption. Recovered source pending verification. -/
module
public import GeneralMultibrot.ActualALTimeRefinedPieces
public import GeneralMultibrot.ActualALArbitraryTimeFineMarks
public import GeneralMultibrot.ActualALCoherentCuspMask

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualDLFilledPrunedTreeCover GeneralMultibrot.ActualSelectedDiskCapture
open GeneralMultibrot.ActualNestedFilledEndInclusion GeneralMultibrot.ActualNestedTimePieceGapTransport
open GeneralMultibrot.ActualPhaseAFinePeriodicDegree GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2600000
variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
  {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
  {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}
  (A:PhysicalLagContext G V A₀ N)
  {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
  (P:RelativePhysicalMarkGeometry A M)

def relativeTimeCusp(t:ℕ):Set ℂ:=
  G.K t∩((criticalIter d c)^[towerPeriod base T.q (j+1)*t])⁻¹'range P.anchor

theorem coarse_mark_union:
    (⋃k,relativeCoarseMark A M P k)=range P.anchor:=by
  ext z;simp [relativeCoarseMark]

theorem relativeCoarseCusp_sub:range P.anchor⊆relativeCoarseUnion A M:=by
  rintro z ⟨k,rfl⟩;exact mem_iUnion.2 ⟨k,P.bMem k⟩

theorem relativeTimeCusp_sub(t:ℕ):relativeTimeCusp A M P t⊆relativeTimeObstacle A M t:=
  inter_subset_inter_right _ (preimage_mono (relativeCoarseCusp_sub A M P))

theorem relativeTimeCusp_finite(t:ℕ):(relativeTimeCusp A M P t).Finite:=by
  let F:=((criticalIter d c)^[towerPeriod base T.q (j+1)*t])
  have hFin(k:Fin (towerPeriod 1 T'.relative (i+1))):{z:ℂ|F z=P.anchor k}.Finite:=
    actual_iterate_fiber_finite hd c (P.anchor k) _
  have hU:F⁻¹'range P.anchor=⋃k,{z:ℂ|F z=P.anchor k}:=by
    ext z;simp [eq_comm]
  exact (hU.symm ▸ finite_iUnion hFin).subset inter_subset_right

/-- Exact preimage of a true cusp at any earlier time. -/
theorem actual_AL_refined_time_cusps {s t l:ℕ}(hl:s+t≤l):
    G.K l∩((criticalIter d c)^[towerPeriod base T.q (j+1)*t])⁻¹'(relativeTimeCusp A M P s)=
      relativeTimeCusp A M P (s+t):=by
  let n:=towerPeriod base T.q (j+1)
  let f:=criticalIter d c
  have hEq:∀z,f^[n*s] (f^[n*t] z)=f^[n*(s+t)] z:=by
    intro z;rw [←iterate_add_apply,Nat.mul_add]
  ext z;constructor
  · rintro ⟨hz,hF⟩
    have hC:f^[n*(s+t)] z∈range P.anchor:=by rw [←hEq];exact hF.2
    have hZ:z∈G.K l∩(f^[n*(s+t)])⁻¹'(relativeCoarseUnion A M):=
      ⟨hz,relativeCoarseCusp_sub A M P hC⟩
    have hK:=actual_AL_all_time_physical_preimage A M hl ▸ hZ
    exact ⟨hK.1,hC⟩
  · rintro ⟨hz,hF⟩
    exact ⟨G.nested_caps hl hz,⟨actual_AL_time_cap_return A (s:=s) (t:=t) hz,
      by change f^[n*s] (f^[n*t] z)∈range P.anchor;rw [hEq];exact hF⟩⟩

theorem relativeTimeCusp_zero:relativeTimeCusp A M P 0=range P.anchor:=by
  have hSub:range P.anchor⊆G.K 0:=(relativeCoarseCusp_sub A M P).trans (relativeCoarseUnion_sub A M)
  simp [relativeTimeCusp,inter_eq_right.mpr hSub]

/-- The independently chosen actual fine palette contains exactly
the complete physical preimage cusps, with no missing nonperiodic
component or artificial extra mark. -/
theorem actual_AL_time_fine_cusp_union {t:ℕ}(U:RelativeFineTimeData A M t):
    (⋃k,relativePhysicalFineMarks A M P U.P k)=relativeTimeCusp A M P t:=by
  ext z;constructor
  · intro hz
    obtain ⟨k,hk,hE⟩:=mem_iUnion.mp hz
    exact ⟨U.P.sub k hk,U.P.index k,hE.symm⟩
  · rintro ⟨hz,hz'⟩
    obtain ⟨k,hk⟩:=hz'
    have hc:((criticalIter d c)^[towerPeriod base T.q (j+1)*t]) z∈relativeCoarseUnion A M:=
      relativeCoarseCusp_sub A M P ⟨k,hk⟩
    have hAll:z∈⋃k,U.P.D k:=U.P.physicalUnion.symm ▸ (show z∈relativeTimeObstacle A M t from ⟨hz,hc⟩)
    obtain ⟨l,hl⟩:=mem_iUnion.mp hAll
    have hM:=U.P.maps l hl
    have he:k=U.P.index l:=by
      by_contra hne
      exact disjoint_left.mp (M.marked.coarse.disjoint hne) (P.bMem k) (hk.symm ▸ hM)
    exact mem_iUnion.2 ⟨l,hl,he ▸ hk.symm⟩

/-- One finite forbidden set in the actual base analytic surface
for a fixed deepest time. It is the projection of ALL true
physical marked cusp preimages, not just periodic cusps. -/
def deepTimeCuspProjection(l:ℕ):Set ℂ:=
  (A.time.incAt 0 l (Nat.zero_le l)).G ''
    ((A.time.A l).H '' (⋃t:Fin (l+1),relativeTimeCusp A M P t.val))

theorem deepTimeCuspProjection_finite(l:ℕ):(deepTimeCuspProjection A M P l).Finite:=
  ((finite_iUnion (fun t:Fin (l+1)=>relativeTimeCusp_finite A M P t.val)).image _).image _

theorem actual_AL_deep_cusp_avoids_returned_marks {l t s:ℕ}(h:s+t≤l)
    (R:AllTimePieceReturn A M l t)(γ β:C(I,ℂ))(hγ:∀v,γ v∈(A.time.A l).D)
    (hβ:∀v,β v=(A.time.incAt 0 l (Nat.zero_le l)).G (γ v))
    (hNo:∀v,β v∉deepTimeCuspProjection A M P l):
    ∀v,R.R.G (γ v)∉(A.time.A (l-t)).H ''relativeTimeCusp A M P s:=by
  intro v hv
  have hSub:relativeTimeCusp A M P s⊆G.K (l-t):=
    inter_subset_left.trans (G.nested_caps (by omega))
  have hEq:=actual_filled_cap_pruned_preimage_eq (A.time.A l) (A.time.A (l-t)) R.R hSub
  rw [actual_AL_refined_time_cusps A M P h] at hEq
  have hC:γ v∈(A.time.A l).H ''relativeTimeCusp A M P (s+t):=
    hEq ▸ (show γ v∈(A.time.A l).D∩R.R.G⁻¹'((A.time.A (l-t)).H ''relativeTimeCusp A M P s) from ⟨hγ v,hv⟩)
  apply hNo v
  rw [hβ]
  exact mem_image_of_mem _ ((image_mono (subset_iUnion (fun t:Fin (l+1)=>relativeTimeCusp A M P t.val)
    ⟨s+t,by omega⟩)) hC)

end GeneralMultibrot.ActualALMeasuredSelection

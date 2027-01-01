/- Exact real mark registry and full measured rectangle geometry
on the same literal already chosen coarse marked system.
Source reconstruction, fresh kernel verification pending. -/
module
public import GeneralMultibrot.ActualALRelativeFineMarks
public import GeneralMultibrot.ActualALChosenFullDiagram
public import GeneralMultibrot.CanonicalActualSewnRayFamilyGaps

@[expose] public section
open Set Filter Topology Complex Function Bornology MeasureTheory
open GeneralMultibrot.ActualOldAttachmentTransport (inside outside)
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRArbitraryPrefixGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualSewnPhysicalAccessMarks GeneralMultibrot.CanonicalActualSewnRayFamilyGaps
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.ActualFineLocalRayCount
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualFineIslandMarkCensus GeneralMultibrot.ActualFineIslandCompanionPairs
open GeneralMultibrot.ActualALChosenFullDiagram GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation
noncomputable section
open GeneralMultibrot.ActualMarkedPreimageIsolation (iterate_preimage_bounded)
open GeneralMultibrot.ActualPhaseAFlowerGrowth (actualFlower)
open GeneralMultibrot.ActualShortestPortraitSector (exact_periodic_shift)
open GeneralMultibrot.PrimitiveHullInversion (stripExp)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3000000
variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (R:RelativePhysicalMarkGeometry A M)

def relativeCoarsePhysical (k:Fin (towerPeriod 1 T'.relative (i+1))):Set ℂ:=
  actualFlower M.packet.Child.L (M.packet.r k)

def relativeCoarseMark (k:Fin (towerPeriod 1 T'.relative (i+1))):Set ℂ:={R.anchor k}

structure CoarseMarkAtlas where
  num:Fin (towerPeriod 1 T'.relative (i+1))→ℕ
  r:Fin (towerPeriod 1 T'.relative (i+1))→ℕ→ℝ
  pos:∀k,0<num k
  bound:∀k,num k≤T'.relative (i+1)
  lt:∀k l,l<num k → r k l<r k (l+1)
  per:∀k,r k (num k)=r k 0+1
  marks:∀k x,x∈actualSewnRealRayMarks hd c (relativeCoarseMark A M R k) (A.time.A 0).H (M.marked.B.S.refl k)↔
    ∃l:Fin (num k),∃s:ℤ,x=r k l+s
  globalMatch:∀k,TrueGlobalMarkMatch hd c A.support.a A.support.J (relativeCoarseMark A M R k)
    ({(criticalIter d A.support.a)^[k.val] M.New.y}:Set ℂ)

theorem actual_AL_relative_coarse_mark_atlas (hc:c∈RepellingInfinite d)(hVb:IsBounded V):
    Nonempty (CoarseMarkAtlas A M R):=by
  classical
  let p:=towerPeriod 1 T'.relative (i+1)
  let n:=towerPeriod base T.q (j+1)
  let K:=relativeCoarsePhysical A M
  let Mk:=relativeCoarseMark A M R
  let B:=A.time.A 0
  let S:=M.marked.B.S
  let X:=B.D\B.H '' (⋃k,K k)
  have hn:0<n:=G.per.1
  have hGlobal:littleFill A.support.P.L⊆filledJuliaSet d c:=fun z hz=>littleCycle_subset_filled hn A.support.P.L
    (mem_littleCycle.2 ⟨0,hn,z,hz,by simp⟩)
  have hKF(k:Fin p):K k⊆filledJuliaSet d c:=(M.marked.coarseSub k).trans ((A.capSub 0).trans hGlobal)
  have hMK(k:Fin p):Mk k⊆K k:=singleton_subset_iff.2 (R.bMem k)
  have hYb:IsBounded (G.Y V 0):=(iterate_preimage_bounded hd c _ hVb).subset (preimage_mono sdiff_subset)
  have hAvoid:G.Y V 0⊆(G.K 0)ᶜ:=by
    intro z hz hzK
    have hMem:=connectedComponentIn_subset _ _ hzK
    exact hz.2 (mem_iUnion.mpr ⟨_,hMem⟩)
  have hMeet:∀{k l:Fin p},k≠l→K k∩K l⊆⋃i,Mk i:=by
    intro k l he z hz
    exact (disjoint_left.1 (M.marked.coarse.disjoint he) hz.1 hz.2).elim
  have hX:X=physicalDomain B.D (fun k=>B.H '' K k):=by dsimp only [X];rw [image_iUnion];rfl
  have hSys:Sys X (physicalF B.D (fun k=>B.H '' K k)) S.P S.h:=by rw [hX];exact S.S
  have hU(k:Fin p):UniversalEnd X (𝓝ˢ (B.H '' K k)) (S.θ k) (S.P (some k)) (S.h (some k)):=by rw [hX];exact S.Uend k
  have hC(k:Fin p):connectedComponentIn (((criticalIter d c)^[0])⁻¹'K k) (R.anchor k)=K k:=by
    simp only [iterate_zero,preimage_id]
    exact (connectedComponentIn_subset _ _).antisymm
      ((M.marked.coarse.conn k).subset_connectedComponentIn (R.bMem k) subset_rfl)
  have hM(k:Fin p):{z∈K k|((criticalIter d c)^[0]) z=R.anchor k}=Mk k:=by
    ext z
    simp only [iterate_zero,id_eq,mem_setOf_eq,Mk,relativeCoarseMark,mem_singleton_iff]
    exact ⟨And.right,fun he=>⟨he.symm ▸ R.bMem k,he⟩⟩
  have hP(k:Fin p):ExactPeriodicPoint d c (R.anchor k) (n*p):=by rw [R.b_eq];exact exact_periodic_shift R.yExact _
  have hRay(k:Fin p):=(actual_fine_mark_landing_pairs_finite_nonempty (t:=0) (K:=K k) hd hc (hP k)
      (M.marked.coarse.compact k) (M.marked.coarse.conn k)
      (show ((criticalIter d c)^[0]) (R.anchor k)∈K k from R.bMem k) (R.bMem k))
  have hRayF(k:Fin p):(actualRayLandingPairs hd c (Mk k)).Finite:=by
    have hh:=hRay k
    dsimp only at hh
    rw [hC,hM] at hh
    exact hh.2.2.1
  have hRayN(k:Fin p):(actualRayLandingPairs hd c (Mk k)).Nonempty:=by
    have hh:=hRay k
    dsimp only at hh
    rw [hC,hM] at hh
    exact hh.2.2.2
  have hComp(k:Fin p):=actual_fine_island_every_ray_companion (z₀:=R.anchor k) (t:=0) (K:=K k) hd hc (hP k)
    (M.marked.coarse.compact k) (M.marked.coarse.conn k) (hKF k) (R.bMem k) (R.companions k)
  have hComp'(k:Fin p):∀v∈actualRayLandingPairs hd c (Mk k),∃a b:ℝ,
      a<b∧b<a+1∧(v.1=stripExp (0,a)∨v.1=stripExp (0,b))∧
      Tendsto (fun u=>physicalStrip hd c (u,a)) (𝓝[>] 0) (𝓝 v.2)∧
      Tendsto (fun u=>physicalStrip hd c (u,b)) (𝓝[>] 0) (𝓝 v.2)∧
      (K k∩inside hd c v.2 a b).Nonempty∧(K k∩outside hd c v.2 a b).Nonempty:=by
    have hh:=hComp k
    dsimp only at hh
    rw [hC,hM] at hh
    exact hh
  obtain ⟨num,r,hMarks,_⟩:=actual_sewn_ray_family_finite_gaps hd hc.1 B hYb hAvoid (G.K_geometry 0).1
    K Mk some M.marked.coarseSub M.marked.coarse.compact M.marked.coarse.conn M.marked.coarse.full
    M.marked.coarse.nontrivial hKF hMK hMeet hSys S.ext hU S.refl hRayF hRayN hComp'
  have hCount(k:Fin p):(actualRayLandingPairs hd c (Mk k)).ncard=T'.relative (i+1):=by
    have hh:=actual_regular_inverse_ray_pairs_card (t:=0) hd hc (hP k) (M:=Mk k)
      (fun z hz=>by simpa [Mk,relativeCoarseMark] using hz)
    rw [hh,R.portrait]
    simp [Mk,relativeCoarseMark]
  have hMatch(k:Fin p):TrueGlobalMarkMatch hd c A.support.a A.support.J (Mk k)
      ({(criticalIter d A.support.a)^[k.val] M.New.y}:Set ℂ):=by
    have he:(connectedComponentIn (((criticalIter d c)^[n*0])⁻¹'K k) (R.anchor k))⊆littleFill A.support.P.L:=by
      rw [Nat.mul_zero,hC]
      exact (M.marked.coarseSub k).trans (A.capSub 0)
    have hh:=R.match_all 0 (R.anchor k) k he
    erw [Nat.mul_zero,hC k,hM k] at hh
    simpa only [Mk,relativeCoarseMark,image_singleton,R.model] using hh
  exact ⟨⟨num,r,fun k=>(hMarks k).1,fun k=>(hMarks k).2.1.trans (hCount k).le,
    fun k=>(hMarks k).2.2.1,fun k=>(hMarks k).2.2.2.1,fun k=>(hMarks k).2.2.2.2,hMatch⟩⟩

/-- Actual chosen coarse holes in the exact original sewn cap. -/
def actualRelativeCoarseHoles :
    PhysicalHoles (A.time.A 0).D (fun l=>(A.time.A 0).H '' relativeCoarsePhysical A M l):=by
  let B:=A.time.A 0
  let p:=towerPeriod 1 T'.relative (i+1)
  let K:=fun l:Fin p=>B.H '' relativeCoarsePhysical A M l
  have hSub(l:Fin p):K l⊆B.D:=((image_mono (M.marked.coarseSub l)).trans B.HC.le).trans B.CD
  have hC(l:Fin p):IsCompact (K l):=(M.marked.coarse.compact l).image B.H.continuous
  have hD(l r:Fin p)(he:l≠r):Disjoint (K l) (K r):=Set.disjoint_image_of_injective B.H.injective (M.marked.coarse.disjoint he)
  exact ⟨M.pPos,B.Dopen,hC,hSub,hD⟩

/-- Full measured geometry on exactly that literal coarse system,
with all canonical width, cardinal, and endpoint deficits. -/
theorem actual_AL_relative_measured_coarse_diagram :
    let p:=towerPeriod 1 T'.relative (i+1)
    let B:=A.time.A 0
    let S:=M.marked.B.S
    ∃ (m:ℕ)(a:Fin m→Arc S.P S.h)(D:MeasuredCanonicalFamily S.S a)(J:Finset (Fin m)),
      m≤14*p∧J.card≤3*p∧
      (∀i j,i≠j→¬(a i).Rel S.S.pos (a j))∧
      (∀b:Arc S.P S.h,2<b.wid→∃i,b.Rel S.S.pos (a i))∧
      (∀e,∑k∈J,incid a k e*D.X k≤1/S.h e)∧
      (∑e,(1/S.h e-∑k∈J,incid a k e*D.X k)≤53*p)∧
      (∀e,1/S.h e-∑k∈J,incid a k e*(a k).ell≤53*p)∧
      ∃Mfull:∀i,FullMarkedFlower S.S (a i),(∀i,D.R i=(Mfull i).M.R)∧
        (∀i x,x∈Ioo 0 (D.X i)→∀O∈physicalF B.D (fun l=>B.H '' relativeCoarsePhysical A M l) (a i).e,
          (D.q i)⁻¹'O∈𝓝[Bx (D.X i)] (x:ℂ))∧
        (∀i x,x∈Ioo 0 (D.X i)→∀O∈physicalF B.D (fun l=>B.H '' relativeCoarsePhysical A M l) (a i).f,
          (D.q i)⁻¹'O∈𝓝[Bx (D.X i)] ((x:ℂ)+I)):=
  actual_AL_full_diagram_on_marked_system (actualRelativeCoarseHoles A M) M.marked.B.S

end GeneralMultibrot.ActualALMeasuredSelection

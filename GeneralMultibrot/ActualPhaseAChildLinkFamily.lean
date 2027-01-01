/- Real normalized child ring links for all actual phases in one
parent flower, with uniform constants independent of the absolute
period. The next-axis chart is supplied by the same global family. -/
module
public import GeneralMultibrot.ActualNextAxisNestedLink
public import GeneralMultibrot.ActualPhaseACrossBasedInverse
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerAnnulus GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000

theorem actual_PhaseA_child_link_family {d:ℕ}(hd:2≤d)
    {m₀ H₀ mR C δ mOuter HOuter:ℝ}(hm₀:0<m₀)(hH₀:0<H₀)(hmR:0<mR)(hC:0≤C)(hmOuter:0<mOuter):
    ∃C':ℝ,0<C'∧∀{p q r s:ℕ}(hq:2≤q)(hr:2≤r)
      {c y y₂:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p)(hy₂:ExactPeriodicPoint d c y₂ (p*q))
      {X:Set ℂ}(Lold:LittleReturn d c p)(Lmid:LittleReturn d c (p*q))
      (Lnext:LittleReturn d c ((p*q)*r))(Lfine:LittleReturn d c (((p*q)*r)*s))
      (O:ReturnGeom Lold)(G:ReturnGeom Lmid)(Gnext:ReturnGeom Lnext)
      (St:CellSystem hd c 1 Lold X)
      (N:CellSystem hd c 1 Lmid (X∪range (fun i:Fin p=>(Nat.iterate (criticalIter d c) i.val) y)))
      (hSub:littleFill Lmid⊆littleFill Lold)
      (Nnext:CellSystem hd c 1 Lnext ((X∪range (fun i:Fin p=>(Nat.iterate (criticalIter d c) i.val) y))∪
        range (fun i:Fin (p*q)=>(Nat.iterate (criticalIter d c) i.val) y₂)))
      (hSubNext:littleFill Lnext⊆littleFill Lmid)
      (M:∀k:Fin (p*q),ActualNextOuterAxisData hd c ((Nat.iterate (criticalIter d c) k.val) Nnext.y)
        (flowerComplement Lnext 1) (actualFlower Lnext k)
        (fun j:Fin r=>actualFlower Lfine (childPhase k j)) δ C mOuter HOuter)
      (hRing:∀k,m₀≤(M k).ring.h∧(M k).ring.h≤H₀)
      (i:Fin p)(B:FilledEnd (flowerComplement Lmid 1) (actualFlower Lmid i))
      {b:ℂ}(D:DiskCoordinates B.D b)
      {P:Option (Fin q)→ℂ→ℂ}{h:Option (Fin q)→ℝ}{θ:Fin q→ℂ→ℂ}
      {H:ℝ}(hH:HOuter≤H)(hM:∀j,mR≤h (some j))
      (U:∀j:Fin q,UniversalEnd (physicalDomain (ball (0:ℂ) 1)
          (fun j=>D.ψ '' (B.H '' actualFlower Lnext (childPhase i j))))
        (𝓝ˢ (D.ψ '' (B.H '' actualFlower Lnext (childPhase i j)))) (θ j) (P (some j)) (h (some j))),
      Nonempty (∀j:Fin q,ActualNextAxisLink (M (childPhase i j)) (h (some j)) H C'
        (B.Q∘D.φ∘P (some j))):=by
  obtain ⟨C',hC',hLink⟩:=actual_next_axis_nested_link hd hm₀ hH₀ hmR hC hmOuter
  refine ⟨C',hC',?_⟩
  intro p q r s hq hr c y y₂ hc hy hy₂ X Lold Lmid Lnext Lfine O G Gnext St N hSub Nnext hSubNext
    M hRing i B b D P h θ H hH hM U
  let V:=(outer d c 1)ᶜ
  let Bset:=actualFlower Lmid
  let T:=actualFlower Lnext
  have hpq:0<p*q:=Nat.mul_pos hy.1 (by omega)
  have hGeo:=actual_state_next_flowers hd hq hc hy (show (0:ℝ)<1 by norm_num) Lold Lmid O G St N hSub
  have hBglob:∀j,Bset j⊆filledJuliaSet d c:=by
    have hGlob:littleFill Lmid⊆filledJuliaSet d c:=fun z hz=>
      littleCycle_subset_filled hpq Lmid (mem_littleCycle.2 ⟨0,hpq,z,hz,by simp⟩)
    have hMap:MapsTo (criticalIter d c) (filledJuliaSet d c) (filledJuliaSet d c):=by
      intro z hz
      change z∈(criticalIter d c)⁻¹'filledJuliaSet d c
      exact (preimage_filledJuliaSet hd c).symm ▸ hz
    intro j z hz
    obtain ⟨k,w,hw,rfl⟩:=mem_iUnion.1 hz
    exact (hMap.iterate _) (hGlob hw)
  have hVE:V={z:ℂ|greenPotential d c z<1}:=by ext z;simp[V,outer]
  have hBV:∀j,Bset j⊆V:=by
    intro j z hz
    rw[hVE,mem_setOf_eq,greenPotential_zero_of_mem_filled hd (hBglob j hz)]
    norm_num
  have hDis:Pairwise (Disjoint on Bset):=fun j k hjk=>
    (St.disjoint hjk).mono (hGeo j).2.2.2.2.2.2 (hGeo k).2.2.2.2.2.2
  have hGeo₂:=actual_state_next_flowers hd hr hc hy₂ (show (0:ℝ)<1 by norm_num) Lmid Lnext G Gnext N Nnext hSubNext
  have hTK:∀i:Fin p,∀j:Fin q,T (childPhase i j)⊆Bset i:=by
    intro i j z hz
    exact mem_iUnion.2 ⟨j,(hGeo₂ (childPhase i j)).2.2.2.1 hz⟩
  have hJ:∀j:Fin q,Nonempty (ActualNextAxisLink (M (childPhase i j)) (h (some j)) H C'
        (B.Q∘D.φ∘P (some j))):=by
    intro j
    exact hLink Bset T hTK hDis i B D hBV j _ (M (childPhase i j))
      (hRing _).1 (hRing _).2 (hM j) hH (U j)
  exact ⟨fun j=>Classical.choice (hJ j)⟩

end GeneralMultibrot.ActualNormalizedFilledEnd

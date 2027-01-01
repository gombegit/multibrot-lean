/- Reconstructed coherent B8 full-tower physical axis selection.
All stages use the same actual Tower's physical marked systems;
the based inner/outer data are retained, not erased into independent
existential LocalStrips. Fresh verification required. -/
module
public import GeneralMultibrot.ActualPhaseAFullBushAxisFamily
public import GeneralMultibrot.ActualPhaseAB10TowerCollars
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.CanonicalHyperbolic GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5000000

structure FullAxisScales where
  C:ℝ
  Cr:ℝ
  k:ℝ
  H:ℝ
  m:ℝ
  c₀:ℝ
  δ:ℝ
  r₀:ℝ
  mOuter:ℝ
  HOuter:ℝ
  Cpos:0 < C
  Crpos:0 < Cr
  kpos:0 < k
  ksmall:k < 1
  Hpos:0 < H
  mpos:0 < m
  cpos:0 < c₀
  csmall:c₀≤1/2
  δpos:0 < δ
  rpos:0 < r₀
  rsmall:r₀ < 1
  mOuterpos:0 < mOuter
  HOuterpos:0 < HOuter

structure FullTowerAxisAt {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n:ℕ)(i:Fin (T.p n))(S:FullAxisScales)(Hphys:ℝ) where
  data:ActualFullBushAxisData hd (T.qBound n).1 c
    ((criticalIter d c)^[i.val] (T.cell (n+1)).y)
    (flowerComplement (p:=T.p n) (q:=T.q n) (T.L (n+1)) 1)
    (T.K n i) ((criticalIter d c)^[T.p n])
    (fun j:Fin (T.q n)=>T.K (n+1) (T.child n i j))
    (fun j:Fin (T.q n)=>(criticalIter d c)^[j.val*T.p n+i.val+1] '' littleFill (T.L (n+1)))
    S.m S.H S.c₀ S.k S.δ S.r₀ S.C S.Cr S.mOuter S.HOuter
  phyφ:data.B.φ=T.φ n i
  phyθ:data.B.θ=T.θ n i
  phyP:data.B.P=T.P n (T.idx n i)
  phyH:data.B.h=T.h n (T.idx n i)
  ringLower:1/B≤data.ring.h
  ringUpper:data.ring.h≤Hphys

theorem actual_tower_full_axes_fixed_relative {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(hc:c∈RepellingInfinite d)(hB:0 < B)
    {Hphys L:ℝ}(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L)
    (hHeight:∀n i,T.h n (T.idx n i)≤Hphys)
    {q:ℕ}(hq:2≤q)(hqb:q≤b):
    ∃S:FullAxisScales,∀n (hn:T.q n=q) (i:Fin (T.p n)),Nonempty (FullTowerAxisAt T n i S Hphys):=by
  obtain ⟨C,Cr,k,H,m,c₀,δ,r₀,mOuter,HOuter,hC,hCr,hk,hks,hH,hm,hc₀,hc₀s,hδ,hr,hrs,hmO,hHO,hData⟩:=
    actual_PhaseA_full_bush_axis_family hd hq hqb (H:=Hphys) hB hL0 hL
  let S:FullAxisScales:=⟨C,Cr,k,H,m,c₀,δ,r₀,mOuter,HOuter,hC,hCr,hk,hks,hH,hm,hc₀,hc₀s,hδ,hr,hrs,hmO,hHO⟩
  refine ⟨S,?_⟩
  intro n hn i
  subst q
  obtain ⟨V,hφ,hθ,hP,hh,hLo,hHi⟩:=hData (T.qBound (n+1)).1 hc (T.yPeriod n)
    (T.L n) (T.L (n+1)) (T.L (n+2)) (T.G n) (T.G (n+1)) (T.G (n+2))
    (T.cell n) (T.cell (n+1)) (T.nest n) (T.yPeriod (n+1)) (T.cell (n+2)) (T.nest (n+1))
    (T.sys n) (T.idx n) (T.idxInj n) (T.exterior n) (T.endMark n) (T.width n)
    (T.sys (n+1)) (T.idx (n+1)) (T.idxInj (n+1)) (T.exterior (n+1)) (T.endMark (n+1)) (T.width (n+1))
    (hHeight n) i
  exact ⟨⟨V,hφ,hθ,hP,hh,hLo,hHi⟩⟩

def relativeIndex {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)(n:ℕ):Fin (b-1):=
  ⟨T.q n-2,by have :=(T.qBound n).1;have :=(T.qBound n).2;omega⟩

theorem relativeIndex_exact {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)(n:ℕ):
    (relativeIndex T n).val+2=T.q n:=by have:2≤T.q n:=(T.qBound n).1;dsimp[relativeIndex];omega

theorem actual_tower_full_axis_family {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(hc:c∈RepellingInfinite d)(hB:0 < B)
    {L:ℝ}(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∃Hphys:ℝ,0 < Hphys∧∃S:Fin (b-1)→FullAxisScales,
      Nonempty (∀n i,FullTowerAxisAt T n i (S (relativeIndex T n)) Hphys):=by
  classical
  obtain ⟨Hphys,hHphys,hHeight⟩:=T.exists_all_height_upper hB hc hL0 hL
  have hF:∀j:Fin (b-1),∃S:FullAxisScales,∀n (hn:T.q n=j.val+2) (i:Fin (T.p n)),
    Nonempty (FullTowerAxisAt T n i S Hphys):=by
    intro j
    exact actual_tower_full_axes_fixed_relative T hc hB hL0 hL hHeight (show 2≤j.val+2 by omega)
      (show j.val+2≤b by have:=j.isLt;omega)
  choose S hS using hF
  refine ⟨Hphys,hHphys,S,⟨fun n i=>Classical.choice (hS (relativeIndex T n) n (relativeIndex_exact T n).symm i)⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd

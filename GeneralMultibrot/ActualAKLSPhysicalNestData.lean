/- Actual single-side data extracted from the genuine synchronized
principal/favorite nest witnesses. Every field is an actual critical
orbit statement on a physical puzzle component or its true cut shield.
This is solely a convenient organization of existing dynamical facts,
not a symbolic substitute for the true puzzle. -/
module
public import GeneralMultibrot.ActualAKLSFavoriteCascadeOrder
public import GeneralMultibrot.ActualPairedFavoriteNest
public import GeneralMultibrot.ActualDrachKLBothBounds

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualPrimitiveSmallCap GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualPrimitivePrincipalCensus GeneralMultibrot.ActualPairedFavoriteNest
open GeneralMultibrot.ActualKLDynastyNest GeneralMultibrot.ActualDrachKLBothBounds
open GeneralMultibrot.ActualAKLSFavoriteCascadeOrder
namespace GeneralMultibrot.ActualAKLSPhysicalNestData
set_option maxHeartbeats 5000000

structure FavoriteStepData {d:ℕ}(hd:2≤d)(c b:ℂ)(R:ℝ)(q q':ℕ) where
  r:ℕ
  t:ℕ
  hr:0<r
  hrt:r<t
  depth:q'=q+t
  first:criticalOrbit d c r∈centralPiece hd c b R (q+1)
  firstMin:∀i:ℕ,0 < i → i < r → criticalOrbit d c i∉centralPiece hd c b R (q+1)
  good:criticalOrbit d c t∈centralPiece hd c b R (q+1+r)
  diagonal:∀i:ℕ,0 < i → i < t → criticalOrbit d c i∉centralPiece hd c b R (q+1+t-i)

structure PhysicalFavoriteNest {d:ℕ}(hd:2≤d)(c b:ℂ)(R:ℝ) where
  depth:ℕ→ℕ
  shield:∀i,Disjoint (closure (centralPiece hd c b R (depth i+1)))
    (completeRaySet hd c (pulledPhases d (depth i) (actualLandedPhases d hd c b)))
  step:∀i,FavoriteStepData hd c b R (depth i) (depth (i+1))

structure KingStepData {d:ℕ}(hd:2≤d)(c b:ℂ)(R:ℝ)(v v':ℕ) where
  r:ℕ
  k:ℕ
  t:ℕ
  hr:2≤r
  hk:0<k
  ht:r*k<t
  depth:v'=v+r+t
  first:criticalOrbit d c r∈centralPiece hd c b R (v+1)
  firstMin:∀i:ℕ,0 < i → i < r → criticalOrbit d c i∉centralPiece hd c b R (v+1)
  before:∀j<k,criticalOrbit d c (r*j)∈centralPiece hd c b R (v+1+r)
  exitV:criticalOrbit d c (r*k)∈centralPiece hd c b R (v+1)
  exitW:criticalOrbit d c (r*k)∉centralPiece hd c b R (v+1+r)
  later:∀i:ℕ,r*k < i → i < t → criticalOrbit d c i∉centralPiece hd c b R (v+1+r)
  hit:criticalOrbit d c t∈centralPiece hd c b R (v+1+r)
  diagonal:∀i:ℕ,0 < i → i < t → criticalOrbit d c i∉centralPiece hd c b R (v+1+r+t-i)

structure PhysicalKingNest {d:ℕ}(hd:2≤d)(c b:ℂ)(R:ℝ) where
  depth:ℕ→ℕ
  shield:∀i,Disjoint (closure (centralPiece hd c b R (depth i+1)))
    (completeRaySet hd c (pulledPhases d (depth i) (actualLandedPhases d hd c b)))
  step:∀i,KingStepData hd c b R (depth i) (depth (i+1))

/-- A true paired favorite nest yields actual left and right
favorite data at IDENTICAL physical depths and times. -/
theorem actual_paired_favorite_physical_data {d n:ℕ}(hd:2≤d){a b:ℂ}
    {S:StrongPairedReturn d hd a b n}{C:SharedRelativeCharts S}{R R':ℝ}
    {V:ℕ→PrincipalState C R R'}(h:∀i,PairedFavoriteStep (V i) (V (i+1))):
    ∃A:PhysicalFavoriteNest hd C.Ca.a (C.Ca.J C.x) R,
    ∃B:PhysicalFavoriteNest hd C.Cb.a (C.Cb.J C.y) R',
      A.depth=(fun i=>(V i).1)∧B.depth=A.depth∧
      ∀i,(A.step i).r=(B.step i).r∧(A.step i).t=(B.step i).t:=by
  have ex(i:ℕ):∃A:FavoriteStepData hd C.Ca.a (C.Ca.J C.x) R (V i).1 (V (i+1)).1,
      ∃B:FavoriteStepData hd C.Cb.a (C.Cb.J C.y) R' (V i).1 (V (i+1)).1,
      A.r=B.r∧A.t=B.t:=by
    obtain ⟨r,k,t,hr,hk,hkt,hDepth,hMin,hBefore,hExitA,hExitB,hLater,hHitA,hHitB,
      La,Lb,Na,Nb,hVa,hVb,hUa,hUb,hNA,hNB,hNextA,hNextB,hNestA,hNestB,hDegreeA,hDegreeB⟩:=h i
    have hr0:0<r:=by omega
    have hrt:r<t:=lt_of_le_of_lt (Nat.le_mul_of_pos_right r hk) hkt
    have hNUa:Na.U=centralPiece hd C.Ca.a (C.Ca.J C.x) R ((V i).1+1+t):=by rw [hNextA,hDepth];congr 1;omega
    have hNUb:Nb.U=centralPiece hd C.Cb.a (C.Cb.J C.y) R' ((V i).1+1+t):=by rw [hNextB,hDepth];congr 1;omega
    have hDiagA:=actual_little_return_tableau_diagonal hd (V i).2.ha (V i).2.hx (V i).2.hR Na (hNA.trans hVa) hNUa
    have hDiagB:=actual_little_return_tableau_diagonal hd (V i).2.hb (V i).2.hy (V i).2.hS Nb (hNB.trans hVb) hNUb
    exact ⟨⟨r,t,hr0,hrt,hDepth,hMin.1,fun j hj hjr=>(hMin.2.2 j hj hjr).1,hHitA,hDiagA⟩,
      ⟨r,t,hr0,hrt,hDepth,hMin.2.1,fun j hj hjr=>(hMin.2.2 j hj hjr).2,hHitB,hDiagB⟩,rfl,rfl⟩
  choose AA BB hAB using ex
  let A:PhysicalFavoriteNest hd C.Ca.a (C.Ca.J C.x) R:=⟨fun i=>(V i).1,fun i=>(V i).2.avoidA,AA⟩
  let B:PhysicalFavoriteNest hd C.Cb.a (C.Cb.J C.y) R':=⟨fun i=>(V i).1,fun i=>(V i).2.avoidB,BB⟩
  exact ⟨A,B,rfl,rfl,hAB⟩

/-- The literal actual KL dynasty yields two matching physical
king nests, with the same depths and margins (not a different
modified-principal convention). -/
theorem actual_paired_king_physical_data {d n:ℕ}(hd:2≤d){a b:ℂ}
    {S:StrongPairedReturn d hd a b n}{C:SharedRelativeCharts S}{R R':ℝ}
    {V W:ℕ→PrincipalState C R R'}{r k t:ℕ→ℕ}
    (h:∀i,PairedKLDynastyStep (V i) (W i) (V (i+1)) (r i) (k i) (t i)):
    ∃A:PhysicalKingNest hd C.Ca.a (C.Ca.J C.x) R,
    ∃B:PhysicalKingNest hd C.Cb.a (C.Cb.J C.y) R',
      A.depth=(fun i=>(V i).1)∧B.depth=A.depth∧
      (∀i,(A.step i).r=r i∧(A.step i).k=k i∧(A.step i).t=t i∧
        (B.step i).r=r i∧(B.step i).k=k i∧(B.step i).t=t i)∧
      ∃δ:ℝ,0<δ∧∀i,
        δ≤ActualKLRingModuli.physicalMod (centralPiece hd C.Ca.a (C.Ca.J C.x) R (A.depth i+1))
          (centralPiece hd C.Ca.a (C.Ca.J C.x) R (A.depth i+1+(A.step i).r))∧
        δ≤ActualKLRingModuli.physicalMod (centralPiece hd C.Cb.a (C.Cb.J C.y) R' (B.depth i+1))
          (centralPiece hd C.Cb.a (C.Cb.J C.y) R' (B.depth i+1+(B.step i).r)):=by
  have ex(i:ℕ):∃A:KingStepData hd C.Ca.a (C.Ca.J C.x) R (V i).1 (V (i+1)).1,
      ∃B:KingStepData hd C.Cb.a (C.Cb.J C.y) R' (V i).1 (V (i+1)).1,
      A.r=r i∧A.k=k i∧A.t=t i∧B.r=r i∧B.k=k i∧B.t=t i:=by
    obtain ⟨hr,hk,ht,hMin,hVW,hWA,hBefore,hExitV₁,hExitV₂,hExitW₁,hExitW₂,hLater⟩:=h i
    have hWd:(W i).1=(V i).1+r i:=hVW.1
    have hNext:(V (i+1)).1=(V i).1+r i+t i:=hWA.1.trans (by rw [hWd])
    have hHT:=hWA.2.1
    have hHitA:criticalOrbit d C.Ca.a (t i)∈centralPiece hd C.Ca.a (C.Ca.J C.x) R ((V i).1+1+r i):=by
      simpa [hWd,Nat.add_assoc,Nat.add_comm (r i) 1] using hHT.2.1
    have hHitB:criticalOrbit d C.Cb.a (t i)∈centralPiece hd C.Cb.a (C.Cb.J C.y) R' ((V i).1+1+r i):=by
      simpa [hWd,Nat.add_assoc,Nat.add_comm (r i) 1] using hHT.2.2.1
    have hDiagA(j:ℕ)(hj:0<j)(hjt:j<t i):criticalOrbit d C.Ca.a j∉centralPiece hd C.Ca.a (C.Ca.J C.x) R ((V i).1+1+r i+t i-j):=by
      simpa [hWd,Nat.add_assoc,Nat.add_comm (r i) 1] using (hHT.2.2.2 j hj hjt).1
    have hDiagB(j:ℕ)(hj:0<j)(hjt:j<t i):criticalOrbit d C.Cb.a j∉centralPiece hd C.Cb.a (C.Cb.J C.y) R' ((V i).1+1+r i+t i-j):=by
      simpa [hWd,Nat.add_assoc,Nat.add_comm (r i) 1] using (hHT.2.2.2 j hj hjt).2
    exact ⟨⟨r i,k i,t i,hr,hk,ht,hNext,hMin.1,fun j hj hjr=>(hMin.2.2 j hj hjr).1,
        fun j hj=>by simpa [hWd,Nat.add_assoc,Nat.add_comm (r i) 1] using (hBefore j hj).1,hExitV₁,
        (by simpa [hWd,Nat.add_assoc,Nat.add_comm (r i) 1] using hExitW₁),
        fun j hj hjt=>by simpa [hWd,Nat.add_assoc,Nat.add_comm (r i) 1] using (hLater j hj hjt).1,hHitA,hDiagA⟩,
      ⟨r i,k i,t i,hr,hk,ht,hNext,hMin.2.1,fun j hj hjr=>(hMin.2.2 j hj hjr).2,
        fun j hj=>by simpa [hWd,Nat.add_assoc,Nat.add_comm (r i) 1] using (hBefore j hj).2,hExitV₂,
        (by simpa [hWd,Nat.add_assoc,Nat.add_comm (r i) 1] using hExitW₂),
        fun j hj hjt=>by simpa [hWd,Nat.add_assoc,Nat.add_comm (r i) 1] using (hLater j hj hjt).2,hHitB,hDiagB⟩,
      rfl,rfl,rfl,rfl,rfl,rfl⟩
  choose AA BB hAB using ex
  let A:PhysicalKingNest hd C.Ca.a (C.Ca.J C.x) R:=⟨fun i=>(V i).1,fun i=>(V i).2.avoidA,AA⟩
  let B:PhysicalKingNest hd C.Cb.a (C.Cb.J C.y) R':=⟨fun i=>(V i).1,fun i=>(V i).2.avoidB,BB⟩
  obtain ⟨δ,hδ,hBound⟩:=actual_kl_dynasty_both_uniform_bounds hd h
  refine ⟨A,B,rfl,rfl,hAB,δ,hδ,?_⟩
  intro i
  have hWd:(W i).1=(V i).1+r i:=(h i).2.2.2.2.1.1
  change δ≤ActualKLRingModuli.physicalMod (centralPiece hd C.Ca.a (C.Ca.J C.x) R ((V i).1+1))
    (centralPiece hd C.Ca.a (C.Ca.J C.x) R ((V i).1+1+(AA i).r))∧
    δ≤ActualKLRingModuli.physicalMod (centralPiece hd C.Cb.a (C.Cb.J C.y) R' ((V i).1+1))
    (centralPiece hd C.Cb.a (C.Cb.J C.y) R' ((V i).1+1+(BB i).r))
  rw [(hAB i).1,(hAB i).2.2.2.1]
  simpa [hWd,Nat.add_assoc,Nat.add_comm (r i) 1] using hBound i

end GeneralMultibrot.ActualAKLSPhysicalNestData

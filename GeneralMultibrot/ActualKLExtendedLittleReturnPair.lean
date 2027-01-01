/-
At each positive alternating level, the literal actual KL
dynasty provides two nested genuine LittleReturn maps of the
same time: original central transition and its older
castle/king enlargement. This is the exact P4 input.
-/
module
public import GeneralMultibrot.ActualKLEnlargementGeometry
public import GeneralMultibrot.ActualKLCastleReturnExtension
public import GeneralMultibrot.ActualKLConformalTail

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualKLEnlargementGeometry
open GeneralMultibrot.ActualKLAllDynastyTelescopes GeneralMultibrot.ActualKLDynastyNest
open GeneralMultibrot.ActualKLKingBuffers GeneralMultibrot.ActualKLCastleReturnExtension
open GeneralMultibrot.ActualPairedModifiedNest GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualKLExtendedLittleReturnPair
set_option maxHeartbeats 6000000

theorem actual_kl_nested_extension_pair_at_level {d n:ℕ} (hd:2 ≤ d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    {V W:ℕ→PrincipalState C R R'} {r k t depth enlargement time:ℕ→ℕ}
    (h:∀i:ℕ,PairedKLDynastyStep (V i) (W i) (V (i+1)) (r i) (k i) (t i))
    (hdp:∀i,depth (2*i)=(V i).1+1∧depth (2*i+1)=(W i).1+1)
    (henl:∀i,enlargement (2*i+1)=(V i).1+1∧enlargement (2*(i+1))=(V i).1+r i*k i+1)
    (htime:∀i,time (2*i)=r i∧time (2*i+1)=t i)
    {j:ℕ} (hj:0 < j):
    let Y:=centralPiece hd C.Ca.a (C.Ca.J C.x) R
    ∃L L':LittleReturn d C.Ca.a (time j),
      L.V=Y (enlargement j)∧L.U=Y (enlargement j+time j)∧
      L'.V=Y (depth j)∧L'.U=Y (depth j+time j)∧
      closure L'.U⊆L.U∧
      ((criticalIter d C.Ca.a)^[time j] '' L.U=L.V)∧
      ((criticalIter d C.Ca.a)^[time j] '' L'.U=L'.V):=by
  let Y:=centralPiece hd C.Ca.a (C.Ca.J C.x) R
  have hOne(i:ℕ):(W i).1=(V i).1+r i:=(h i).2.2.2.2.1.1
  have hTwo(i:ℕ):(V (i+1)).1=(W i).1+t i:=(h i).2.2.2.2.2.1.1
  have hRet(i:ℕ):criticalOrbit d C.Ca.a (r i)∈Y ((V i).1+1):=(h i).2.2.2.1.1
  have hFirst(i j:ℕ)(hj:0 < j)(hjr:j < r i):criticalOrbit d C.Ca.a j∉Y ((V i).1+1):=((h i).2.2.2.1.2.2 j hj hjr).1
  have hCentral(i j:ℕ)(hj:j < k i):criticalOrbit d C.Ca.a (r i*j)∈Y ((V i).1+1+r i):=by
    rw [show (V i).1+1+r i=(W i).1+1 by have:=hOne i;omega]
    exact ((h i).2.2.2.2.2.2.1 j hj).1
  have hExitV(i:ℕ):criticalOrbit d C.Ca.a (r i*k i)∈Y ((V i).1+1):=(h i).2.2.2.2.2.2.2.1
  have hExit(i:ℕ):criticalOrbit d C.Ca.a (r i*k i)∉Y ((V i).1+1+r i):=by
    rw [show (V i).1+1+r i=(W i).1+1 by have:=hOne i;omega]
    exact (h i).2.2.2.2.2.2.2.2.2.1
  have hLater(i j:ℕ)(hj:r i*k i < j)(ht:j < t i):criticalOrbit d C.Ca.a j∉Y ((V i).1+1+r i):=by
    rw [show (V i).1+1+r i=(W i).1+1 by have:=hOne i;omega]
    exact ((h i).2.2.2.2.2.2.2.2.2.2.2 j hj ht).1
  have hHit(i:ℕ):criticalOrbit d C.Ca.a (t i)∈Y ((V i).1+1+r i):=by
    rw [show (V i).1+1+r i=(W i).1+1 by have:=hOne i;omega]
    exact (h i).2.2.2.2.2.1.2.1.2.1
  rcases every_even_or_odd j with ⟨v,rfl⟩|⟨v,rfl⟩
  · cases v with
    | zero => simp at hj
    | succ v =>
      have hA:Disjoint (closure (Y ((V v).1+r v+t v+1)))
          (ActualPuzzlePullbackRecurrence.completeRaySet hd C.Ca.a
            (ActualPuzzlePullbackRecurrence.pulledPhases d ((V v).1+r v+t v)
              (ActualSatellitePortraitCard.actualLandedPhases d hd C.Ca.a (C.Ca.J C.x)))):=by
        have hAeq:(V (v+1)).1=(V v).1+r v+t v:=by rw [hTwo,hOne]
        simpa only [hAeq,Y] using (V (v+1)).2.avoidA
      have hHitA:criticalOrbit d C.Ca.a (r (v+1))∈Y ((V v).1+r v+t v+1):=by
        rw [←show (V (v+1)).1+1=(V v).1+r v+t v+1 by rw [hTwo,hOne]]
        exact hRet (v+1)
      have hFirstA(i:ℕ)(hi:0 < i)(hir:i < r (v+1)):
          criticalOrbit d C.Ca.a i∉Y ((V v).1+r v+t v+1):=by
        rw [←show (V (v+1)).1+1=(V v).1+r v+t v+1 by rw [hTwo,hOne]]
        exact hFirst (v+1) i hi hir
      obtain ⟨L,L',hLV,hLU,hL'V,hL'U,hLSub,hCl,hImg,hImg',_,_⟩:=
        actual_kl_king_first_child_castle_extension hd (h v).1 (V v).2.ha (V v).2.hx (V v).2.hR (V v).2.avoidA
          (hRet v) (hFirst v) (h v).2.1 (h v).2.2.1 (hCentral v) (hExit v) (hLater v) (hHit v)
          hA (show 0 < r (v+1) by have:=(h (v+1)).1;omega) hHitA hFirstA
      rw [(htime (v+1)).1,(henl v).2,(hdp (v+1)).1]
      have he:(V (v+1)).1+1=(V v).1+r v+t v+1:=by rw [hTwo,hOne]
      rw [he]
      exact ⟨L,L',hLV,hLU,hL'V,hL'U,hCl,hImg,hImg'⟩
  · obtain ⟨s,hs,hst,hBefore,LΔ,Lhat,LA,hΔV,hhatV,hAV,hΔU,hhatU,hAU,hΔComp,hhatSub,hAComp,hAΔ,
        hΔImg,hhatImg,hAImg,hΔDegree,hhatDegree,hADeg⟩:=
      actual_kl_king_apartment_and_buffer hd (h v).1 (V v).2.ha (V v).2.hx (V v).2.hR (V v).2.avoidA
        (hRet v) (hFirst v) (h v).2.1 (h v).2.2.1 (hCentral v) (hExitV v) (hExit v) (hLater v) (hHit v)
    rw [(htime v).2,(henl v).1,(hdp v).2]
    have he:(W v).1+1=(V v).1+1+r v:=by have:=hOne v;omega
    rw [he]
    exact ⟨Lhat,LA,hhatV.trans hΔV,hhatU,hAV,hAU,hAComp,hhatImg,hAImg⟩

end GeneralMultibrot.ActualKLExtendedLittleReturnPair

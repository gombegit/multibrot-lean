/-
Actual literal-dynasty enlargement geometry: every positive
alternating target enlargement is a true older shielded
central puzzle disk, strictly bigger than the corresponding
E-piece, and lies at least as deep as each earlier required W.
-/
module
public import GeneralMultibrot.ActualKLAllDynastyTelescopes
public import GeneralMultibrot.ActualKLKingBuffers

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualKLAllDynastyTelescopes GeneralMultibrot.ActualKLDynastyNest
open GeneralMultibrot.ActualKLKingBuffers GeneralMultibrot.ActualPairedModifiedNest
open GeneralMultibrot.ActualPrimitivePrincipalCensus GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPuzzlePullbackRecurrence
namespace GeneralMultibrot.ActualKLEnlargementGeometry
set_option maxHeartbeats 5000000

theorem actual_kl_enlarged_target_geometry {d n:ℕ} (hd:2 ≤ d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    {V W:ℕ→PrincipalState C R R'} {r k t depth enlargement time:ℕ→ℕ}
    (h:∀i:ℕ,PairedKLDynastyStep (V i) (W i) (V (i+1)) (r i) (k i) (t i))
    (hdp:∀i,depth (2*i)=(V i).1+1∧depth (2*i+1)=(W i).1+1)
    (he0:enlargement 0=(V 0).1+1)
    (henl:∀i,enlargement (2*i+1)=(V i).1+1∧enlargement (2*(i+1))=(V i).1+r i*k i+1)
    (htime:∀i,time (2*i)=r i∧time (2*i+1)=t i)
    (hD:∀i,depth (i+1)=depth i+time i):
    (∀j:ℕ,0 < j→∃e0:ℕ,enlargement j=e0+1∧enlargement j < depth j∧
      Disjoint (closure (centralPiece hd C.Ca.a (C.Ca.J C.x) R (e0+1)))
        (completeRaySet hd C.Ca.a (pulledPhases d e0 (actualLandedPhases d hd C.Ca.a (C.Ca.J C.x)))))∧
    (∀u j:ℕ,2*u+2 ≤ j→depth (2*u+1) ≤ enlargement j):=by
  let Y:=centralPiece hd C.Ca.a (C.Ca.J C.x) R
  have hMono:Monotone depth:=monotone_nat_of_le_succ (fun i=>by rw [hD];omega)
  have hW(i:ℕ):(W i).1=(V i).1+r i:=(h i).2.2.2.2.1.1
  have hA(i:ℕ):(V (i+1)).1=(W i).1+t i:=(h i).2.2.2.2.2.1.1
  have hCastSh(i:ℕ):Disjoint (closure (Y ((V i).1+r i*k i+1)))
      (completeRaySet hd C.Ca.a (pulledPhases d ((V i).1+r i*k i)
        (actualLandedPhases d hd C.Ca.a (C.Ca.J C.x)))):=by
    have he:(W i).1+1=(V i).1+1+r i:=by have:=hW i;omega
    have hRet:criticalOrbit d C.Ca.a (r i)∈Y ((V i).1+1):=(h i).2.2.2.1.1
    have hFirst(j:ℕ)(hj:0 < j)(hjr:j < r i):criticalOrbit d C.Ca.a j∉Y ((V i).1+1):=
      ((h i).2.2.2.1.2.2 j hj hjr).1
    have hCent(j:ℕ)(hj:j < k i):criticalOrbit d C.Ca.a (r i*j)∈Y ((V i).1+1+r i):=
      he ▸ ((h i).2.2.2.2.2.2.1 j hj).1
    exact actual_kl_cascade_shields hd (show 0 < r i by have:=(h i).1;omega)
      (V i).2.ha (V i).2.hx (V i).2.hR (V i).2.avoidA hRet hFirst hCent (k i) le_rfl
  refine ⟨?_,?_⟩
  · intro j hj
    rcases every_even_or_odd j with ⟨u,rfl⟩|⟨u,rfl⟩
    · cases u with
      | zero => simp at hj
      | succ v =>
        refine ⟨(V v).1+r v*k v,(henl v).2,?_,hCastSh v⟩
        rw [(henl v).2,(hdp (v+1)).1]
        have h1:=hW v
        have h2:=hA v
        have h3:r v*k v < t v:=(h v).2.2.1
        omega
    · refine ⟨(V u).1,(henl u).1,?_,(V u).2.avoidA⟩
      rw [(henl u).1,(hdp u).2]
      have h1:=hW u
      have h2:2 ≤ r u:=(h u).1
      omega
  · intro u j hj
    rcases every_even_or_odd j with ⟨v,rfl⟩|⟨v,rfl⟩
    · cases v with
      | zero => omega
      | succ w =>
        rw [(henl w).2]
        have hEarlier:depth (2*u+1)≤depth (2*w+1):=hMono (by omega)
        rw [(hdp w).2] at hEarlier
        have hKr:r w≤r w*k w:=Nat.le_mul_of_pos_right _ (h w).2.1
        have h1:=hW w
        omega
    · rw [(henl v).1,←(hdp v).1]
      exact hMono (by omega)

end GeneralMultibrot.ActualKLEnlargementGeometry

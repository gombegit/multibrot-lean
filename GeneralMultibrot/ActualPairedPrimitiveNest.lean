/-
The true paired primitive principal nest: common first-return times
at every shielded actual depth, genuine compactly nested degree-d
central PL branches, and simultaneous trapping of zero. If trapped,
the actual little Julia phase sets are pairwise disjoint (primitive),
by intermediate first-return images avoiding the closure of the
target. This is dynamical/combinatorial, not modulus growth.
-/
module
public import GeneralMultibrot.ActualPrimitiveNestCutAvoidance

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualNiceFirstReturnBranches
open GeneralMultibrot.ActualPrimitiveNestCutAvoidance GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualPuzzleDomainMapping GeneralMultibrot.ActualRelativeFirstKingdom
open GeneralMultibrot.ActualCommonYoccozItinerary
namespace GeneralMultibrot.ActualPairedPrimitiveNest
set_option maxHeartbeats 3500000

/-- Exact primitive phase disjointness for a true central first-return
PL restriction whose initial critical point is trapped, because all
its intermediate images lie strictly outside the old target. -/
theorem actual_primitive_first_return_little_phases_disjoint {d r:ℕ} (hd:2≤d) (hr:0 < r)
    {c:ℂ} (L:LittleReturn d c r)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[r]) ⁻¹' L.V) 0)
    (hVb:Bornology.IsBounded L.V) (h0:(0 : ℂ)∈L.U)
    (hNice:∀k:ℕ,Disjoint ((criticalIter d c)^[k] '' frontier L.V) L.V)
    (hFirst:∀i:ℕ,0 < i→i < r→criticalOrbit d c i∉L.V):
    ∀i < r,∀j < r,i≠j→Disjoint ((criticalIter d c)^[i] '' littleFill L) ((criticalIter d c)^[j] '' littleFill L):=by
  let f:=criticalIter d c
  let K:=littleFill L
  have h0V:(0 : ℂ)∈L.V:=L.closureIn (subset_closure h0)
  have hRet:f^[r] 0∈L.V:=L.maps h0
  have hAvoid:= (actual_nice_first_return_component hd hr c L.Vopen hVb hNice h0V hRet hFirst).2
  have hInner:K⊆L.U:=littleFill_subset_U L
  have hOut(i:ℕ)(hi:0 < i)(hir:i < r):f^[i] '' K⊆(closure L.V)ᶜ:=by
    intro z hz
    have he:z∈f^[i] '' connectedComponentIn (f^[r] ⁻¹' L.V) 0:=
      image_mono (hU ▸ hInner : K⊆connectedComponentIn (f^[r] ⁻¹' L.V) 0) hz
    exact hAvoid i hi hir he
  have hK:K⊆L.V:=hInner.trans (subset_closure.trans L.closureIn)
  have main(i j:ℕ)(hij:i < j)(hjr:j < r):Disjoint (f^[i] '' K) (f^[j] '' K):=by
    apply disjoint_left.2
    rintro w ⟨z,hz,he⟩ ⟨z',hz',he'⟩
    have hir:i≤r:=hij.le.trans hjr.le
    have h1:f^[r-i] w∈K:=by
      rw [←he,←iterate_add_apply,Nat.sub_add_cancel hir]
      exact littleFill_return_invariant L hz
    have hEq:(r-i)+j=(j-i)+r:=by omega
    have h2:f^[r-i] w∈f^[j-i] '' K:=by
      rw [←he',←iterate_add_apply,hEq,iterate_add_apply]
      exact mem_image_of_mem _ (littleFill_return_invariant L hz')
    exact hOut (j-i) (by omega) (by omega) h2 (subset_closure (hK h1))
  intro i hi j hj hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact main i j h hj
  · exact (main j i h hi).symm

/-- First-return primitive PL branch data at two genuine model puzzle
pieces, retaining immediate-shallower cut avoidance for recursion. -/
structure PrimitiveNestPair {d:ℕ} (hd:2≤d) (a b x y:ℂ) (R S:ℝ) (n:ℕ) where
  ha : a∈RepellingInfinite d
  hb : b∈RepellingInfinite d
  hx : ExactPeriodicPoint d a x 1
  hy : ExactPeriodicPoint d b y 1
  hR : 0<R
  hS : 0<S
  tableau : ∀m k l:ℕ,
    criticalOrbit d a l∈connectedComponentIn (puzzleRegion hd a
      (pulledPhases d m (actualLandedPhases d hd a x)) (R/(d:ℝ)^m)) (criticalOrbit d a k)↔
    criticalOrbit d b l∈connectedComponentIn (puzzleRegion hd b
      (pulledPhases d m (actualLandedPhases d hd b y)) (S/(d:ℝ)^m)) (criticalOrbit d b k)
  avoidA : Disjoint (closure (centralPiece hd a x R (n+1))) (completeRaySet hd a (pulledPhases d n (actualLandedPhases d hd a x)))
  avoidB : Disjoint (closure (centralPiece hd b y S (n+1))) (completeRaySet hd b (pulledPhases d n (actualLandedPhases d hd b y)))

theorem actual_paired_primitive_nest_step {d n:ℕ} (hd:2≤d) {a b x y:ℂ} {R S:ℝ}
    (T:PrimitiveNestPair hd a b x y R S n):
    ((∀r:ℕ,0 < r→criticalOrbit d a r∉centralPiece hd a x R (n+1))∧
     (∀r:ℕ,0 < r→criticalOrbit d b r∉centralPiece hd b y S (n+1)))∨
    ∃r:ℕ,0 < r∧∃La:LittleReturn d a r,∃Lb:LittleReturn d b r,
      La.V=centralPiece hd a x R (n+1)∧Lb.V=centralPiece hd b y S (n+1)∧
      La.U=centralPiece hd a x R (n+1+r)∧Lb.U=centralPiece hd b y S (n+1+r)∧
      La.U=connectedComponentIn (((criticalIter d a)^[r]) ⁻¹' La.V) 0∧
      Lb.U=connectedComponentIn (((criticalIter d b)^[r]) ⁻¹' Lb.V) 0∧
      IsPreconnected La.V∧Bornology.IsBounded La.V∧IsPreconnected La.Vᶜ∧
      IsPreconnected Lb.V∧Bornology.IsBounded Lb.V∧IsPreconnected Lb.Vᶜ∧
      (∀z∈La.U,∀ i:ℕ, 0 < i→i < r→(criticalIter d a)^[i] z≠0)∧
      (∀z∈Lb.U,∀ i:ℕ, 0 < i→i < r→(criticalIter d b)^[i] z≠0)∧
      ((0 : ℂ)∈littleFill La↔(0 : ℂ)∈littleFill Lb)∧
      Nonempty (PrimitiveNestPair hd a b x y R S (n+r)) :=by
  classical
  have hTab(m j:ℕ):criticalOrbit d a j∈centralPiece hd a x R m↔criticalOrbit d b j∈centralPiece hd b y S m:=by
    simpa only [centralPiece,criticalOrbit_zero] using T.tableau m 0 j
  by_cases hExists:∃r:ℕ,0 < r∧criticalOrbit d a r∈centralPiece hd a x R (n+1)
  · let r:=Nat.find hExists
    have hr:0 < r:=(Nat.find_spec hExists).1
    have hRetA:criticalOrbit d a r∈centralPiece hd a x R (n+1):=(Nat.find_spec hExists).2
    have hRetB:criticalOrbit d b r∈centralPiece hd b y S (n+1):=(hTab (n+1) r).1 hRetA
    have hFirstA(i:ℕ)(hi:0 < i)(hir:i < r):criticalOrbit d a i∉centralPiece hd a x R (n+1):=fun h=>
      (not_le_of_gt hir) (Nat.find_min' hExists ⟨hi,h⟩)
    have hFirstB(i:ℕ)(hi:0 < i)(hir:i < r):criticalOrbit d b i∉centralPiece hd b y S (n+1):=fun h=>
      hFirstA i hi hir ((hTab (n+1) i).2 h)
    obtain ⟨La,hVa,hUa,hUaEq,hVaC,hVaB,hVaF,hSkipA,hAvoidA⟩:=
      actual_primitive_central_first_return_branch hd hr T.ha T.hx T.hR T.avoidA hRetA hFirstA
    obtain ⟨Lb,hVb,hUb,hUbEq,hVbC,hVbB,hVbF,hSkipB,hAvoidB⟩:=
      actual_primitive_central_first_return_branch hd hr T.hb T.hy T.hS T.avoidB hRetB hFirstB
    have hNextA:La.U=centralPiece hd a x R (n+r+1):=by rw [hUa,show n+1+r=n+r+1 by omega]
    have hNextB:Lb.U=centralPiece hd b y S (n+r+1):=by rw [hUb,show n+1+r=n+r+1 by omega]
    have hTrap:((0 : ℂ)∈littleFill La↔(0 : ℂ)∈littleFill Lb):=by
      change (∀j:ℕ,((criticalIter d a)^[r])^[j] 0∈La.U)↔(∀j:ℕ,((criticalIter d b)^[r])^[j] 0∈Lb.U)
      simp only [←iterate_mul,hUa,hUb]
      constructor
      · intro h j
        exact (hTab (n+1+r) (r*j)).1 (h j)
      · intro h j
        exact (hTab (n+1+r) (r*j)).2 (h j)
    refine Or.inr ⟨r,hr,La,Lb,hVa,hVb,hUa,hUb,hUaEq,hUbEq,hVaC,hVaB,hVaF,hVbC,hVbB,hVbF,hSkipA,hSkipB,hTrap,?_⟩
    exact ⟨⟨T.ha,T.hb,T.hx,T.hy,T.hR,T.hS,T.tableau,hNextA ▸ hAvoidA,hNextB ▸ hAvoidB⟩⟩
  · refine Or.inl ⟨fun r hr h=>hExists ⟨r,hr,h⟩,fun r hr h=>?_⟩
    exact hExists ⟨r,hr,(hTab (n+1) r).2 h⟩

end GeneralMultibrot.ActualPairedPrimitiveNest

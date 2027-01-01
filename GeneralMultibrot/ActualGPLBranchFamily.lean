/-
Actual generalized polynomial-like first return of a unicritical
polynomial to a shielded critical puzzle piece. This is the true
countable branch family, not a symbolic list of possible returns.
-/
module
public import GeneralMultibrot.ActualShieldedGPLBranches

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualShieldedGPLBranches GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.ActualPrimitiveNestCutAvoidance GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.DynamicalRays GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualSatellitePortraitCard
namespace GeneralMultibrot.ActualGPLBranchFamily
set_option maxHeartbeats 5000000

def actualFirstReturns (d:ℕ) (c:ℂ) (V:Set ℂ):Set (ℕ×Set ℂ):=
  {p | 0 < p.1 ∧ ∃x∈V,(criticalIter d c)^[p.1] x∈V ∧
    (∀i:ℕ,0 < i→i < p.1→(criticalIter d c)^[i] x∉V)∧
    p.2=connectedComponentIn (((criticalIter d c)^[p.1]) ⁻¹' V) x}

/-- Every true branch is an actual proper degree-one or degree-d
Jordan-disk restriction, with open interior and closed source inside V. -/
def genuineBranch (d:ℕ) (c:ℂ) (V:Set ℂ) (p:ℕ×Set ℂ):Prop:=
  TauCeti.IsJordanDomain p.2∧closure p.2⊆V∧
  (criticalIter d c)^[p.1] '' p.2=V∧
  (∀z∈p.2,∀i:ℕ,0 < i→i < p.1→(criticalIter d c)^[i] z∉closure V)∧
  (∀D:Set ℂ,IsCompact D→D⊆V→IsCompact (p.2∩((criticalIter d c)^[p.1]) ⁻¹' D))∧
  (0∉p.2→BijOn ((criticalIter d c)^[p.1]) p.2 V)∧
  (0∈p.2→∀w∈V,w≠criticalOrbit d c p.1→Nat.card {z:ℂ//z∈p.2∧(criticalIter d c)^[p.1] z=w}=d)

theorem actual_first_return_family {d n:ℕ} (hd:2≤d)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    (hDiv:∃u∈actualLandedPhases d hd c b,∃v∈actualLandedPhases d hd c b,u≠v)
    {R:ℝ} (hR:0 < R)
    (hShield:Disjoint (closure (centralPiece hd c b R (n+1)))
      (completeRaySet hd c (pulledPhases d n (actualLandedPhases d hd c b)))):
    let V:=centralPiece hd c b R (n+1)
    let B:=actualFirstReturns d c V
    (∀p∈B,genuineBranch d c V p)∧B.PairwiseDisjoint (fun p=>closure p.2)∧B.Countable∧
    ((⋃p∈B,p.2)={z∈V | ∃i:ℕ,0 < i∧(criticalIter d c)^[i] z∈V})∧
    (∀p∈B,∀q∈B,(0:ℂ)∈p.2→(0:ℂ)∈q.2→p=q) :=by
  classical
  let V:=centralPiece hd c b R (n+1)
  let f:=criticalIter d c
  let B:=actualFirstReturns d c V
  have hProps:∀p∈B,genuineBranch d c V p:=by
    rintro ⟨r,U⟩ ⟨hr,x,hx,hxR,hxF,hU⟩
    dsimp at hU
    subst U
    obtain ⟨_,hJ,hCl,_,_,hImg,hSkip,hProp,hInj,hDeg⟩:=
      actual_shielded_first_return_branch hd hr hc hb hDiv hR hShield hx hxR hxF
    exact ⟨hJ,hCl,hImg,hSkip,hProp,hInj,hDeg⟩
  have hDis:B.PairwiseDisjoint (fun p=>closure p.2):=by
    rintro ⟨r,U⟩ ⟨hr,x,hx,hxr,hxf,hU⟩ ⟨s,W⟩ ⟨hs,y,hy,hys,hyf,hW⟩ hne
    dsimp at hU hW
    subst U
    subst W
    have hCompNe:connectedComponentIn (f^[r] ⁻¹' V) x≠connectedComponentIn (f^[s] ⁻¹' V) y:=by
      intro he
      have hxmem:x∈connectedComponentIn (f^[r] ⁻¹' V) x:=mem_connectedComponentIn hxr
      have hymem:y∈connectedComponentIn (f^[s] ⁻¹' V) y:=mem_connectedComponentIn hys
      have hPropsX:=hProps (r,connectedComponentIn (f^[r] ⁻¹' V) x) ⟨hr,x,hx,hxr,hxf,rfl⟩
      have hPropsY:=hProps (s,connectedComponentIn (f^[s] ⁻¹' V) y) ⟨hs,y,hy,hys,hyf,rfl⟩
      rcases lt_trichotomy r s with h|h|h
      · exact hPropsY.2.2.2.1 x (he ▸ hxmem) r hr h (subset_closure hxr)
      · exact hne (Prod.ext h he)
      · exact hPropsX.2.2.2.1 y (he.symm ▸ hymem) s hs h (subset_closure hys)
    exact actual_shielded_first_return_closures_disjoint hd hr hs hc hb hDiv hR hShield hx hy hxr hys hxf hyf hCompNe
  have hPair:B.PairwiseDisjoint Prod.snd:=fun p hp q hq hn=>
    (hDis hp hq hn).mono subset_closure subset_closure
  have hCount:B.Countable:=by
    apply hPair.countable_of_isOpen
    · exact fun p hp=>(hProps p hp).1.isOpen
    · intro p hp
      obtain ⟨r,x,hx,hxR,hxF,hEq⟩:=hp
      exact ⟨x,hEq.symm ▸ mem_connectedComponentIn hxR⟩
  refine ⟨hProps,hDis,hCount,?_,?_⟩
  · ext z
    simp only [mem_iUnion,exists_prop,mem_ofPred_eq]
    constructor
    · rintro ⟨p,hp,hz⟩
      have hP:=hProps p hp
      have hRet:f^[p.1] z∈V:=by rw [←hP.2.2.1];exact ⟨z,hz,rfl⟩
      exact ⟨hP.2.1 (subset_closure hz),p.1,hp.1,hRet⟩
    · rintro ⟨hz,hEx⟩
      let r:=Nat.find hEx
      have hr:0 < r:=(Nat.find_spec hEx).1
      have hRet:f^[r] z∈V:=(Nat.find_spec hEx).2
      have hFirst(i:ℕ)(hi:0 < i)(hir:i < r):f^[i] z∉V:=
        fun h=>(not_le_of_gt hir) (Nat.find_min' hEx ⟨hi,h⟩)
      exact ⟨(r,connectedComponentIn (f^[r] ⁻¹' V) z),⟨hr,z,hz,hRet,hFirst,rfl⟩,mem_connectedComponentIn hRet⟩
  · intro p hp q hq h0p h0q
    by_contra hne
    exact disjoint_left.1 (hPair hp hq hne) h0p h0q

end GeneralMultibrot.ActualGPLBranchFamily

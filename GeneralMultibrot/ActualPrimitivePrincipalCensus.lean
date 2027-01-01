/-
Actual finite/nonreturn/infinite principal-nest alternative for a
fixed pair of genuine shared model charts. Central stages are
strictly shielded; minimal positive return times agree. A trapped
stage gives a true primitive new original tracked return, not a
hypothetic symbolic return. Otherwise the nest deepens.
-/
module
public import GeneralMultibrot.ActualSharedRelativeMixedEntry

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPrimitiveLiftTrackedReturn
open GeneralMultibrot.ActualPrimitiveSmallCap GeneralMultibrot.ActualPairedPrimitiveNest
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualEventualMarkedSurvivorTransfer
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualPrimitiveNestCutAvoidance GeneralMultibrot.ActualPairedPrimitiveLift
open GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualPrimitivePrincipalCensus
set_option maxHeartbeats 4000000

/-- A witness of the actual primitive new absolute return. -/
structure PrimitiveLiftData {d n s:ℕ} {hd:2≤d} {a b:ℂ}
    {S:StrongPairedReturn d hd a b n} (C:SharedRelativeCharts S) where
  new : StrongPairedReturn d hd a b (n*s)
  nestA : littleFill new.base.left.L⊆littleFill S.base.left.L
  nestB : littleFill new.base.right.L⊆littleFill S.base.right.L
  Na : LittleReturn d C.Ca.a s
  Nb : LittleReturn d C.Cb.a s
  zeroA : (0:ℂ)∈littleFill Na
  zeroB : (0:ℂ)∈littleFill Nb
  imageA : C.Ca.J '' littleFill new.base.left.L=littleFill Na
  imageB : C.Cb.J '' littleFill new.base.right.L=littleFill Nb
  primitiveA : ∀i < s,∀j < s,i≠j→Disjoint ((criticalIter d C.Ca.a)^[i] '' littleFill Na)
    ((criticalIter d C.Ca.a)^[j] '' littleFill Na)
  primitiveB : ∀i < s,∀j < s,i≠j→Disjoint ((criticalIter d C.Cb.a)^[i] '' littleFill Nb)
    ((criticalIter d C.Cb.a)^[j] '' littleFill Nb)

def PrincipalState {d n:ℕ} {hd:2≤d} {a b:ℂ}
    {S:StrongPairedReturn d hd a b n} (C:SharedRelativeCharts S) (R R':ℝ) :=
  {k:ℕ | PrimitiveNestPair hd C.Ca.a C.Cb.a (C.Ca.J C.x) (C.Cb.J C.y) R R' k}

def NoReturnAt {d n:ℕ} {hd:2≤d} {a b:ℂ}
    {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    (T:PrincipalState C R R'):Prop :=
  (∀r:ℕ,0 < r→criticalOrbit d C.Ca.a r∉centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+1))∧
  (∀r:ℕ,0 < r→criticalOrbit d C.Cb.a r∉centralPiece hd C.Cb.a (C.Cb.J C.y) R' (T.1+1))

def SharedMinimalReturn {d n:ℕ} {hd:2≤d} {a b:ℂ}
    {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    (T:PrincipalState C R R') (r:ℕ):Prop :=
  criticalOrbit d C.Ca.a r∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+1)∧
  criticalOrbit d C.Cb.a r∈centralPiece hd C.Cb.a (C.Cb.J C.y) R' (T.1+1)∧
  (∀i:ℕ,0 < i→i < r→criticalOrbit d C.Ca.a i∉centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+1)∧
    criticalOrbit d C.Cb.a i∉centralPiece hd C.Cb.a (C.Cb.J C.y) R' (T.1+1))

def SharedTrapped {d n:ℕ} {hd:2≤d} {a b:ℂ}
    {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    (T:PrincipalState C R R') (r:ℕ):Prop :=
  (∀j:ℕ,criticalOrbit d C.Ca.a (r*j)∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+1+r))∧
  (∀j:ℕ,criticalOrbit d C.Cb.a (r*j)∈centralPiece hd C.Cb.a (C.Cb.J C.y) R' (T.1+1+r))

def PrincipalStop {d n:ℕ} {hd:2≤d} {a b:ℂ}
    {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    (T:PrincipalState C R R'):Prop :=
  NoReturnAt T∨∃r:ℕ,2≤r∧SharedMinimalReturn T r∧SharedTrapped T r∧Nonempty (PrimitiveLiftData (s:=r) C)

def PrincipalNext {d n:ℕ} {hd:2≤d} {a b:ℂ}
    {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    (T T':PrincipalState C R R'):Prop :=
  ∃r:ℕ,2≤r∧T'.1=T.1+r∧SharedMinimalReturn T r∧¬SharedTrapped T r

theorem actual_principal_stage_stop_or_next {d n:ℕ} (hd:2≤d)
    {a b:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    (T:PrincipalState C R R'):
    PrincipalStop T∨∃T':PrincipalState C R R',PrincipalNext T T':=by
  classical
  have hTab(m j:ℕ):
      criticalOrbit d C.Ca.a j∈centralPiece hd C.Ca.a (C.Ca.J C.x) R m↔
      criticalOrbit d C.Cb.a j∈centralPiece hd C.Cb.a (C.Cb.J C.y) R' m:=by
    simpa only [centralPiece,criticalOrbit_zero] using T.2.tableau m 0 j
  by_cases ex:∃r:ℕ,0 < r∧criticalOrbit d C.Ca.a r∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+1)
  · let r:=Nat.find ex
    have hr0:0 < r:=(Nat.find_spec ex).1
    have hRA:criticalOrbit d C.Ca.a r∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+1):=(Nat.find_spec ex).2
    have hRB:=(hTab (T.1+1) r).1 hRA
    have hr:2≤r:=by
      by_contra! h
      have he:r=1:=by omega
      rw [he] at hRA
      exact actual_critical_value_outside_all_central_pieces hd C.Ca.ha C.hxMod C.hDivA T.2.hR _ hRA
    have hFA(i:ℕ)(hi:0 < i)(hir:i < r):criticalOrbit d C.Ca.a i∉centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+1):=
      fun h=>(not_le_of_gt hir) (Nat.find_min' ex ⟨hi,h⟩)
    have hFB(i:ℕ)(hi:0 < i)(hir:i < r):criticalOrbit d C.Cb.a i∉centralPiece hd C.Cb.a (C.Cb.J C.y) R' (T.1+1):=
      fun h=>hFA i hi hir ((hTab (T.1+1) i).2 h)
    have hMin:SharedMinimalReturn T r:=⟨hRA,hRB,fun i hi hir=>⟨hFA i hi hir,hFB i hi hir⟩⟩
    by_cases hTrap:SharedTrapped T r
    · obtain ⟨Tnew,hA,hB,Na,Nb,h0A,h0B,hImgA,hImgB,hPrimA,hPrimB⟩:=
        actual_paired_trapped_primitive_lift hd hr ha hb hCut C T.2.hR T.2.hS T.2.avoidA T.2.avoidB hRA hFA hTrap.1
      exact Or.inl (Or.inr ⟨r,hr,hMin,hTrap,⟨⟨Tnew,hA,hB,Na,Nb,h0A,h0B,hImgA,hImgB,hPrimA,hPrimB⟩⟩⟩)
    · obtain ⟨La,hVA,hUA,hEqA,hCA,hBA,hFullA,hSkipA,hAvoidA⟩:=
        actual_primitive_central_first_return_branch hd hr0 T.2.ha T.2.hx T.2.hR T.2.avoidA hRA hFA
      obtain ⟨Lb,hVB,hUB,hEqB,hCB,hBB,hFullB,hSkipB,hAvoidB⟩:=
        actual_primitive_central_first_return_branch hd hr0 T.2.hb T.2.hy T.2.hS T.2.avoidB hRB hFB
      have eA:La.U=centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+r+1):=by rw [hUA,show T.1+1+r=T.1+r+1 by omega]
      have eB:Lb.U=centralPiece hd C.Cb.a (C.Cb.J C.y) R' (T.1+r+1):=by rw [hUB,show T.1+1+r=T.1+r+1 by omega]
      let T':PrincipalState C R R':=⟨T.1+r,⟨T.2.ha,T.2.hb,T.2.hx,T.2.hy,T.2.hR,T.2.hS,T.2.tableau,eA ▸ hAvoidA,eB ▸ hAvoidB⟩⟩
      exact Or.inr ⟨T',r,hr,rfl,hMin,hTrap⟩
  · exact Or.inl (Or.inl ⟨fun r hr h=>ex ⟨r,hr,h⟩,fun r hr h=>ex ⟨r,hr,(hTab (T.1+1) r).2 h⟩⟩)

/-- Actual consecutive primitive stages only advance to deeper
physical puzzle pieces with strict compact containment. -/
theorem actual_principal_next_strict_compact {d n:ℕ} (hd:2≤d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    {T T':PrincipalState C R R'} (hNext:PrincipalNext T T'):
    closure (centralPiece hd C.Ca.a (C.Ca.J C.x) R (T'.1+1))⊆centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+1)∧
    closure (centralPiece hd C.Cb.a (C.Cb.J C.y) R' (T'.1+1))⊆centralPiece hd C.Cb.a (C.Cb.J C.y) R' (T.1+1):=by
  obtain ⟨r,hr,hDepth,hMin,hNotTrap⟩:=hNext
  obtain ⟨La,hVa,hUa,hEa,hCa,hBa,hFa,hSa,hAa⟩:=
    actual_primitive_central_first_return_branch hd (show 0 < r by omega) T.2.ha T.2.hx T.2.hR T.2.avoidA
      hMin.1 (fun i hi hir=>(hMin.2.2 i hi hir).1)
  obtain ⟨Lb,hVb,hUb,hEb,hCb,hBb,hFb,hSb,hAb⟩:=
    actual_primitive_central_first_return_branch hd (show 0 < r by omega) T.2.hb T.2.hy T.2.hS T.2.avoidB
      hMin.2.1 (fun i hi hir=>(hMin.2.2 i hi hir).2)
  rw [hDepth,show T.1+r+1=T.1+1+r by omega,←hUa,←hUb,←hVa,←hVb]
  exact ⟨La.closureIn,Lb.closureIn⟩

/-- Finite stopping or an actual infinite primitive principal-nest
chain. This makes the remaining analytic rigidity obligations precise. -/
theorem actual_principal_census {d n:ℕ} (hd:2≤d)
    {a b:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    (T:PrincipalState C R R'):
    (∃m:ℕ,∃V:ℕ→PrincipalState C R R',V 0=T∧(∀i < m,PrincipalNext (V i) (V (i+1)))∧PrincipalStop (V m))∨
    (∃V:ℕ→PrincipalState C R R',V 0=T∧(∀i:ℕ,PrincipalNext (V i) (V (i+1)))∧∀i:ℕ,T.1+2*i≤(V i).1):=by
  classical
  let next(A:PrincipalState C R R') : PrincipalState C R R':=
    if h:PrincipalStop A then A else Classical.choose ((actual_principal_stage_stop_or_next hd ha hb hCut A).resolve_left h)
  let V:ℕ→PrincipalState C R R':=fun i=>next^[i] T
  have hV0:V 0=T:=rfl
  have hStep(i:ℕ)(h:¬PrincipalStop (V i)):PrincipalNext (V i) (V (i+1)):=by
    have he:V (i+1)=next (V i):=by simp only [V,iterate_succ_apply']
    rw [he]
    simpa only [next,dif_neg h] using Classical.choose_spec ((actual_principal_stage_stop_or_next hd ha hb hCut (V i)).resolve_left h)
  by_cases h:∃i:ℕ,PrincipalStop (V i)
  · let m:=Nat.find h
    exact Or.inl ⟨m,V,hV0,fun i hi=>hStep i (fun he=>(not_le_of_gt hi) (Nat.find_min' h he)),Nat.find_spec h⟩
  · have hN(i:ℕ):PrincipalNext (V i) (V (i+1)):=hStep i (fun e=>h ⟨i,e⟩)
    refine Or.inr ⟨V,hV0,hN,?_⟩
    intro i
    induction i with
    | zero=>simp [hV0]
    | succ i ih=>
      obtain ⟨r,hr,he,_,_⟩:=hN i
      omega

end GeneralMultibrot.ActualPrimitivePrincipalCensus

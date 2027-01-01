/-
Actual synchronized favorite nests for the AKLS general-degree
nonrenormalizable recurrent branch. Every Q/P pair is a real central
first return and every next Q is the true first return to P after
the first exit, a good degree-d child with compact nesting and a
new immediate shallower cut shield.
-/
module
public import GeneralMultibrot.ActualFavoriteChild

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.ActualPrimitiveTableauCensus GeneralMultibrot.ActualPrimitiveNestCutAvoidance
open GeneralMultibrot.ActualShieldedChildBranch GeneralMultibrot.ActualPairedPrimitiveNest
open GeneralMultibrot.ActualFavoriteChild GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualPairedFavoriteNest
set_option maxHeartbeats 4000000

/-- A shielded actual central deeper child is compactly inside every
strictly shallower central piece between it and its original target. -/
theorem actual_shielded_child_compact_in_intermediate {d m j:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1) {R:ℝ} (hR:0 < R) (hjm:j≤m)
    (hShield:Disjoint (closure (centralPiece hd c b R (m+1)))
      (completeRaySet hd c (pulledPhases d m (actualLandedPhases d hd c b)))):
    closure (centralPiece hd c b R (m+1))⊆centralPiece hd c b R j:=by
  let Θ:=actualLandedPhases d hd c b
  let U:=centralPiece hd c b R (m+1)
  let V:=centralPiece hd c b R j
  let B:=puzzleRegion hd c (pulledPhases d j Θ) (R/(d:ℝ)^j)
  have hForward:MapsTo (fun u:ℂ=>u^d) Θ Θ:=by
    intro u hu
    have he:=image_ray_lands hd (globalChart d hd) hc.1 hu.1 1 hu.2
    rw [pow_one,hb.periodic.2] at he
    exact ⟨by simp [norm_pow,hu.1],he⟩
  have hCutSub:completeRaySet hd c (pulledPhases d j Θ)⊆completeRaySet hd c (pulledPhases d m Θ):=by
    rintro z ⟨u,hu,hz⟩
    exact ⟨u,pulledPhases_mono_depth d hForward hjm hu,hz⟩
  have hFin:Θ.Finite:=ActualRelativeFirstKingdom.actual_fixed_full_portrait_finite hd hc hb
  have hLand(u:ℂ)(hu:u∈pulledPhases d j Θ):∃z:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 z):=
    ActualCommonYoccozItinerary.pulled_initial_portrait_lands hd hc.1 hu
  have hBo:IsOpen B:=(ActualPuzzleDomainMapping.actual_puzzle_region_open_bounded hd hc.1
    (pulledPhases_finite hd hFin) (fun _ hu=>hu.1) hLand (R/(d:ℝ)^j)).1
  have hNest:U⊆V:=actual_fixed_central_piece_antitone hd hc.1 hb hR (by omega)
  have hCap:R/(d:ℝ)^(m+1)<R/(d:ℝ)^j:=by
    have hdR:1<(d:ℝ):=by exact_mod_cast (show 1 < d by omega)
    exact div_lt_div_of_pos_left hR (by positivity) (pow_lt_pow_right₀ hdR (by omega))
  have hLow:closure U⊆{z:ℂ|greenPotential d c z≤R/(d:ℝ)^(m+1)}:=by
    apply closure_minimal
    · intro z hz
      exact (show greenPotential d c z < R/(d:ℝ)^(m+1) from (connectedComponentIn_subset _ _ hz).1).le
    · exact isClosed_le ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const
  intro z hz
  have hCl:z∈closure V:=closure_mono hNest hz
  have hComp:closure V⊆V∪Bᶜ:=by simpa only [V,centralPiece,B,compl_compl] using CutTopology.closure_comp hBo.isClosed_compl (0:ℂ)
  rcases hComp hCl with h|h
  · exact h
  · exfalso
    have hG:greenPotential d c z < R/(d:ℝ)^j:=(hLow hz).trans_lt hCap
    have hRay:z∈completeRaySet hd c (pulledPhases d j Θ):=by
      by_contra ht
      exact h ⟨hG,ht⟩
    exact disjoint_left.1 hShield hz (hCutSub hRay)

def PairedFavoriteStep {d n:ℕ} {hd:2≤d} {a b:ℂ} {S:StrongPairedReturn d hd a b n}
    {C:SharedRelativeCharts S} {R R':ℝ} (T T':PrincipalState C R R'):Prop :=
  ∃r k t:ℕ,2≤r∧0 < k∧r*k < t∧T'.1=T.1+t∧SharedMinimalReturn T r∧
    (∀j < k,criticalOrbit d C.Ca.a (r*j)∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+1+r)∧
      criticalOrbit d C.Cb.a (r*j)∈centralPiece hd C.Cb.a (C.Cb.J C.y) R' (T.1+1+r))∧
    criticalOrbit d C.Ca.a (r*k)∉centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+1+r)∧
    criticalOrbit d C.Cb.a (r*k)∉centralPiece hd C.Cb.a (C.Cb.J C.y) R' (T.1+1+r)∧
    (∀i:ℕ,r*k < i→i < t→criticalOrbit d C.Ca.a i∉centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+1+r)∧
      criticalOrbit d C.Cb.a i∉centralPiece hd C.Cb.a (C.Cb.J C.y) R' (T.1+1+r))∧
    criticalOrbit d C.Ca.a t∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+1+r)∧
    criticalOrbit d C.Cb.a t∈centralPiece hd C.Cb.a (C.Cb.J C.y) R' (T.1+1+r)∧
    ∃La:LittleReturn d C.Ca.a r,∃Lb:LittleReturn d C.Cb.a r,∃Na:LittleReturn d C.Ca.a t,∃Nb:LittleReturn d C.Cb.a t,
      La.V=centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+1)∧Lb.V=centralPiece hd C.Cb.a (C.Cb.J C.y) R' (T.1+1)∧
      La.U=centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+1+r)∧Lb.U=centralPiece hd C.Cb.a (C.Cb.J C.y) R' (T.1+1+r)∧
      Na.V=La.V∧Nb.V=Lb.V∧Na.U=centralPiece hd C.Ca.a (C.Ca.J C.x) R (T'.1+1)∧
      Nb.U=centralPiece hd C.Cb.a (C.Cb.J C.y) R' (T'.1+1)∧
      closure Na.U⊆La.U∧closure Nb.U⊆Lb.U∧
      (∀w∈Na.V,w≠criticalOrbit d C.Ca.a t→Nat.card {z:ℂ//z∈Na.U∧(criticalIter d C.Ca.a)^[t] z=w}=d)∧
      (∀w∈Nb.V,w≠criticalOrbit d C.Cb.a t→Nat.card {z:ℂ//z∈Nb.U∧(criticalIter d C.Cb.a)^[t] z=w}=d)

/-- In the same true paired model charts, the favorite child exists
at identical times and depths with both genuine compact degree-d
branches and true common critical marking. -/
theorem actual_paired_favorite_step {d n:ℕ} (hd:2≤d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    (T:PrincipalState C R R')
    (hRec:∀m:ℕ,∃j:ℕ,0 < j∧criticalOrbit d C.Ca.a j∈centralPiece hd C.Ca.a (C.Ca.J C.x) R m)
    (hNP:∀j:ℕ,0 < j→∃m:ℕ,criticalOrbit d C.Ca.a j∉centralPiece hd C.Ca.a (C.Ca.J C.x) R m):
    ∃T':PrincipalState C R R',PairedFavoriteStep T T':=by
  classical
  have hTab(m j:ℕ):
      criticalOrbit d C.Ca.a j∈centralPiece hd C.Ca.a (C.Ca.J C.x) R m↔
      criticalOrbit d C.Cb.a j∈centralPiece hd C.Cb.a (C.Cb.J C.y) R' m:=by
    simpa only [centralPiece,criticalOrbit_zero] using T.2.tableau m 0 j
  let hEx:=hRec (T.1+1)
  let r:=Nat.find hEx
  have hr0:0 < r:=(Nat.find_spec hEx).1
  have hRA:criticalOrbit d C.Ca.a r∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+1):=(Nat.find_spec hEx).2
  have hr:2≤r:=by
    by_contra! h
    have he:r=1:=by omega
    rw [he] at hRA
    exact actual_critical_value_outside_all_central_pieces hd C.Ca.ha C.hxMod C.hDivA T.2.hR _ hRA
  have hRB:=(hTab (T.1+1) r).1 hRA
  have hFA(i:ℕ)(hi:0 < i)(hir:i < r):criticalOrbit d C.Ca.a i∉centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+1):=
    fun h=>(not_le_of_gt hir) (Nat.find_min' hEx ⟨hi,h⟩)
  have hFB(i:ℕ)(hi:0 < i)(hir:i < r):criticalOrbit d C.Cb.a i∉centralPiece hd C.Cb.a (C.Cb.J C.y) R' (T.1+1):=
    fun h=>hFA i hi hir ((hTab (T.1+1) i).2 h)
  obtain ⟨k,t,hk,ht,hBefore,hExitQ,hExit,hLater,hHit,hDiagA⟩:=
    actual_favorite_child_time hd hr C.Ca.ha C.hxMod T.2.hR T.2.avoidA hRA hFA hRec hNP
  have hDiagB(i:ℕ)(hi:0 < i)(hit:i < t):criticalOrbit d C.Cb.a i∉centralPiece hd C.Cb.a (C.Cb.J C.y) R' (T.1+1+t-i):=
    fun h=>hDiagA i hi hit ((hTab (T.1+1+t-i) i).2 h)
  have hTr:r < t:=lt_of_le_of_lt (by have :=Nat.le_mul_of_pos_right r hk;omega) ht
  have ht0:0 < t:=hr0.trans hTr
  have hRetA:=actual_fixed_central_piece_antitone hd C.Ca.ha.1 C.hxMod T.2.hR (by omega:T.1+1≤T.1+1+r) hHit
  have hRetB:=(hTab (T.1+1) t).1 hRetA
  obtain ⟨La,hVa,hUa,_,_,_,_,_,_⟩:=actual_primitive_central_first_return_branch hd hr0 T.2.ha T.2.hx T.2.hR T.2.avoidA hRA hFA
  obtain ⟨Lb,hVb,hUb,_,_,_,_,_,_⟩:=actual_primitive_central_first_return_branch hd hr0 T.2.hb T.2.hy T.2.hS T.2.avoidB hRB hFB
  obtain ⟨Na,hNA,hNUa,hNEa,hNCa,hNBa,hNFa,hNSa,hAvoidA,hImageA,hProperA,hDegreeA⟩:=
    actual_shielded_central_child_branch hd ht0 T.2.ha T.2.hx T.2.hR T.2.avoidA hRetA hDiagA
  obtain ⟨Nb,hNB,hNUb,hNEb,hNCb,hNBb,hNFb,hNSb,hAvoidB,hImageB,hProperB,hDegreeB⟩:=
    actual_shielded_central_child_branch hd ht0 T.2.hb T.2.hy T.2.hS T.2.avoidB hRetB hDiagB
  have hNextA:Na.U=centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+t+1):=by rw [hNUa,show T.1+1+t=T.1+t+1 by omega]
  have hNextB:Nb.U=centralPiece hd C.Cb.a (C.Cb.J C.y) R' (T.1+t+1):=by rw [hNUb,show T.1+1+t=T.1+t+1 by omega]
  let T':PrincipalState C R R':=⟨T.1+t,⟨T.2.ha,T.2.hb,T.2.hx,T.2.hy,T.2.hR,T.2.hS,T.2.tableau,hNextA ▸ hAvoidA,hNextB ▸ hAvoidB⟩⟩
  refine ⟨T',r,k,t,hr,hk,ht,rfl,⟨hRA,hRB,fun i hi hir=>⟨hFA i hi hir,hFB i hi hir⟩⟩,
    fun j hj=>⟨hBefore j hj,(hTab (T.1+1+r) (r*j)).1 (hBefore j hj)⟩,
    hExit,fun h=>hExit ((hTab (T.1+1+r) (r*k)).2 h),
    fun i hi hit=>⟨hLater i hi hit,fun h=>hLater i hi hit ((hTab (T.1+1+r) i).2 h)⟩,
    hHit,(hTab (T.1+1+r) t).1 hHit,La,Lb,Na,Nb,hVa,hVb,hUa,hUb,hNA.trans hVa.symm,hNB.trans hVb.symm,
    hNextA,hNextB,?_,?_,hDegreeA,hDegreeB⟩
  · rw [hNextA,hUa]
    exact actual_shielded_child_compact_in_intermediate hd C.Ca.ha C.hxMod T.2.hR
      (show T.1+1+r≤T.1+t by omega) (hNextA ▸ hAvoidA)
  · rw [hNextB,hUb]
    exact actual_shielded_child_compact_in_intermediate hd C.Cb.ha C.hyMod T.2.hS
      (show T.1+1+r≤T.1+t by omega) (hNextB ▸ hAvoidB)

/-- An actual infinite synchronized favorite nest exists on every
verified full recurrent/nonperiodic terminal model pair. -/
theorem actual_infinite_paired_favorite_nest {d n:ℕ} (hd:2≤d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    (T:PrincipalState C R R')
    (hRec:∀m:ℕ,∃j:ℕ,0 < j∧criticalOrbit d C.Ca.a j∈centralPiece hd C.Ca.a (C.Ca.J C.x) R m)
    (hNP:∀j:ℕ,0 < j→∃m:ℕ,criticalOrbit d C.Ca.a j∉centralPiece hd C.Ca.a (C.Ca.J C.x) R m):
    ∃V:ℕ→PrincipalState C R R',V 0=T∧∀i:ℕ,PairedFavoriteStep (V i) (V (i+1)):=by
  classical
  let next(U:PrincipalState C R R'):=Classical.choose (actual_paired_favorite_step hd U hRec hNP)
  let V:ℕ→PrincipalState C R R':=fun i=>next^[i] T
  refine ⟨V,rfl,fun i=>?_⟩
  simpa only [V,iterate_succ_apply',next] using Classical.choose_spec (actual_paired_favorite_step hd (V i) hRec hNP)

end GeneralMultibrot.ActualPairedFavoriteNest

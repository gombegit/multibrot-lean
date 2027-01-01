/- Genuine dynamical nonreturn endpoint. The sole analytic input is
disjoint ring images under actual univalent inverse iterates.
No parameter-domain local connectivity is assumed or concluded. -/
module
public import GeneralMultibrot.ActualMultiNonreturnSparseTimes
public import GeneralMultibrot.ActualDisjointUnivalentRingShrink
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualRelativeFirstKingdom GeneralMultibrot.ActualNonreturnValueBranches
open GeneralMultibrot.ActualCommonYoccozItinerary GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualRepellingFixedStar GeneralMultibrot.ActualNonreturnStrictRings
open GeneralMultibrot.ActualDisjointUnivalentRingShrink GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualMultiStarGeometry GeneralMultibrot.ActualMultiNonreturnValueBranches
open GeneralMultibrot.ActualMultiNonreturnSparseTimes GeneralMultibrot.ActualMultiStarEscape
namespace GeneralMultibrot.ActualMultiNonreturnCriticalValueShrink
set_option maxHeartbeats 1800000

theorem actual_multi_nonreturn_critical_value_nest_singleton {d Q N:ℕ}(hd:2≤d)(hQ:0<Q){c:ℂ}
    (hc:c∈RepellingInfinite d){R:ℝ}(hR:0<R)
    (hNo : ∀ i : ℕ, 0 < i → criticalOrbit d c i ∉ multiPiece hd c Q R N 0)
    :
    (⋂n:ℕ,closure (multiOrbitPiece hd c Q R n 1))={c}:=by
  classical
  obtain ⟨r,hr,j₀,hCl,k,hkr,hStep,hVisit,hBij,hImage,hAvoid⟩:=
    actual_multi_nonreturn_sparse_degree_one_times hd hQ hc hR hNo
  let W:=multiOrbitPiece hd c Q R N j₀
  let V:=multiOrbitPiece hd c Q R (N+r) j₀
  let C:=closure V
  let U:ℕ → Set ℂ:=fun i=>multiOrbitPiece hd c Q R (N+k i) 1
  let I:ℕ → Set ℂ:=fun i=>multiOrbitPiece hd c Q R (N+r+k i) 1
  let F:ℕ → ℂ → ℂ:=fun i=>(criticalIter d c)^[k i]
  let G:ℕ → ℂ → ℂ:=fun i=>invFunOn (F i) (U i)
  have hWo:IsOpen W:=multiOrbitPiece_open hd hQ hc R N j₀
  have hWc:IsPreconnected W:=isPreconnected_connectedComponentIn
  have hCC:IsCompact C:=(multiOrbitPiece_bounded hd hQ hc R (N+r) j₀).isCompact_closure
  have hCW:C⊆W:=hCl
  have hRing:(W\C).Nonempty:=by
    by_contra h
    have hEq:W=C:=subset_antisymm (fun x hx=>by by_contra hn; exact h ⟨x,hx,hn⟩) hCW
    have hClopen:IsClopen W:=⟨hEq.symm ▸ isClosed_closure,hWo⟩
    have hWne:W.Nonempty:=⟨_,multiOrbitPiece_mem hd hQ hc hR N j₀⟩
    have hUniv:W=univ:=hClopen.eq_univ hWne
    have hBound:=multiOrbitPiece_bounded hd hQ hc R N j₀
    change Bornology.IsBounded W at hBound
    obtain ⟨M,hM⟩:=(Metric.isBounded_iff_subset_closedBall (0:ℂ)).1 hBound
    have ht:((|M|+1:ℝ):ℂ)∈W:=hUniv.symm ▸ mem_univ _
    have ht':‖((|M|+1:ℝ):ℂ)‖≤M:=by simpa only [mem_closedBall,dist_zero_right] using hM ht
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at ht'
    linarith [le_abs_self M]
  have hGhol(i:ℕ):DifferentiableOn ℂ (G i) W:=by
    have hD:DifferentiableOn ℂ (F i) (U i):=(iterate_holo d c (k i)).differentiableOn
    have hH:=DifferentiableOn.invFunOn hD (multiOrbitPiece_open hd hQ hc R (N+k i) 1) (hBij i).injOn
    rw [(hBij i).image_eq] at hH
    exact hH
  have hGbij(i:ℕ):BijOn (G i) W (U i):=(hBij i).symm (hBij i).invOn_invFunOn.symm
  have hInv(i:ℕ):InvOn (G i) (F i) (U i) W:=(hBij i).invOn_invFunOn
  obtain ⟨M,hM⟩:=(Metric.isBounded_iff_subset_closedBall (0:ℂ)).1 (multiOrbitPiece_bounded hd hQ hc R N 1)
  have hBnd(i:ℕ)(w:ℂ)(hw:w∈W):‖G i w‖≤M:=by
    have hSub:U i⊆multiOrbitPiece hd c Q R N 1:=multiPiece_antitone hd hQ hc hR (by omega)
    simpa only [mem_closedBall,dist_zero_right] using hM (hSub ((hGbij i).mapsTo hw))
  have hIV(i:ℕ):I i=G i '' V:=by
    have hSub:I i⊆U i:=multiPiece_antitone hd hQ hc hR (by omega)
    have hIV':F i '' I i=V:=hImage i
    apply subset_antisymm
    · intro z hz
      have hz':F i z∈V:=hIV' ▸ mem_image_of_mem _ hz
      exact ⟨F i z,hz',(hInv i).1 (hSub hz)⟩
    · rintro z ⟨w,hw,rfl⟩
      obtain ⟨z,hz,hz'⟩:=hIV'.symm ▸ hw
      rw [←hz',(hInv i).1 (hSub hz)]
      exact hz
  have hRingSub(i:ℕ):G i '' (W\C)⊆U i\I i:=by
    rintro z ⟨w,hw,rfl⟩
    refine ⟨(hGbij i).mapsTo hw.1,?_⟩
    intro hz
    rw [hIV i] at hz
    obtain ⟨u,hu,he⟩:=hz
    have hEq: u=w:=(hGbij i).injOn (hCW (subset_closure hu)) hw.1 he
    exact hw.2 (hEq ▸ subset_closure hu)
  have hkMono:Monotone k:=monotone_nat_of_le_succ fun i=>(by have hh:=hStep i;omega)
  have hSeparated {i j:ℕ}(hij:i<j):U j⊆I i:=by
    have hkij:k (i+1)≤k j:=hkMono (by omega)
    have hs:=hStep i
    exact multiPiece_antitone hd hQ hc hR (by omega)
  have hDisj:Pairwise (fun i j=>Disjoint (G i '' (W\C)) (G j '' (W\C))):=by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · apply disjoint_left.2
      intro z hzi hzj
      exact (hRingSub i hzi).2 (hSeparated h (hRingSub j hzj).1)
    · apply disjoint_left.2
      intro z hzi hzj
      exact (hRingSub j hzj).2 (hSeparated h (hRingSub i hzi).1)
  have hShrink:=actual_disjoint_univalent_ring_images_shrink hWo hWc hCC hCW hRing G hGhol (fun i=>(hGbij i).injOn) hBnd hDisj
  have hContain(i:ℕ):closure (I i)⊆G i '' C:=by
    apply closure_minimal
    · rw [hIV i];exact image_mono subset_closure
    · exact (hCC.image_of_continuousOn ((hGhol i).continuousOn.mono hCW)).isClosed
  have hcMem(n:ℕ):c∈closure (multiOrbitPiece hd c Q R n 1):=by
    apply subset_closure
    simpa only [criticalOrbit_one_of_pos (by omega:0<d)] using multiOrbitPiece_mem hd hQ hc hR n 1
  apply subset_antisymm
  · intro z hz
    rw [mem_singleton_iff]
    by_contra hne
    have hdist:0<dist z c:=dist_pos.2 hne
    obtain ⟨L,hL⟩:=hShrink (dist z c) hdist
    have hz' : z∈G L '' C:=hContain L (mem_iInter.1 hz (N+r+k L))
    have hc' : c∈G L '' C:=hContain L (hcMem (N+r+k L))
    obtain ⟨x,hx,hxe⟩:=hz'
    obtain ⟨y,hy,hye⟩:=hc'
    exact (lt_irrefl (dist z c)) (by simpa only [hxe,hye] using hL L le_rfl x hx y hy)
  · rintro z rfl
    exact mem_iInter.2 hcMem

end GeneralMultibrot.ActualMultiNonreturnCriticalValueShrink

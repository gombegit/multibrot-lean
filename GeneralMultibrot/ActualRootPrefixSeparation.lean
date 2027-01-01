/- Actual parabolic-root and hyperbolic-side prefix separation for
every degree; all punctures are the real postcritical orbit. -/
module
public import GeneralMultibrot.SatelliteActualRootModel
public import GeneralMultibrot.ActualPhaseMarkBound
public import GeneralMultibrot.ActualRootCommonLogMarks
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.ParabolicBasinMultiplierOne GeneralMultibrot.ActualFirstReturnLifting
open GeneralMultibrot.SatelliteTwoCoords
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualLogRayDepth
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1800000

lemma criticalPrefix_interior {d N:ℕ}(hd:2≤d){c:ℂ}
    (h0:(0:ℂ)∈interior (filledJuliaSet d c)):
    criticalPrefixSet d c N⊆interior (filledJuliaSet d c):=by
  rintro z ⟨j,rfl⟩
  exact criticalOrbit_interior_iter hd h0 j

lemma actual_basin_frontier_avoids_prefix {d N:ℕ}(hd:2≤d){c y:ℂ}
    (h0:(0:ℂ)∈interior (filledJuliaSet d c))
    (hy:y∈frontier (fatouComponent d c 0)) :
    y∉criticalPrefixSet d c N:=by
  have hz : y∉interior (filledJuliaSet d c):=
    TauCeti.frontier_connectedComponentIn_subset_compl isOpen_interior (0:ℂ) hy
  exact fun h=>hz (criticalPrefix_interior hd h0 h)

theorem actual_root_prefix_separation {d p k:ℕ}(hd:2≤d)(hk:0<k)
    {c b:ℂ}(hb:ExactPeriodicPoint d c b p)(hPrim:IsPrimitiveRoot (cycleMultiplier d c b p) k):
    (0:ℂ)∈interior (filledJuliaSet d c) ∧
    criticalPrefixSet d c (p*k) ∩ fatouComponent d c 0={0}:=by
  let N:=p*k
  let U:=fatouComponent d c 0
  let V:=fatouComponent d c c
  let f:=criticalIter d c
  have hN:0<N:=Nat.mul_pos hb.1 hk
  obtain ⟨hc,hPer⟩:=actual_parabolic_basin_period_eq hd hk hb hPrim
  have hVper:f^[N] '' V=V:=(hPer N).2 dvd_rfl
  have hMin(j:ℕ)(hj:0<j)(hjN:j<N):f^[j] '' V≠V:=fun e=>
    (not_le_of_gt hjN) (Nat.le_of_dvd hj ((hPer j).1 e))
  obtain ⟨h0,_,_,_,_,_,_⟩:=criticalValue_firstReturn_prefix hd hc hN hVper hMin
  have hfUV:f '' U=V:=by
    dsimp [f,U,V]
    have h:=image_fatouComponent hd h0
    simpa [criticalIter,zero_pow (show d≠0 by omega)] using h
  refine ⟨h0,?_⟩
  ext z
  constructor
  · rintro ⟨⟨j,rfl⟩,hz⟩
    have hEq:fatouComponent d c (orbitPoint d c 0 j)=U := (connectedComponentIn_eq hz).symm
    have hfEq:f^[j.1] '' U=U:=by
      rw [iterate_image_fatouComponent hd h0 j.1];exact hEq
    have hV:f^[j.1] '' V=V:=by
      rw [←hfUV,←image_comp,←iterate_succ,iterate_succ',image_comp,hfEq]
    by_contra h
    have hj:0<j.1:=by
      by_contra! hh
      have hzero:j.1=0:=by omega
      exact h (by simp [orbitPoint,hzero])
    exact hMin j hj j.isLt hV
  · intro hz
    have hz0:z=0:=by simpa using hz
    subst z
    exact ⟨⟨⟨0,hN⟩,rfl⟩,mem_connectedComponentIn h0⟩

theorem actual_root_model_avoids_prefix {d p k:ℕ}(hd:2≤d)(hk:0<k)
    {c b:ℂ}(hb:ExactPeriodicPoint d c b p)(hPrim:IsPrimitiveRoot (cycleMultiplier d c b p) k)
    {Φ:ℂ→ℂ}(hΦ:Conf Φ (fatouComponent d c 0))(hΦ0:Φ I=0) :
    ∀ v∈Hp,v≠I→Φ v∉criticalPrefixSet d c (p*k):=by
  have h:=actual_root_prefix_separation hd hk hb hPrim
  intro v hv hn he
  have heq:Φ v=0:=by
    have hz:Φ v∈criticalPrefixSet d c (p*k) ∩ fatouComponent d c 0:=⟨he,hΦ.mem hv⟩
    rwa [h.2,mem_singleton_iff] at hz
  exact hn (hΦ.inj hv (by simp [Hp]) (heq.trans hΦ0.symm))
end GeneralMultibrot.ActualMotionQuasisymmetry

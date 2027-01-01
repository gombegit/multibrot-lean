/-
Private general-degree Multibrot AL1.1. Construct complete actual
filled charts over a finite physical family of disjoint full compact
holes and over ALL actual inverse components. The proper filled
polynomial-return map is built for each source end, with the physical
covering proved from the exact critical-value set of the iterate.
No abstract annular chart, Jordan regularity of holes, or local
connectivity is assumed.
-/
module
public import GeneralMultibrot.ActualFilledEndData
public import GeneralMultibrot.CanonicalActualFineIslandFamily
public import GeneralMultibrot.PolynomialCovering

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.LittleCycleDynamics
noncomputable section
namespace GeneralMultibrot.ActualPhysicalFilledEndFamily
set_option maxHeartbeats 1800000

/-- All holes of a concrete finite family admit actual filled end
charts on their common physical punctured domain. This also works
for a one-hole annulus, not only for canonical p≥2 diagrams. -/
theorem actual_filled_end_family {m:ℕ}{V:Set ℂ}(K:Fin m→Set ℂ)(hV:IsOpen V)(hVb:IsBounded V)
    (hVc:IsPreconnected V)(hSub:∀i,K i⊆V)(hKc:∀i,IsCompact (K i))(hKn:∀i,IsPreconnected (K i))
    (hKf:∀i,IsPreconnected (K i)ᶜ)(hKnt:∀i,(K i).Nontrivial)(hKd:∀i j,i≠j→Disjoint (K i) (K j)):
    ∀i:Fin m,Nonempty (FilledEnd (V\⋃j,K j) (K i)):=by
  classical
  let Y:=V\⋃j,K j
  have hY:IsOpen Y:=hV.sdiff (isClosed_iUnion_of_finite fun i=>(hKc i).isClosed)
  have hYb:IsBounded Y:=hVb.subset sdiff_subset
  have hInd(s:Finset (Fin m)):IsPreconnected (V\⋃i∈s,K i):=by
    induction s using Finset.induction_on with
    | empty=>simpa using hVc
    | insert i s hi ih=>
      obtain ⟨φ,θ,E⟩:=exterior_pair_exists (hKc i) (hKn i) (hKf i) (hKnt i)
      have hO:IsOpen (V\⋃j∈s,K j):=hV.sdiff (isClosed_biUnion_finset fun j _=>(hKc j).isClosed)
      have hInner:K i⊆V\⋃j∈s,K j:=by
        intro z hz;refine ⟨hSub i hz,?_⟩
        intro h
        obtain ⟨j,hj⟩:=mem_iUnion.mp h
        obtain ⟨hjS,hjK⟩:=mem_iUnion.mp hj
        exact disjoint_left.mp (hKd i j (fun he=>hi (he.symm ▸ hjS))) hz hjK
      have hResult:=E.conn_sdiff (hKc i).isClosed hO ih hInner
      convert hResult using 1
      rw [Finset.set_biUnion_insert,union_comm,←sdiff_sdiff_left]
  have hYc:IsPreconnected Y:=by simpa [Y] using hInd Finset.univ
  intro i
  have hYne:Y.Nonempty:=by
    by_contra hn
    have hEq:V=⋃j,K j:=subset_antisymm (fun z hz=>by by_contra h;exact hn ⟨z,hz,h⟩)
      (iUnion_subset hSub)
    have hVcompact:IsCompact V:=hEq.symm ▸ isCompact_iUnion hKc
    rcases isClopen_iff.mp (show IsClopen V from ⟨hVcompact.isClosed,hV⟩) with h|h
    · obtain ⟨z,hz⟩:=(hKnt i).nonempty
      have hh:=hSub i hz
      rw [h] at hh
      exact hh
    · exact NormedSpace.unbounded_univ ℝ ℂ (h ▸ hVb)
  have hYK:Y⊆(K i)ᶜ:=fun z hz hzK=>hz.2 (mem_iUnion.mpr ⟨i,hzK⟩)
  let O:=V\⋃j∈Finset.univ.filter (·≠i),K j
  have hO:IsOpen O:=hV.sdiff (isClosed_biUnion_finset fun j _=>(hKc j).isClosed)
  have hKO:K i⊆O:=by
    intro z hz;refine ⟨hSub i hz,?_⟩
    intro h
    obtain ⟨j,hj⟩:=mem_iUnion.mp h
    obtain ⟨hjS,hjK⟩:=mem_iUnion.mp hj
    exact disjoint_left.mp (hKd i j (Finset.mem_filter.mp hjS).2.symm) hz hjK
  have hOY:O\K i⊆Y:=by
    intro z hz;refine ⟨hz.1.1,?_⟩
    intro h;obtain ⟨j,hj⟩:=mem_iUnion.mp h
    by_cases he:j=i
    · exact hz.2 (he ▸ hj)
    · exact hz.1.2 (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,hj⟩⟩)
  exact actual_filled_end_exists (hKc i) (hKn i) (hKf i) (hKnt i) hY hYb hYc hYne hYK ⟨O,hO,hKO,hOY⟩

/-- Exact physical filled end return for all actual inverse holes of a
true unicritical iterate. Source holes are the actual complete finite
preimage components, indexed by the target flower. V' is the full
physical preimage disk, not an arbitrary chosen restriction. -/
theorem actual_all_filled_inverse_returns {d t:ℕ}(hd:2≤d)(c:ℂ){V:Set ℂ}{p:ℕ}
    (B:Fin p→Set ℂ)(b:Fin p→ℂ)(hV:IsOpen V)(hVb:IsBounded V)(hVc:IsPreconnected V)
    (hV'b:IsBounded (((criticalIter d c)^[t]) ⁻¹'V))(hV'c:IsPreconnected (((criticalIter d c)^[t]) ⁻¹'V))
    (hBV:∀i,B i⊆V)(hBc:∀i,IsCompact (B i))(hBn:∀i,IsPreconnected (B i))
    (hBf:∀i,IsPreconnected (B i)ᶜ)(hBnt:∀i,(B i).Nontrivial)(hb:∀i,b i∈B i)
    (hBd:∀i j,i≠j→Disjoint (B i) (B j))(hCV:criticalValueSet d c t⊆⋃i,B i):
    let F:=((criticalIter d c)^[t])
    let Y:=V\⋃i,B i
    ∃ m:ℕ,∃ A:Fin m→Set ℂ,∃ idx:Fin m→Fin p,∃ w:Fin m→ℂ,
      (∀j,F (w j)∈B (idx j)∧A j=connectedComponentIn (F ⁻¹' B (idx j)) (w j))∧
      (⋃j,A j)=F ⁻¹'(⋃i,B i)∧
      ∃ E:(j:Fin m)→FilledEnd (F ⁻¹'Y) (A j),∃ T:(i:Fin p)→FilledEnd Y (B i),
      ∀j,∃ e:ℤ,0<e∧∃ G:ℂ→ℂ,∃ GM:MapsTo G (E j).D (T (idx j)).D,
      DifferentiableOn ℂ G (E j).D∧IsProperMap GM.restrict∧
      MapsTo G (E j).C (T (idx j)).C∧MapsTo G ((E j).D\(E j).C) ((T (idx j)).D\(T (idx j)).C)∧
      (∀z∈(E j).D,(T (idx j)).Q (G z)=F ((E j).Q z))∧
      ∀z∈(T (idx j)).D\(T (idx j)).C,{v:ℂ|v∈(E j).D∧G v=z}.ncard=e.toNat:=by
  classical
  let F:=((criticalIter d c)^[t]);let Y:=V\⋃i,B i
  obtain ⟨m,A,idx,w,hAw,hA,hAd,hAU⟩:=actual_fine_island_family hd c t B b hBc hBn hBf hBnt hb hBd
  have hF:Continuous F:= (iterate_holo d c t).continuous
  have hV'o:IsOpen (F ⁻¹'V):=hV.preimage hF
  have hAV(j:Fin m):A j⊆F ⁻¹'V:=by
    rw [(hAw j).2]
    exact (connectedComponentIn_subset _ _).trans (preimage_mono (hBV (idx j)))
  have hSrc:=actual_filled_end_family A hV'o hV'b hV'c hAV (fun i=>(hA i).1) (fun i=>(hA i).2.1)
    (fun i=>(hA i).2.2.1) (fun i=>(hA i).2.2.2) hAd
  have hEq:(F ⁻¹'V)\⋃j,A j=F ⁻¹'Y:=by rw [hAU];rfl
  rw [hEq] at hSrc
  have hTgt:=actual_filled_end_family B hV hVb hVc hBV hBc hBn hBf hBnt hBd
  let E:(j:Fin m)→FilledEnd (F ⁻¹'Y) (A j):=fun j=>Classical.choice (hSrc j)
  let T:(i:Fin p)→FilledEnd Y (B i):=fun i=>Classical.choice (hTgt i)
  have hYo:IsOpen Y:=hV.sdiff (isClosed_iUnion_of_finite fun j=>(hBc j).isClosed)
  have hAvoid:Y⊆(criticalValueSet d c t)ᶜ:=fun z hz h=>hz.2 (hCV h)
  let FM:MapsTo F (F ⁻¹'Y) Y:=fun z hz=>hz
  have hCov:IsCoveringMap FM.restrict:=((iterate_isCoveringMapOn hd c t).mono hAvoid).isCoveringMap_restrictPreimage
  refine ⟨m,A,idx,w,hAw,hAU,E,T,?_⟩
  intro j
  have hMap:MapsTo F (A j) (B (idx j)):=by
    rw [(hAw j).2]
    intro z hz
    exact connectedComponentIn_subset (((criticalIter d c)^[t]) ⁻¹' B (idx j)) (w j) hz
  exact actual_return_between_filled_ends (E j) (T (idx j)) (hYo.preimage hF) (iterate_holo d c t)
    (fun z hz=>iterate_deriv_ne_zero hd c t (hAvoid hz)) FM hCov hMap

end GeneralMultibrot.ActualPhysicalFilledEndFamily

/- Private general-degree AL6.3. Every isolated nonperiodic regular
inverse flower has a true simply connected physical neighborhood
avoiding the ENTIRE earlier periodic flower union and selected
closed periodic vertical, not only its own periodic predecessor.
The one periodic predecessor is identified by the actual forward
permutation of the disjoint physical flower family. -/
module
public import GeneralMultibrot.ActualALRegularBushGeometry
public import GeneralMultibrot.CanonicalActualSmallOneHoleDomain

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot.ActualALRegularBushGeometry GeneralMultibrot.ActualPeriodicFanIncidence
open GeneralMultibrot.ActualALInverseBushExhaustion GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualALRegularIslandAvoidance
set_option maxHeartbeats 1700000

/-- In the union of an actual forward-permuted pairwise disjoint
flower family, there is only its designated periodic predecessor
above a given target flower. -/
theorem actual_periodic_bush_inverse_trace_only {ι:Type*}{f:ℂ→ℂ}
    (B:ι→Set ℂ)(σ:ι≃ι)(hBd:Pairwise fun i j=>Disjoint (B i) (B j))
    (hMap:∀i,MapsTo f (B i) (B (σ i)))(i:ι):
    (⋃j,B j)∩f⁻¹' B (σ i)⊆B i:=by
  intro z hz
  obtain ⟨j,hj⟩:=mem_iUnion.1 hz.1
  have hFz:f z∈B (σ i):=hz.2
  by_cases he:j=i
  · exact he ▸ hj
  · exact False.elim (disjoint_left.1 (hBd (fun eq=>he (σ.injective eq))) (hMap j hj) hFz)

/-- The nonperiodic regular islands admit actual local avoiding
simply connected neighborhoods simultaneously. All d−1 rotations
are precise whole inverse islands. -/
theorem actual_regular_inverse_islands_avoiding {ι:Type*}[Finite ι]{d:ℕ}(hd:2≤d){c:ℂ}
    (B:ι→Set ℂ)(σ:ι≃ι)(hBcompact:∀i,IsCompact (B i))
    (hBconn:∀i,IsPreconnected (B i))(hBfull:∀i,IsPreconnected (B i)ᶜ)(hBnon:∀i,(B i).Nontrivial)
    (hBdis:Pairwise fun i j=>Disjoint (B i) (B j))
    (hMap:∀i,MapsTo (criticalIter d c) (B i) (B (σ i)))
    (i:ι)(h0:(0:ℂ)∉B i)(hc:c∉B (σ i))(hBij:BijOn (criticalIter d c) (B i) (B (σ i)))
    {W:Set ℂ}(hW:IsOpen W)(hWb:IsBounded W)(hPre:(criticalIter d c)⁻¹' B (σ i)⊆W)
    {η:ℝ→ℂ}(hη:Continuous η)(hη0:η 0∈⋃j,B j)
    (hηout:∀t∈Ioc 0 1,criticalIter d c (η t)∉B (σ i)):
    ∀ζ∈extraRotations d,∃D:Set ℂ,
      IsOpen D∧IsSimplyConnected D∧rotate ζ (B i)⊆D∧
      D⊆(W\(⋃j,B j))\(η '' Icc 0 1):=by
  let f:=criticalIter d c
  let C:=⋃j,B j
  obtain ⟨hE,hEach,hDis⟩:=actual_regular_bush_inverse_islands hd
    (hBcompact (σ i)) (hBconn (σ i)) (hBfull (σ i)) (hBnon (σ i)) hc
    (hBcompact i) (hBconn i) (hBfull i) (hBnon i) h0 hBij
  have hC:IsCompact C:=isCompact_iUnion hBcompact
  have hTrace:IsCompact (η '' Icc (0:ℝ) 1):=isCompact_Icc.image hη
  intro ζ hζ
  let F:=rotate ζ (B i)
  have hGeo:=hEach ζ hζ.1
  have hFC:F⊆f⁻¹' B (σ i):=(hGeo.2.2.2.2.1).mapsTo
  have h1:rotate (1:ℂ) (B i)=B i:=by ext z;simp [rotate]
  have hFK:Disjoint F C:=by
    rw [disjoint_left]
    intro z hz hzC
    have hiB:z∈B i:=actual_periodic_bush_inverse_trace_only B σ hBdis hMap i ⟨hzC,hFC hz⟩
    exact disjoint_left.1 (hDis ζ 1 hζ.1 (one_pow _) hζ.2) hz (h1.symm ▸ hiB)
  have hFη:Disjoint F (η '' Icc 0 1):=by
    rw [disjoint_left]
    rintro z hz ⟨t,ht,rfl⟩
    rcases ht.1.eq_or_lt with he|he
    · subst t;exact disjoint_left.1 hFK hz hη0
    · exact hηout t ⟨he,ht.2⟩ (hFC hz)
  let W':Set ℂ:=(W\C)\(η '' Icc 0 1)
  have hW'o:IsOpen W':=(hW.sdiff hC.isClosed).sdiff hTrace.isClosed
  have hW'b:IsBounded W':=hWb.subset ((show W'⊆W\C from sdiff_subset).trans sdiff_subset)
  have hFW':F⊆W':=fun z hz=>⟨⟨hPre (hFC hz),fun h=>disjoint_left.1 hFK hz h⟩,fun h=>disjoint_left.1 hFη hz h⟩
  obtain ⟨φ,θ,E⟩:=exterior_pair_exists hGeo.1 hGeo.2.1 hGeo.2.2.1 hGeo.2.2.2.1
  obtain ⟨D,hDo,hDs,_,hFD,hDW'⟩:=actual_small_simply_connected_neighborhood E hGeo.1 hGeo.2.1
    hGeo.2.2.2.1.nonempty hW'o hW'b hFW'
  exact ⟨D,hDo,hDs,hFD,hDW'⟩

end GeneralMultibrot.ActualALRegularIslandAvoidance

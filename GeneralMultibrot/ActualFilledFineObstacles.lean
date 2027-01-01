/-
Private general-degree Multibrot AL. True finite flower subcontinua
inside the actual filled annular chart. The abstract fine complement is
precisely the physical one, connected, and contains a peripheral point
where the marked return's degree is already known. All positive physical
critical orbit values belong to the genuine global child cycle.
-/
module
public import GeneralMultibrot.LittleReturnGeometry
public import GeneralMultibrot.CanonicalActualPhysicalDiagram

@[expose] public section
open Set Filter Topology Complex Function Metric Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalCoreArea
noncomputable section
namespace GeneralMultibrot.ActualFilledFineObstacles
set_option maxHeartbeats 1800000

/-- The true full child cycle contains every positive postcritical value,
regardless of the iterate under consideration. -/
theorem critical_values_in_actual_child_cycle {d n:ℕ}{c:ℂ}(hn:0<n)
    (L:LittleReturn d c n)(h0:(0:ℂ)∈littleFill L)(t:ℕ):
    criticalValueSet d c t⊆littleCycle L:=by
  rintro w ⟨j,hj,rfl⟩
  exact littleCycle_forward hn L (mem_littleCycle.2 ⟨0,hn,0,h0,rfl⟩) j

/-- A subset of the physical global obstacle inside the designated
filled component is exactly the cap-image of the subset, even when the
projection is not globally injective off that component. -/
theorem exact_fine_obstacle_in_filled_chart {D C K Y B:Set ℂ}{Q:ℂ→ℂ}{H:ℂ≃ₜℂ}
    (hCD:C⊆D)(hHC:H '' K=C)(hQH:∀z∈K,Q (H z)=z)
    (hQout:MapsTo Q (D\C) Y)(hYB:Disjoint Y B):
    D∩Q ⁻¹'B=H '' (K∩B):=by
  ext w;constructor
  · intro hw
    have hwC:w∈C:=by
      by_contra h
      exact disjoint_left.mp hYB (hQout ⟨hw.1,h⟩) hw.2
    obtain ⟨z,hz,rfl⟩:w∈H '' K:=hHC.symm ▸ hwC
    exact ⟨z,⟨hz, show z∈B by rw [←hQH z hz];exact hw.2⟩,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨hCD (hHC ▸ mem_image_of_mem H hz.1),by change Q (H z)∈B;rw [hQH z hz.1];exact hz.2⟩

/-- Homeomorphic transfer preserves every full compact connected flower,
including the connectedness of its whole plane complement. -/
theorem actual_filled_flower_family {p:ℕ}{D K C:Set ℂ}{H:ℂ≃ₜℂ}
    (hD:IsOpen D)(hCD:C⊆D)(hHC:H '' K=C)(hp:2≤p)
    (B:Fin p→Set ℂ)(hBK:∀i,B i⊆K)
    (hBc:∀i,IsCompact (B i))(hBn:∀i,IsPreconnected (B i))
    (hBf:∀i,IsPreconnected (B i)ᶜ)(hBnt:∀i,(B i).Nontrivial)
    (hBd:∀i j,i≠j→Disjoint (B i) (B j)):
    let A:=fun i=>H '' B i
    PhysicalHoles D A ∧ (∀i,IsPreconnected (A i)) ∧
      (∀i,IsPreconnected (A i)ᶜ) ∧ (∀i,(A i).Nontrivial):=by
  let A:=fun i=>H '' B i
  have hSub:∀i,A i⊆D:=fun i=>((image_mono (hBK i)).trans (hHC.le.trans hCD))
  refine ⟨⟨hp,hD,fun i=>(hBc i).image H.continuous,hSub,?_⟩,
    fun i=>(hBn i).image H H.continuous.continuousOn,?_,?_⟩
  · intro i j hij
    rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact disjoint_left.mp (hBd i j hij) (H.injective he ▸ hx) hy
  · intro i
    change IsPreconnected (H '' B i)ᶜ
    rw [←H.image_compl]
    exact (hBf i).image H H.continuous.continuousOn
  · intro i
    obtain ⟨x,hx,y,hy,hxy⟩:=hBnt i
    exact ⟨H x,mem_image_of_mem H hx,H y,mem_image_of_mem H hy,fun he=>hxy (H.injective he)⟩

/-- The actual marked filled chart is simply connected by its round disk
homeomorphism. No polynomial-like global projection injectivity needed. -/
theorem simply_connected_of_actual_filled_disk {D:Set ℂ}
    (h:∃r>0,Nonempty ((ball (0:ℂ) r)≃ₜD)):IsSimplyConnected D:=by
  obtain ⟨r,hr,⟨e⟩⟩:=h
  exact e.toHomotopyEquiv.simplyConnectedSpace_iff.mp ((convex_ball (0:ℂ) r).isSimplyConnected ⟨0,mem_ball_self hr⟩)

/-- Build the actual fine complement of the marked filled chart, with
true finite holomorphic-cover degree interface discharged by physical
marking and the genuine exterior strip. -/
theorem actual_filled_target_fine_complement {D C K Y B:Set ℂ}{Q:ℂ→ℂ}{H:ℂ≃ₜℂ}
    (hD:IsOpen D)(hDisc:∃r>0,Nonempty ((ball (0:ℂ) r)≃ₜD))
    (hCD:C⊆D)(hHC:H '' K=C)(hQH:∀z∈K,Q (H z)=z)
    (hQout:MapsTo Q (D\C) Y)(hYB:Disjoint Y B)
    {p:ℕ}(hp:2≤p)(B₀:Fin p→Set ℂ)(hBK:∀i,B₀ i⊆K)
    (hEq:K∩B=⋃i,B₀ i)
    (hBc:∀i,IsCompact (B₀ i))(hBn:∀i,IsPreconnected (B₀ i))
    (hBf:∀i,IsPreconnected (B₀ i)ᶜ)(hBnt:∀i,(B₀ i).Nontrivial)
    (hBd:∀i j,i≠j→Disjoint (B₀ i) (B₀ j))
    {w₀:ℂ}(hw₀:w₀∈D\C):
    let A:=fun i=>H '' B₀ i
    let Z:=⋃i,A i
    PhysicalHoles D A∧(∀i,IsPreconnected (A i)∧IsPreconnected (A i)ᶜ∧(A i).Nontrivial)∧
      D∩Q ⁻¹'B=Z∧IsClosed Z∧IsPathConnected (D\Z)∧w₀∈D\Z∧
      ∀w∈D\Z,Q w∉B:=by
  let A:=fun i=>H '' B₀ i
  let Z:=⋃i,A i
  obtain ⟨hA,hAc,hAf,hAnt⟩:=actual_filled_flower_family hD hCD hHC hp B₀ hBK hBc hBn hBf hBnt hBd
  have hZ:IsClosed Z:=isClosed_iUnion_of_finite fun i=>(hA.compact i).isClosed
  have he:D∩Q ⁻¹' B=Z:=by
    rw [exact_fine_obstacle_in_filled_chart hCD hHC hQH hQout hYB,hEq,image_iUnion]
  -- The coarse exterior contains no fine hole, by the actual physical projection.
  have hZsub:Z⊆C:=iUnion_subset fun i=>(image_mono (hBK i)).trans hHC.le
  have hw':w₀∈D\Z:=⟨hw₀.1,fun h=>hw₀.2 (hZsub h)⟩
  have hSc:=simply_connected_of_actual_filled_disk hDisc
  have hPc:IsPreconnected (D\Z):=physical_domain_preconnected hA hSc hAc hAf hAnt
  have hPath:IsPathConnected (D\Z):=(hD.sdiff hZ).isConnected_iff_isPathConnected.1 ⟨⟨w₀,hw'⟩,hPc⟩
  exact ⟨hA,fun i=>⟨hAc i,hAf i,hAnt i⟩,he,hZ,hPath,hw',fun w hw hb=>hw.2 (Eq.mp (congrArg (fun U:Set ℂ=>w∈U) he) ⟨hw.1,hb⟩)⟩

end GeneralMultibrot.ActualFilledFineObstacles

/- Actual finite marked arc count on a true planar Jordan-island
surface, using its proved punctured-plane retraction rank and the
checked surface arc-count theorem. The count depends only on the
number of holes, not on tangencies, visits, or analytic shape. -/
module
public import GeneralMultibrot.ActualPlanarSurfaceRank
public import GeneralMultibrot.ActualLevelBoundaryRim
public import GeneralMultibrot.RouteCountChecked

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function
open GeneralMultibrot GeneralMultibrot.RouteOrder
open GeneralMultibrot.ActualPlanarSurfaceRank GeneralMultibrot.ActualJordanRadialRetraction
open GeneralMultibrot.ActualPlanarLevelArch
namespace GeneralMultibrot.ActualPlanarMarkedRouteCount
set_option maxHeartbeats 8000000

/-- Every physical filled subset of a finite planar island system
with the outer complement unfilled has rank at most the number of
original bounded islands. -/
theorem actual_planar_arch_rank {ι:Type} [Finite ι] {V:Set ℂ} {K:ι→Set ℂ}
    (hV:TauCeti.IsJordanDomain V) (hK:∀i,TauCeti.IsJordanDomain (K i))
    (hNest:∀i,closure (K i)⊆V) (hDis:Pairwise (fun i j=>Disjoint (closure (K i)) (closure (K j))))
    {T:Set (Option ι)} (hT:none∉T):
    let A:=planarArch hV hK hNest hDis
    Gen (Nat.card ι) ↥(A.S T):=by
  classical
  letI:Fintype ι:=Fintype.ofFinite ι
  let A:=planarArch hV hK hNest hDis
  let J:Finset ι:=Finset.univ.filter (fun i=>some i∉T)
  have hEq:A.S T=closure V\⋃i∈J,K i:=by
    ext z
    rw [A.mem_S]
    change (z∈univ∧∀I∉T,z∉A.intr I)↔(z∈closure V∧z∉⋃i∈J,K i)
    constructor
    · intro h
      have hV':z∈closure V:=not_not.mp (h.2 none hT)
      refine ⟨hV',?_⟩
      intro hn
      obtain ⟨i,hi,hzi⟩:=mem_iUnion₂.1 hn
      exact h.2 (some i) (Finset.mem_filter.1 hi).2 hzi
    · rintro ⟨hz,hz'⟩
      refine ⟨mem_univ _,fun I hI=>?_⟩
      cases I with
      | none=>exact not_not_intro hz
      | some i=>exact fun hi=>hz' (mem_iUnion₂.2 ⟨i,Finset.mem_filter.2 ⟨Finset.mem_univ _,hI⟩,hi⟩)
  let D0:=Classical.choice (disk_coordinates_exists hV)
  let D i:=Classical.choice (disk_coordinates_exists (hK i))
  have hG:=actual_planar_jordan_surface_rank D0 D hV hK hNest hDis J
  rw [←hEq] at hG
  apply GeneralMultibrot.RoutePunct.Gen.mono hG
  rw [Nat.card_eq_fintype_card,←Finset.card_univ]
  exact Finset.card_filter_le _ _

/-- Actual marked pairwise nonparallel arcs on a genuine connected
planar surface with checked rank r number at most 3r+3. This
instantiates the source arc theorem on the ACTUAL planar surface,
not on a supplied abstract rank carrier or path diagram. -/
theorem actual_planar_marked_arc_count {S:Set ℂ} {r:ℕ} (hG:Gen r ↥S)
    (hS:Surf S) (C C':RouteOrder.Ring ℂ) (hC:Side S C) (hC':Side S C')
    (hCC:Disjoint (range C.c) (range C'.c))
    {N:ℕ} (a:Fin N→unitInterval→ℂ)
    (ha:∀i,Arc S C C' (a i)∧a i 0∈C.o∧a i 1∈C'.o)
    (hne:∀i j,i≠j→Disjoint (range (a i)) (range (a j))∧¬Hom S C.o C'.o (a i) (a j)):
    N≤3*r+3:=by
  have hC0:C.c 0∈S:=(hC 0 0 (by norm_num)).2 le_rfl
  have hC0':C'.c 0∈S:=(hC' 0 0 (by norm_num)).2 le_rfl
  let P:=pathComponentIn S (C.c 0)
  have hSC:IsPathConnected S:=isPathConnected_iff_pathConnectedSpace.2 hG.1
  have hPS:P=S:=subset_antisymm pathComponentIn_subset (hSC.subset_pathComponentIn hC0 subset_rfl)
  obtain ⟨D,hD⟩:=C.col hC (hPS.symm ▸ hC0)
  obtain ⟨D',hD'⟩:=C'.col hC' (hPS.symm ▸ hC0')
  have hOver:GeneralMultibrot.RouteArcCount.Over P:=
    ⟨ℂ,inferInstance,inferInstance,id,S,C.c 0,id,GeneralMultibrot.RouteSf.Hyp.plane,
      (Homeomorph.refl ℂ).isLocalHomeomorph,hS,(Homeomorph.refl P).isCoveringMap⟩
  have hGP:Gen r P:=hPS.symm ▸ hG
  have hr:range D.c=Subtype.val ⁻¹' range C.c:=by
    ext x;constructor
    · rintro ⟨s,rfl⟩;exact ⟨s,(hD s).symm⟩
    · rintro ⟨s,he⟩;exact ⟨s,Subtype.ext ((hD s).trans he)⟩
  have hr':range D'.c=Subtype.val ⁻¹' range C'.c:=by
    ext x;constructor
    · rintro ⟨s,rfl⟩;exact ⟨s,(hD' s).symm⟩
    · rintro ⟨s,he⟩;exact ⟨s,Subtype.ext ((hD' s).trans he)⟩
  have hDis:Disjoint (range D.c) (range D'.c):=by rw [hr,hr'];exact hCC.preimage _
  have hDo(x:P)(hx:(x:ℂ)∈C.o):x∈D.o:=by
    obtain ⟨s,hs,he⟩:=hx;exact ⟨s,hs,Subtype.ext ((hD s).trans he)⟩
  have hDo'(x:P)(hx:(x:ℂ)∈C'.o):x∈D'.o:=by
    obtain ⟨s,hs,he⟩:=hx;exact ⟨s,hs,Subtype.ext ((hD' s).trans he)⟩
  let a':Fin N→unitInterval→P:=fun i t=>⟨a i t,hPS.symm ▸ (ha i).1.sub t⟩
  have hA:∀i,Continuous (a' i)∧Injective (a' i)∧a' i 0∈D.o∧a' i 1∈D'.o∧
      ∀t∈Ioo (0:unitInterval) 1,a' i t∉range D.c∧a' i t∉range D'.c:=by
    intro i
    refine ⟨(ha i).1.cont.subtype_mk _,fun s t he=>(ha i).1.inj (congrArg Subtype.val he),
      hDo _ (ha i).2.1,hDo' _ (ha i).2.2,?_⟩
    intro t ht
    rw [hr,hr']
    exact (ha i).1.int t ht
  have hNE:∀i j,i≠j→Disjoint (range (a' i)) (range (a' j))∧¬Hom univ D.o D'.o (a' i) (a' j):=by
    intro i j hij
    refine ⟨disjoint_left.2 ?_,?_⟩
    · rintro _ ⟨s,rfl⟩ ⟨t,he⟩
      exact disjoint_left.1 (hne i j hij).1 ⟨s,rfl⟩ ⟨t,congrArg Subtype.val he⟩
    · intro hH
      exact (hne i j hij).2 (hH.map continuous_subtype_val (fun x _=>pathComponentIn_subset x.2)
        (by rintro _ ⟨s,hs,rfl⟩;exact ⟨s,hs,(hD s).symm⟩)
        (by rintro _ ⟨s,hs,rfl⟩;exact ⟨s,hs,(hD' s).symm⟩))
  exact GeneralMultibrot.RouteArcCount.arcFor GeneralMultibrot.RouteSf.arcBound_all
    GeneralMultibrot.RouteArcCount.punctRank P hOver r hGP D D' hDis N a' hA hNE

end GeneralMultibrot.ActualPlanarMarkedRouteCount

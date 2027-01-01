/- Recovery reconstruction: actual finite thin Jordan marks in the
specified physical end charts. The true local monodromy bound is from
compact inverse islands; all contour positions are chosen before any
regular-frame lift. -/
module
public import GeneralMultibrot.ActualALThinMarkedMonodromy
public import GeneralMultibrot.ActualALSewnFiniteBuffers
public import GeneralMultibrot.ActualPrimitiveFixedHeightCollar
public import GeneralMultibrot.PrimitivePhysicalPunctureRank
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnSimultaneousMarks GeneralMultibrot.ActualALThinIslandSeparation
open GeneralMultibrot.ActualALThinMarkedMonodromy GeneralMultibrot.PrimitivePhysicalPunctureRank
open GeneralMultibrot.ActualFilledFineCover GeneralMultibrot.ActualFilledFineObstacles
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.ActualPrimitiveFixedHeightCollar GeneralMultibrot.RouteOrder
open GeneralMultibrot.RoutePunct (gen_homeo)
namespace GeneralMultibrot.ActualALSewnBufferedMarks
set_option maxHeartbeats 3700000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R)

theorem actual_buffered_thin_marks (hd:2≤d)(hCV:Disjoint Y' (criticalValueSet d c t))
    (Q:ZMod p→Set ℂ)(hQD:∀i,Q i⊆B.D)(hQc:∀i,IsCompact (Q i))
    (hQconn:∀i,IsPreconnected (Q i))(hQn:∀i,(Q i).Nontrivial)
    (hQDis:Pairwise (Disjoint on Q))(hCnt:∀i,(punctures R∩Q i).encard≤τ)
    (C:∀i,IslandData (τ:=τ) D (Q i))
    {X:Set ℂ}{φ θ P:ZMod p→ℂ→ℂ}{h ρ:ZMod p→ℝ}
    (hX:∀i,X⊆(Q i)ᶜ)(E:∀i,ExteriorPair (Q i) (φ i) (θ i))
    (U:∀i,UniversalEnd X (𝓝ˢ (Q i)) (θ i) (P i) (h i))
    (hρ:∀i,0<ρ i)(W:ZMod p→Set ℂ)(hWo:∀i,IsOpen (W i))(hQW:∀i,Q i⊆W i)
    (w:target R):
    ∃r:ZMod p→ℝ,∃M:LocalMarks (p:=p) (τ:=τ) D w,
      (∀i,0<r i∧r i<h i/2∧r i<ρ i)∧
      (∀i,TauCeti.IsJordanDomain (M.V i))∧
      (∀i,closure (M.V i)⊆B.D)∧
      (∀i,closure (M.V i)⊆W i)∧
      Pairwise (Disjoint on fun i=>closure (M.V i))∧
      (∀i,M.V i=Q i∪P i '' S (r i))∧
      (∀i,frontier (M.V i)=(fun t:ℝ=>P i ((t:ℂ)+(r i:ℂ)*I)) '' Icc 0 1)∧
      (∀i,Disjoint (frontier (M.V i)) (punctures R))∧
      (∀i,∀z∈A.D,R.G z∈frontier (M.V i)→deriv R.G z≠0)∧
      (∀i,(M.x i:target R).val∈Q i)∧
      ∀i,(sheetAt D w M i (M.primary i):ℂ)∈(C i).C (C i).primary:=by
  classical
  have hBuf(i:ZMod p):∃V:Set ℂ,IsOpen V∧Q i⊆V∧
      ∀S:Set ℂ,IsPreconnected S→S.Nonempty→S⊆A.D∩R.G⁻¹'V→
      ∃j,S∩R.G⁻¹'Q i⊆(C i).C j:=by
    obtain ⟨O,hOo,hCo,hOsub,hOd,V,hVo,hQV,hVD,hPre,hB⟩:=
      GeneralMultibrot.ActualALThinIslandSeparation.actual_sewn_prescribed_buffers R (hQD i)
        (C i).C (fun _=>univ) (C i).sub (C i).compact (C i).disj (C i).all
        (fun _=>isOpen_univ) (fun _=>subset_univ _)
    exact ⟨V,hVo,hQV,fun S hSc hSn hS=>by obtain ⟨j,_,h⟩:=hB S hSc hSn hS;exact ⟨j,h⟩⟩
  choose V hVo hQV hB using hBuf
  let O:ZMod p→Set ℂ:=fun i=>(W i∩V i)∩(punctures R\Q i)ᶜ
  have hOo(i:ZMod p):IsOpen (O i):=((hWo i).inter (hVo i)).inter
    ((D.punctureFinite.subset (sdiff_subset : punctures R\Q i⊆punctures R)).isClosed.isOpen_compl)
  have hQO(i:ZMod p):Q i⊆O i:=fun z hz=>⟨⟨hQW i hz,hQV i hz⟩,fun hh=>hh.2 hz⟩
  obtain ⟨O',hO',hQO',hOsub,hO'D,hDis⟩:=
    actual_disjoint_prescribed_compact_buffers B.Dopen Q O hQc hQD hQDis hOo hQO
  have hCompact(i:ZMod p):∃K₀:Set ℂ,IsCompact K₀∧Q i⊆interior K₀∧K₀⊆O' i:=by
    obtain ⟨K₀,h1,h2,h3⟩:=exists_compact_between (hQc i) (hO' i) (hQO' i)
    exact ⟨K₀,h1,h2,h3⟩
  choose K₀ hK₀ hQK hKO using hCompact
  have hCollar(i:ZMod p):∃r:ℝ,0<r∧r<h i/2∧r<ρ i∧∃D₀:Set ℂ,
      TauCeti.IsJordanDomain D₀∧D₀=Q i∪P i '' S r∧
      frontier D₀=(fun t:ℝ=>P i ((t:ℂ)+(r:ℂ)*I)) '' Icc 0 1∧
      closure D₀⊆K₀ i:=by
    obtain ⟨ε,hε,hInj⟩:=(U i).af.inj
    obtain ⟨δ,hδ,hLow⟩:=(U i).af.low (interior (K₀ i)) (isOpen_interior.mem_nhdsSet.2 (hQK i))
    let r:=min (min (h i/2) (ρ i)) (min ε δ)/2
    have hh:0<h i:=(U i).af.h_pos
    have hMin:0<min (min (h i/2) (ρ i)) (min ε δ):=lt_min (lt_min (half_pos hh) (hρ i)) (lt_min hε hδ)
    have hr:0<r:=half_pos hMin
    have hrH:r<h i/2:=(half_lt_self hMin).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hrρ:r<ρ i:=(half_lt_self hMin).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hrε:r<ε:=(half_lt_self hMin).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hrδ:r<δ:=(half_lt_self hMin).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨a,ha,har,hah,D₀,J,hEx,hFr,hFib⟩:=
      actual_complete_fixed_Jordan_collar (hQc i) (hQconn i) (hQn i).nonempty (hX i) (E i) (U i) hr
        (hrH.trans (half_lt_self hh)) hrε hInj
    have hEq:D₀=Q i∪P i '' S r:=by
      rw[hEx]
      ext z
      constructor
      · intro hz
        by_cases h:z∈Q i
        · exact Or.inl h
        · exact Or.inr ⟨hz,h⟩
      · rintro (hz|hz)
        · exact J.inner hz
        · exact hz.1
    refine ⟨r,hr,hrH,hrρ,D₀,J.jordan,hEq,hFr,closure_minimal ?_ (hK₀ i).isClosed⟩
    rw[hEq]
    refine union_subset ((hQK i).trans interior_subset) ?_
    rintro _ ⟨z,hz,rfl⟩
    exact interior_subset (hLow z ⟨hz.1,hz.2.trans (hrH.trans (half_lt_self hh))⟩ (hz.2.trans hrδ))
  choose r hr hRh hRρ V₀ hJ hEq hFr hCl using hCollar
  have hVQ(i:ZMod p):Q i⊆V₀ i:=hEq i ▸ subset_union_left
  have hVD(i:ZMod p):closure (V₀ i)⊆B.D:=(hCl i).trans ((hKO i).trans (hO'D i))
  have hVBuf(i:ZMod p):V₀ i⊆O i:=subset_closure.trans ((hCl i).trans ((hKO i).trans (hOsub i)))
  have hVDis:Pairwise (Disjoint on fun i=>closure (V₀ i)):=fun i j hn=>
    (hDis hn).mono ((hCl i).trans (hKO i)) ((hCl j).trans (hKO j))
  have hPunc(i:ZMod p):punctures R∩V₀ i⊆punctures R∩Q i:=fun z hz=>⟨hz.1,by
    by_contra h
    exact (hVBuf i hz.2).2 ⟨hz.1,h⟩⟩
  have hRank(i:ZMod p):Gen τ (localRegion R (V₀ i)):=by
    have hRel:↥(V₀ i\punctures R)≃ₜ ↥(localRegion R (V₀ i)):=
      {toFun:=fun x=>⟨⟨x.val,(hVD i) (subset_closure x.property.1),x.property.2⟩,x.property.1⟩
       invFun:=fun x=>⟨x.val.val,x.property,x.val.property.2⟩
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl
       continuous_toFun:=by fun_prop
       continuous_invFun:=by fun_prop}
    exact gen_homeo hRel (actual_full_punctured_rank (hJ i).isOpen (hJ i).isConnected (hJ i).isBounded
      (TauCeti.isPreconnected_compl_of_isPreconnected_frontier (hJ i).isOpen (hJ i).isJordanCurve_frontier.isConnected.isPreconnected)
      ((encard_le_encard (hPunc i)).trans (hCnt i)))
  have hPoint(i:ZMod p):(Q i\punctures R).Nonempty:=by
    by_contra h
    have hSub:Q i⊆punctures R:=fun z hz=>by by_contra hn;exact h ⟨z,hz,hn⟩
    exact ((hQconn i).infinite_of_nontrivial (hQn i)) (D.punctureFinite.subset hSub)
  obtain ⟨M,hM,hx,hPrim⟩:=actual_marks_from_local_geometry D w C V₀ (fun i=>(hJ i).isOpen) hVQ hRank hPoint hQD
    (fun i x γ hx a=>actual_thin_marked_monodromy_lt D w (C i) (hJ i).isOpen
      (fun z hz=>(hVBuf i hz).1.2) (hB i) x γ hx a)
  have hFReg(i:ZMod p):Disjoint (frontier (V₀ i)) (punctures R):=by
    refine disjoint_left.2 ?_
    intro z hz hP
    have hOmem:z∈O i:=(hOsub i) ((hKO i) ((hCl i) hz.1))
    have hQ:z∈Q i:=by by_contra h;exact hOmem.2 ⟨hP,h⟩
    exact hz.2 ((hJ i).isOpen.interior_eq.symm ▸ hVQ i hQ)
  have hExact:B.D∩B.Q ⁻¹'criticalValueSet d c t=punctures R:=
    exact_fine_obstacle_in_filled_chart B.CD B.HC (fun z hz=>B.QH (B.KV hz)) B.exterior hCV
  have hReg(i:ZMod p)(z:ℂ)(hz:z∈A.D)(hF:R.G z∈frontier (V₀ i)):deriv R.G z≠0:=by
    apply noncritical_filled_return_of_physical_avoidance hd c A.Dopen B.Dopen A.Qdiff B.Qdiff R.diff R.maps A.Qregular R.rel hz
    intro h
    exact disjoint_left.1 (hFReg i) hF (hExact ▸ ⟨R.maps hz,h⟩)
  refine ⟨r,M,fun i=>⟨hr i,hRh i,hRρ i⟩,?_,?_,?_,?_,?_,?_,?_,?_,hx,hPrim⟩
  · simpa only[hM] using hJ
  · simpa only[hM] using hVD
  · simp only [hM]
    intro i z hz
    exact ((hOsub i) ((hKO i) ((hCl i) hz))).1.1
  · simpa only[hM] using hVDis
  · simpa only[hM] using hEq
  · simpa only[hM] using hFr
  · simpa only[hM] using hFReg
  · simpa only[hM] using hReg

end GeneralMultibrot.ActualALSewnBufferedMarks

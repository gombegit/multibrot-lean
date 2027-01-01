/- Independent narrow generic real coarea cone for corrected frames; original source/namespace unchanged centrally. -/
/-
SPDX-License-Identifier: Apache-2.0
Actual finite transverse rectangle-family crossing measure on a
physical Galois surface. The measure is the source leaf measure lm X,
not an assumed crossing table. Countable local projection-chart coarea
is summed over all pairs of genuine rectangle regions.
-/
module
public import GeneralMultibrot.ActualPrimitivePseudoCoverCoarea
public import GeneralMultibrot.FoliatedRectangleFlow

@[expose] public section
open Set Function MeasureTheory Complex
open GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualPrimitivePseudoCoverCoarea
open scoped ENNReal Classical
namespace GeneralMultibrot.ActualPrimitivePseudoFiniteFlowCoarea
noncomputable section
set_option maxHeartbeats 3000000

variable {m : ℕ} (X : Fin m→ℝ)
def cell (i : Fin m) : Set (Fin m×ℝ) := {i} ×ˢ univ

lemma measurableCell (i : Fin m) : MeasurableSet (cell i) :=
  (measurableSet_singleton _).prod MeasurableSet.univ

/-- Exact restriction of the actual transverse measure to one rectangle. -/
theorem restrict_lm (i : Fin m) :
    (lm X).restrict (cell i)= (volume.restrict (Ioo 0 (X i))).map (Prod.mk i) := by
  ext S hS
  rw [Measure.restrict_apply hS,lm_apply (hS.inter (measurableCell i)),
    Measure.map_apply measurable_prodMk_left hS,Measure.restrict_apply (measurable_prodMk_left hS)]
  rw [Finset.sum_eq_single i]
  · congr 1
    ext x
    simp [cell]
  · intro j hj hne
    have h : ({x | (j,x)∈S ∧ (j,x)∈cell i} : Set ℝ)=∅ := by
      ext x; simp [cell,hne]
    simp [h]
  · simp

def pairLabel (i j : Fin m) : ℝ×ℝ→(Fin m×ℝ)×(Fin m×ℝ) :=
  Prod.map (Prod.mk i) (Prod.mk j)

/-- The actual product measure of coordinate pairs on two indexed
physical rectangles is at most their unweighted Euclidean product
measure. This is valid for every set of intersecting coordinate pairs,
without assuming it Borel. -/
theorem indexed_pair_measure (i j : Fin m) (V : Set (ℝ×ℝ)) :
    ((lm X).prod (lm X)) (pairLabel i j '' V) ≤ (volume.prod volume) V := by
  have hs : pairLabel i j '' V⊆cell i ×ˢ cell j := by
    rintro y ⟨⟨x,x'⟩,h,rfl⟩
    simp [pairLabel,cell]
  have he : MeasurableEmbedding (pairLabel i j) :=
    (measurableEmbedding_prodMk_left i).prodMap (measurableEmbedding_prodMk_left j)
  calc
    ((lm X).prod (lm X)) (pairLabel i j '' V) =
      (((lm X).prod (lm X)).restrict (cell i ×ˢ cell j)) (pairLabel i j '' V) :=
      (Measure.restrict_eq_self _ hs).symm
    _ = ((volume.restrict (Ioo 0 (X i))).prod (volume.restrict (Ioo 0 (X j)))) V := by
      rw [←Measure.prod_restrict,restrict_lm X i,restrict_lm X j,
        Measure.map_prod_map _ _ measurable_prodMk_left measurable_prodMk_left]
      change (Measure.map (pairLabel i j) _) (pairLabel i j '' V)=_
      rw [he.map_apply,he.injective.preimage_image]
    _ ≤ (volume.prod volume) V :=
      (Measure.le_iff'.1 (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)) V

section ActualSurface
variable {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
variable {G : S→ℂ} (hGc : Continuous G) {A : Measure S}
variable (hA : ∀ E,MeasurableSet E→ A E=∫⁻ z,((E∩G ⁻¹' {z}).encard:ℝ≥0∞))

/-- Actual region for a pair of indexed leaves. For the second family,
take the image under a chosen deck transformation of each selected
physical open/trimmed rectangle region, and pull the coordinate back
by its inverse. -/
def crossingPairs (R Q : Fin m→Set S) (u v : Fin m→S→ℂ) :
    Set ((Fin m×ℝ)×(Fin m×ℝ)) :=
  ⋃ i,⋃ j,pairLabel i j '' ((fun z : S=>((u i z).re,(v j z).re)) '' (R i∩Q j))

include hGc hA in
/-- The genuine crossing measure for a finite family on its physical
surface. Pairwise disjoint marked regions are exactly what guarantees
there is no extra multiplicative count of rectangle pairs. -/
theorem actual_finite_flow_coarea (R Q : Fin m→Set S) (u v : Fin m→S→ℂ)
    (gu gv : S→ℝ≥0∞) (hR : ∀ i,MeasurableSet (R i)) (hQ : ∀ j,MeasurableSet (Q j))
    (hRdis : Pairwise (Disjoint on R)) (hQdis : Pairwise (Disjoint on Q))
    (hLocal : ∀ i j, ∀ x : {z : S // z∈R i∩Q j},
      Nonempty (LocalPair (G:=G) (R i∩Q j) (u i) (v j) gu gv x.val)) :
    ((lm X).prod (lm X)) (crossingPairs R Q u v)≤∫⁻ z,gu z*gv z ∂A := by
  calc
    ((lm X).prod (lm X)) (crossingPairs R Q u v) ≤
        ∑' i,∑' j,((lm X).prod (lm X))
          (pairLabel i j '' ((fun z : S=>((u i z).re,(v j z).re)) '' (R i∩Q j))) := by
      unfold crossingPairs
      refine (measure_iUnion_le _).trans ?_
      exact tsum_le_tsum (fun i=>measure_iUnion_le _)
    _ ≤ ∑' i,∑' j,∫⁻ z in R i∩Q j,gu z*gv z ∂A := by
      apply tsum_le_tsum
      intro i
      apply tsum_le_tsum
      intro j
      refine (indexed_pair_measure X i j _).trans ?_
      exact actual_cover_coarea_of_local hGc.measurable hA hGc ((hR i).inter (hQ j)) (hLocal i j)
    _ = ∫⁻ z in ⋃ i,⋃ j,R i∩Q j,gu z*gv z ∂A := by
      rw [lintegral_iUnion]
      · apply tsum_congr
        intro i
        rw [lintegral_iUnion (fun j=>(hR i).inter (hQ j))
          (fun j j' hne=>(hQdis hne).mono inter_subset_right inter_subset_right)]
      · exact fun i=>MeasurableSet.iUnion (fun j=>(hR i).inter (hQ j))
      · intro i i' hne
        exact (hRdis hne).mono (iUnion_subset fun _=>inter_subset_left) (iUnion_subset fun _=>inter_subset_left)
    _ ≤ ∫⁻ z,gu z*gv z ∂A := by
      simpa only [Measure.restrict_univ] using
        (lintegral_mono_set (μ:=A) (f:=fun z=>gu z*gv z) (subset_univ (⋃ i,⋃ j,R i∩Q j)))

/-- Actual swept region of a selected collection of truncated vertical
leaf paths in one of the physical rectangle families. -/
def swept (pos : ((Fin m×ℝ)×ℝ)→S) (dom : Fin m×ℝ→Set ℝ)
    (L : Set (Fin m×ℝ)) (i : Fin m) : Set S :=
  pos '' {z | z.1∈L ∧ z.1.1=i ∧ z.2∈dom z.1}

lemma swept_meas {pos : ((Fin m×ℝ)×ℝ)→S} {dom : Fin m×ℝ→Set ℝ}
    (hpos : Measurable pos) (hdom : MeasurableSet {z : ((Fin m×ℝ)×ℝ) | z.2∈dom z.1})
    (hinj : InjOn pos {z | z.2∈dom z.1}) {L : Set (Fin m×ℝ)} (hL : MeasurableSet L) (i : Fin m) :
    MeasurableSet (swept pos dom L i) := by
  have hm : MeasurableSet {z : ((Fin m×ℝ)×ℝ) | z.1∈L ∧ z.1.1=i ∧ z.2∈dom z.1} :=
    (measurable_fst hL).inter (((measurable_fst.comp measurable_fst) (measurableSet_singleton i)).inter hdom)
  exact hm.image_of_measurable_injOn hpos (hinj.mono fun _ hz=>hz.2.2)

lemma swept_disj {pos : ((Fin m×ℝ)×ℝ)→S} {dom : Fin m×ℝ→Set ℝ}
    (hinj : InjOn pos {z | z.2∈dom z.1}) (L : Set (Fin m×ℝ)) :
    Pairwise (Disjoint on swept pos dom L) := by
  intro i j hne
  change Disjoint (swept pos dom L i) (swept pos dom L j)
  rw [Set.disjoint_left]
  rintro z ⟨a,ha,rfl⟩ ⟨b,hb,hba⟩
  have he := hinj ha.2.2 hb.2.2 hba.symm
  exact hne (ha.2.1.symm.trans ((congrArg (fun x=>x.1.1) he).trans hb.2.1))

/-- The exact physical crossing set of the lifted leaf family and its
deck translate, as it occurs in PrimitiveWalkLossB.Cover.coarea. -/
def actualCrossingSet (pos : ((Fin m×ℝ)×ℝ)→S) (dom : Fin m×ℝ→Set ℝ)
    (γ : S≃ᵐ S) (L L' : Set (Fin m×ℝ)) : Set ((Fin m×ℝ)×(Fin m×ℝ)) :=
  {z | z.1∈L ∧ z.2∈L' ∧ ∃ t∈dom z.1,∃ t'∈dom z.2,pos (z.1,t)=γ (pos (z.2,t'))}

/-- The finite coordinate-pair model is exactly the actual set of
intersecting physical path leaves. Real and imaginary coordinates are
provided by the actual chart inverse, not by an assumed crossing relation. -/
theorem actual_crossing_set_eq {pos : ((Fin m×ℝ)×ℝ)→S} {dom : Fin m×ℝ→Set ℝ}
    (γ : S≃ᵐ S) (L L' : Set (Fin m×ℝ)) (u : Fin m→S→ℂ)
    (hInv : ∀ i x y,y∈dom (i,x)→u i (pos ((i,x),y))=(x:ℂ)+y*I) :
    actualCrossingSet pos dom γ L L' =
      crossingPairs (swept pos dom L) (fun j=>γ '' swept pos dom L' j) u
        (fun j z=>u j (γ.symm z)) := by
  ext ⟨⟨i,x⟩,⟨j,x'⟩⟩
  constructor
  · rintro ⟨hL,hL',y,hy,y',hy',h⟩
    refine mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨j,?_⟩⟩
    refine ⟨((u i (pos ((i,x),y))).re,(u j (γ.symm (pos ((i,x),y)))).re),?_,?_⟩
    · refine ⟨pos ((i,x),y),⟨⟨((i,x),y),⟨hL,rfl,hy⟩,rfl⟩,?_⟩,rfl⟩
      exact ⟨pos ((j,x'),y'),⟨((j,x'),y'),⟨hL',rfl,hy'⟩,rfl⟩,h.symm⟩
    · simp only [pairLabel,Prod.map_apply,Prod.mk.injEq,true_and]
      rw [hInv _ _ _ hy,h,γ.symm_apply_apply,hInv _ _ _ hy']
      simp
  · intro h
    obtain ⟨i₀,h⟩ := mem_iUnion.1 h
    obtain ⟨j₀,h⟩ := mem_iUnion.1 h
    obtain ⟨_,⟨z,⟨⟨⟨⟨i₁,x₁⟩,y⟩,⟨hL,hi,hy⟩,hpos⟩,
      ⟨w,⟨⟨⟨j₁,x₂⟩,y'⟩,⟨hL',hj,hy'⟩,hpos'⟩,hw⟩⟩,rfl⟩,he⟩ := h
    simp only at hi hj
    subst i₁
    subst j₁
    have eqz : pos ((i₀,x₁),y)=γ (pos ((j₀,x₂),y')) := by rw [hpos,hpos',hw]
    have e1 : (u i₀ z).re=x₁ := by rw [←hpos,hInv _ _ _ hy];simp
    have e2 : (u j₀ (γ.symm z)).re=x₂ := by rw [←hw,γ.symm_apply_apply,←hpos',hInv _ _ _ hy'];simp
    have hEq : ((i₀,x₁),(j₀,x₂))=((i,x),(j,x')) := by
      simpa only [pairLabel,Prod.map_apply,e1,e2] using he
    have hi₀ : i₀=i := congrArg (fun x : (Fin m×ℝ)×(Fin m×ℝ)=>x.1.1) hEq
    have hx₁ : x₁=x := congrArg (fun x : (Fin m×ℝ)×(Fin m×ℝ)=>x.1.2) hEq
    have hj₀ : j₀=j := congrArg (fun x : (Fin m×ℝ)×(Fin m×ℝ)=>x.2.1) hEq
    have hx₂ : x₂=x' := congrArg (fun x : (Fin m×ℝ)×(Fin m×ℝ)=>x.2.2) hEq
    subst i₀;subst x₁;subst j₀;subst x₂
    exact ⟨hL,hL',y,hy,y',hy',eqz⟩

include hGc hA in
/-- Source coarea for ACTUAL path positions, actual deck translate,
actual selected transverse leaves and actual sheet-count area. The
remaining local inputs are differential coordinate identities on the
physical overlapping smoothed rectangles. -/
theorem actual_deck_crossing_coarea
    {pos : ((Fin m×ℝ)×ℝ)→S} {dom : Fin m×ℝ→Set ℝ}
    (hpos : Measurable pos) (hdom : MeasurableSet {z : ((Fin m×ℝ)×ℝ) | z.2∈dom z.1})
    (hinj : InjOn pos {z | z.2∈dom z.1}) (γ : S≃ᵐ S)
    (L L' : Set (Fin m×ℝ)) (hL : MeasurableSet L) (hL' : MeasurableSet L')
    (u : Fin m→S→ℂ) (hInv : ∀ i x y,y∈dom (i,x)→u i (pos ((i,x),y))=(x:ℂ)+y*I)
    (gu gv : S→ℝ≥0∞)
    (hLocal : ∀ i j,∀ x : {z : S // z∈swept pos dom L i∩(γ '' swept pos dom L' j)},
      Nonempty (LocalPair (G:=G) (swept pos dom L i∩(γ '' swept pos dom L' j))
        (u i) (fun z=>u j (γ.symm z)) gu (fun z=>gv (γ.symm z)) x.val)) :
    ((lm X).prod (lm X)) (actualCrossingSet pos dom γ L L')≤∫⁻ z,gu z*gv (γ.symm z) ∂A := by
  rw [actual_crossing_set_eq γ L L' u hInv]
  refine actual_finite_flow_coarea X hGc hA _ _ _ _ _ _
    (swept_meas hpos hdom hinj hL) (fun j=>γ.measurableEmbedding.measurableSet_image.2 (swept_meas hpos hdom hinj hL' j))
    (swept_disj hinj L) ?_ hLocal
  intro i j hne
  change Disjoint (γ '' swept pos dom L' i) (γ '' swept pos dom L' j)
  rw [Set.disjoint_left]
  rintro z ⟨x,hx,rfl⟩ ⟨y,hy,hEq⟩
  exact Set.disjoint_left.1 (swept_disj hinj L' hne) hx (by rw [←γ.injective hEq];exact hy)

/-- A physical inverse rectangle coordinate is injective on the actual
swept region, because it recovers both the original transverse label
and the original height. -/
lemma swept_coordinate_inj {pos : ((Fin m×ℝ)×ℝ)→S} {dom : Fin m×ℝ→Set ℝ}
    (L : Set (Fin m×ℝ)) (u : Fin m→S→ℂ)
    (hInv : ∀ i x y,y∈dom (i,x)→u i (pos ((i,x),y))=(x:ℂ)+y*I) (i : Fin m) :
    InjOn (u i) (swept pos dom L i) := by
  rintro a ⟨⟨⟨j,x⟩,y⟩,⟨hL,hi,hy⟩,rfl⟩ b ⟨⟨⟨j',x'⟩,y'⟩,⟨hL',hi',hy'⟩,rfl⟩ he
  simp only at hi hi'
  subst j;subst j'
  rw [hInv _ _ _ hy,hInv _ _ _ hy'] at he
  have hx := congrArg Complex.re he
  have hY := congrArg Complex.im he
  simp at hx hY
  rw [hx,hY]

/-- The actual restricted vertical image is inside the original height
one rectangle over exactly the selected transverse coordinates. -/
lemma swept_coordinate_sub {pos : ((Fin m×ℝ)×ℝ)→S} {dom : Fin m×ℝ→Set ℝ}
    (L : Set (Fin m×ℝ)) (u : Fin m→S→ℂ)
    (hInv : ∀ i x y,y∈dom (i,x)→u i (pos ((i,x),y))=(x:ℂ)+y*I)
    (hdom_height : ∀ i x y,y∈dom (i,x)→x∈Ioo 0 (X i) ∧ y∈Ioo 0 1) (i : Fin m) :
    u i '' swept pos dom L i ⊆ ({x | (i,x)∈L}∩Ioo 0 (X i)) ×ℂ Ioo 0 1 := by
  rintro z ⟨_,⟨⟨⟨j,x⟩,y⟩,⟨hL,hi,hy⟩,rfl⟩,rfl⟩
  simp only at hi
  subst j
  rw [hInv _ _ _ hy]
  have hh := hdom_height i x y hy
  exact ⟨by simpa using And.intro hL hh.1,by simpa using hh.2⟩

include hGc hA in
/-- Source global gradient energy on all selected actual physical leaves.
True sheet charts, genuine inverse coordinate maps and the original
local smoothing dilatation are the hypotheses: no integrated energy
inequality is assumed. -/
theorem actual_finite_gradient_energy
    {pos : ((Fin m×ℝ)×ℝ)→S} {dom : Fin m×ℝ→Set ℝ}
    (hpos : Measurable pos) (hdom : MeasurableSet {z : ((Fin m×ℝ)×ℝ) | z.2∈dom z.1})
    (hinj : InjOn pos {z | z.2∈dom z.1}) (L : Set (Fin m×ℝ)) (hL : MeasurableSet L)
    (u : Fin m→S→ℂ) (hInv : ∀ i x y,y∈dom (i,x)→u i (pos ((i,x),y))=(x:ℂ)+y*I)
    (hdom_height : ∀ i x y,y∈dom (i,x)→x∈Ioo 0 (X i) ∧ y∈Ioo 0 1)
    (g : S→ℝ≥0∞) (h0 : ∀ z∉⋃ i,swept pos dom L i,g z=0)
    {κ : ℝ} (hκ : 0≤κ)
    (P : ∀ i,Patches (G:=G) (swept pos dom L i) (u i) ((swept pos dom L i).indicator g))
    (hP_inj : ∀ i n,InjOn ((P i).one n) ((P i).op n))
    (hP_dil : ∀ i n z,z∈(P i).op n→
      ‖fderiv ℝ ((P i).one n) z‖^2≤κ*|(fderiv ℝ ((P i).one n) z).det|) :
    Measurable g ∧ (∫⁻ z,g z^2 ∂A) ≤ ENNReal.ofReal κ*(lm X) L := by
  let R (i : Fin m) := swept pos dom L i
  have hR (i : Fin m) : MeasurableSet (R i) := swept_meas hpos hdom hinj hL i
  have hD : Pairwise (Disjoint on R) := swept_disj hinj L
  have hgm (i : Fin m) : Measurable ((R i).indicator g) :=
    (P i).actual_gradient_meas hGc.measurable (fun z hz=>by simp [hz])
  have hsum : g=fun z=>∑' i,(R i).indicator g z := by
    funext z
    by_cases hz : z∈⋃ i,R i
    · obtain ⟨i,hi⟩ := mem_iUnion.1 hz
      rw [tsum_eq_single i]
      · rw [indicator_of_mem hi]
      · intro j hj
        have hh : z∉R j := fun h=>Set.disjoint_left.1 (hD hj) h hi
        simp [hh]
    · rw [h0 z hz]
      symm
      have hn : ∀ i,(R i).indicator g z=0 := fun i=>by
        have hh : z∉R i := fun h=>hz (mem_iUnion.2 ⟨i,h⟩)
        simp [hh]
      simp [hn]
  have hg : Measurable g := by rw [hsum];exact Measurable.tsum hgm
  have hregion (i : Fin m) : (∫⁻ z in R i,g z^2 ∂A)≤
      ENNReal.ofReal κ*volume ({x | (i,x)∈L}∩Ioo 0 (X i)) := by
    have h := (P i).actual_gradient_energy hGc.measurable hA
      (swept_coordinate_inj L u hInv i) (hP_inj i) hκ (hP_dil i)
      ({x | (i,x)∈L}∩Ioo 0 (X i)) ((measurable_prodMk_left hL).inter measurableSet_Ioo)
      (swept_coordinate_sub X L u hInv hdom_height i)
    refine le_of_eq_of_le ?_ h
    exact setLIntegral_congr_fun (μ:=A) (hR i) (fun z hz=>by rw [indicator_of_mem hz])
  refine ⟨hg,?_⟩
  have he : (⋃ i,R i).indicator (fun z=>g z^2)=fun z=>g z^2 := by
    funext z
    by_cases hz : z∈⋃ i,R i
    · rw [indicator_of_mem hz]
    · simp [hz,h0 z hz]
  calc
    (∫⁻ z,g z^2 ∂A)=∫⁻ z in ⋃ i,R i,g z^2 ∂A := by
      rw [←lintegral_indicator (MeasurableSet.iUnion hR),he]
    _=∑' i,∫⁻ z in R i,g z^2 ∂A := lintegral_iUnion (μ:=A) hR hD (fun z=>g z^2)
    _≤∑' i,ENNReal.ofReal κ*volume ({x | (i,x)∈L}∩Ioo 0 (X i)) := tsum_le_tsum hregion
    _=ENNReal.ofReal κ*(lm X) L := by rw [ENNReal.tsum_mul_left,tsum_fintype,lm_apply hL]

end ActualSurface
end
end GeneralMultibrot.ActualPrimitivePseudoFiniteFlowCoarea

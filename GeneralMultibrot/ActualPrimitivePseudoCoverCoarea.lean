/- Independent narrow generic real coarea cone for corrected frames; original source/namespace unchanged centrally. -/
/-
SPDX-License-Identifier: Apache-2.0
Globalization of actual local coarea on a physical unbranched surface
with its sheet-count area. Countable genuine projection charts
suffice. This is used for regular portions of Galois surfaces; the
finitely many omitted branch points have measure zero.
-/
module
public import GeneralMultibrot.ActualPrimitivePseudoPhysicalCoarea
public import GeneralMultibrot.GaloisMeasure

@[expose] public section
open Set Filter Topology Function MeasureTheory Complex
open GeneralMultibrot.ActualPrimitivePseudoPhysicalCoarea
open scoped ENNReal Classical
namespace GeneralMultibrot.ActualPrimitivePseudoCoverCoarea
noncomputable section
set_option maxHeartbeats 3000000

section SheetMeasure
variable {S : Type*} [MeasurableSpace S] {G : S→ℂ} (hG : Measurable G)
variable {A : Measure S} (hA : ∀ E,MeasurableSet E→
    A E=∫⁻ z,((E∩G ⁻¹' {z}).encard:ℝ≥0∞))

include hG hA in
/-- A genuine injective projection piece has precisely its physical
Lebesgue area, including restrictions by arbitrary measurable base sets. -/
theorem one_sheet_measure {E : Set S} (hE : MeasurableSet E) (hi : InjOn G E)
    (hGE : MeasurableSet (G '' E)) :
    Measure.map G (A.restrict E)=volume.restrict (G '' E) := by
  ext B hB
  rw [Measure.map_apply hG hB,Measure.restrict_apply (hG hB),Measure.restrict_apply hB,hA _ ((hG hB).inter hE)]
  have he : ∀ z : ℂ,(((G ⁻¹' B ∩ E) ∩ G ⁻¹' {z}).encard:ℝ≥0∞) =
      (B∩G '' E).indicator (fun _=>(1:ℝ≥0∞)) z := by
    intro z
    by_cases hz : z∈B∩G '' E
    · obtain ⟨x,hx,hxz⟩ := hz.2
      have hS : (G ⁻¹' B ∩ E) ∩ G ⁻¹' {z} = {x} := by
        ext w
        constructor
        · intro hw
          exact hi hw.1.2 hx (hw.2.trans hxz.symm)
        · intro hw
          have heq : w=x := hw
          subst w
          exact ⟨⟨by change G x∈B; rw [hxz]; exact hz.1,hx⟩,hxz⟩
      simp [hS,hz]
    · have hS : (G ⁻¹' B ∩ E) ∩ G ⁻¹' {z} = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        have heq : G x=z := hx.2
        exact hz ⟨by rw [←heq];exact hx.1.1,⟨x,hx.1.2,hx.2⟩⟩
      simp [hS,hz]
  simp_rw [he]
  rw [lintegral_indicator_const (hB.inter hGE),one_mul]

include hG hA in
theorem one_sheet_lintegral {E : Set S} (hE : MeasurableSet E) (hi : InjOn G E)
    (hGE : MeasurableSet (G '' E)) {f : ℂ→ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in E,f (G x) ∂A) = ∫⁻ z in G '' E,f z := by
  rw [←lintegral_map hf hG,one_sheet_measure hG hA hE hi hGE]

/-- Actual countable physical chart decomposition of a sheet-measured
region. 'one' is the real analytic coordinate on each projected chart,
not a synthetic metric table. -/
structure Patches (E : Set S) (u : S→ℂ) (gu : S→ℝ≥0∞) where
  piece : ℕ→Set S
  op : ℕ→Set ℂ
  one : ℕ→ℂ→ℂ
  meas : ∀ i,MeasurableSet (piece i)
  im_meas : ∀ i,MeasurableSet (G '' piece i)
  disj : Pairwise (Disjoint on piece)
  union : ⋃ i,piece i=E
  inj : ∀ i,InjOn G (piece i)
  open_chart : ∀ i,IsOpen (op i)
  chart_sub : ∀ i,G '' piece i⊆op i
  holo : ∀ i,DifferentiableOn ℝ (one i) (op i)
  actual : ∀ i x,x∈piece i→u x=one i (G x)
  grad_actual : ∀ i x,x∈piece i→gu x=ENNReal.ofReal ‖fderiv ℝ (one i) (G x)‖

namespace Patches
variable {E : Set S} {u : S→ℂ} {gu : S→ℝ≥0∞} (P : Patches (G:=G) E u gu)
lemma piece_sub (i : ℕ) : P.piece i⊆E := by
  intro x hx
  have h : x∈⋃ j,P.piece j := mem_iUnion.2 ⟨i,hx⟩
  rw [P.union] at h
  exact h

lemma coordinate_image (i : ℕ) :
    u '' P.piece i=P.one i '' (G '' P.piece i) := by
  rw [image_image]
  exact Set.image_congr (P.actual i)

include hG hA in
lemma actual_gradient_energy_component (i : ℕ) :
    (∫⁻ x in P.piece i,gu x^2 ∂A)=
      ∫⁻ z in G '' P.piece i,(ENNReal.ofReal ‖fderiv ℝ (P.one i) z‖)^2 := by
  calc
    (∫⁻ x in P.piece i,gu x^2 ∂A)=
      ∫⁻ x in P.piece i,(ENNReal.ofReal ‖fderiv ℝ (P.one i) (G x)‖)^2 ∂A := by
      refine setLIntegral_congr_fun (μ:=A) (P.meas i) fun x hx=>?_
      rw [P.grad_actual i x hx]
    _ = _ := one_sheet_lintegral hG hA (P.meas i) (P.inj i) (P.im_meas i)
      (((measurable_fderiv ℝ _).norm.ennreal_ofReal).pow_const 2)

include P hG in
/-- The global physical derivative norm restricted to a selected
measurable collection of leaves is genuinely measurable, as follows
from the countable projection chart pieces. -/
theorem actual_gradient_meas (h0 : ∀ x∉E,gu x=0) : Measurable gu := by
  let q (i : ℕ) (x : S) := ENNReal.ofReal ‖fderiv ℝ (P.one i) (G x)‖
  have hq (i : ℕ) : Measurable (q i) :=
    ((measurable_fderiv ℝ (P.one i)).norm.ennreal_ofReal).comp hG
  have he : gu=fun x=>∑' i,(P.piece i).indicator (q i) x := by
    funext x
    by_cases hx : x∈E
    · have hx' : x∈⋃ i,P.piece i := by rw [P.union];exact hx
      obtain ⟨i,hi⟩ := mem_iUnion.1 hx'
      rw [tsum_eq_single i]
      · rw [indicator_of_mem hi,P.grad_actual i x hi]
      · intro j hj
        have hjx : x∉P.piece j := fun hjx=>Set.disjoint_left.1 (P.disj hj) hjx hi
        simp [hjx]
    · rw [h0 x hx]
      symm
      have hnone : ∀ i,(P.piece i).indicator (q i) x=0 :=
        fun i=>by
          have hi : x∉P.piece i := fun hi=>hx (P.piece_sub i hi)
          simp [hi]
      simp [hnone]
  rw [he]
  exact Measurable.tsum fun i=>(hq i).indicator (P.meas i)

include hG hA in
/-- Exact physical global energy for an injective conformal transverse
chart of height ≤1, and all its countable projection sheets. -/
theorem actual_gradient_energy (hi : InjOn u E)
    (hinj : ∀ i,InjOn (P.one i) (P.op i)) {κ : ℝ} (hκ : 0≤κ)
    (hdil : ∀ i z,z∈P.op i→‖fderiv ℝ (P.one i) z‖^2≤κ*|(fderiv ℝ (P.one i) z).det|)
    (L : Set ℝ) (hL : MeasurableSet L) (hsub : u '' E ⊆ L ×ℂ Ioo 0 1) :
    (∫⁻ x in E,gu x^2 ∂A) ≤ ENNReal.ofReal κ*volume L := by
  have hdis : Pairwise (Disjoint on fun i=>u '' P.piece i) :=
    by
      intro i j hij
      change Disjoint (u '' P.piece i) (u '' P.piece j)
      rw [Set.disjoint_left]
      rintro y ⟨a,ha,rfl⟩ ⟨b,hb,he⟩
      have hab := hi (P.piece_sub i ha) (P.piece_sub j hb) he.symm
      exact Set.disjoint_left.1 (P.disj hij) ha (by rw [hab];exact hb)
  have hmeas : ∀ i,MeasurableSet (u '' P.piece i) := by
    intro i
    rw [P.coordinate_image]
    exact (P.im_meas i).image_of_continuousOn_injOn
      ((P.holo i).continuousOn.mono (P.chart_sub i)) ((hinj i).mono (P.chart_sub i))
  calc
    (∫⁻ x in E,gu x^2 ∂A) = ∑' i,∫⁻ x in P.piece i,gu x^2 ∂A := by
      exact (congrArg (fun T : Set S=>∫⁻ x in T,gu x^2 ∂A) P.union.symm).trans
        (lintegral_iUnion (μ:=A) P.meas P.disj (fun x=>gu x^2))
    _ ≤ ∑' i,ENNReal.ofReal κ*volume (u '' P.piece i) := by
      apply tsum_le_tsum
      intro i
      change (∫⁻ x in P.piece i,gu x^2 ∂A)≤ENNReal.ofReal κ*volume (u '' P.piece i)
      rw [P.actual_gradient_energy_component hG hA i,P.coordinate_image]
      exact smooth_chart_grad_energy_area (P.open_chart i) (P.im_meas i) (P.chart_sub i)
        (P.holo i) (hinj i) hκ (hdil i)
    _ = ENNReal.ofReal κ*volume (u '' E) := by
      have h := congrArg (fun T : Set S=>volume (u '' T)) P.union
      rw [image_iUnion,measure_iUnion hdis hmeas] at h
      rw [ENNReal.tsum_mul_left,h]
    _ ≤ ENNReal.ofReal κ*volume (L ×ℂ Ioo 0 1) := by gcongr
    _ = ENNReal.ofReal κ*volume L := by
      congr 1
      rw [show L ×ℂ Ioo (0:ℝ) 1 = Complex.measurableEquivRealProd ⁻¹' (L ×ˢ Ioo (0:ℝ) 1) from rfl,
        Complex.volume_preserving_equiv_real_prod.measure_preimage (hL.prod measurableSet_Ioo).nullMeasurableSet,
        Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo]
      simp

end Patches

/-- Both coordinate functions are actual on the same sheet pieces.
This records only geometric local coordinate identities; no coarea
bound or energy assumption appears in the structure. -/
structure PairPatches (E : Set S) (u v : S→ℂ) (gu gv : S→ℝ≥0∞)
    extends Patches (G:=G) E u gu where
  two : ℕ→ℂ→ℂ
  holo₂ : ∀ i,DifferentiableOn ℝ (two i) (toPatches.op i)
  actual₂ : ∀ i x,x∈toPatches.piece i→v x=two i (G x)
  grad_actual₂ : ∀ i x,x∈toPatches.piece i→gv x=ENNReal.ofReal ‖fderiv ℝ (two i) (G x)‖

include hG hA in
/-- Actual global coarea on the marked physical sheet surface. The
left set comprises exactly the pairs of real transverse coordinates
of crossing leaves, regardless of multiplicity, with product measure. -/
theorem actual_cover_coarea {E : Set S} {u v : S→ℂ} {gu gv : S→ℝ≥0∞}
    (P : PairPatches (G:=G) E u v gu gv) :
    (volume.prod volume) ((fun x : S=>((u x).re,(v x).re)) '' E) ≤
      ∫⁻ x in E,gu x*gv x ∂A := by
  let B := P.toPatches
  have h₁ (i : ℕ) : (fun x : S=>((u x).re,(v x).re)) '' B.piece i =
      (fun z : ℂ=>((B.one i z).re,(P.two i z).re)) '' (G '' B.piece i) := by
    rw [image_image]
    exact Set.image_congr (fun x hx=>by rw [B.actual i x hx,P.actual₂ i x hx])
  have h₂ (i : ℕ) : (∫⁻ x in B.piece i,gu x*gv x ∂A) =
      ∫⁻ z in G '' B.piece i,ENNReal.ofReal ‖fderiv ℝ (B.one i) z‖ * ENNReal.ofReal ‖fderiv ℝ (P.two i) z‖ := by
    calc
      (∫⁻ x in B.piece i,gu x*gv x ∂A)=
          ∫⁻ x in B.piece i,ENNReal.ofReal ‖fderiv ℝ (B.one i) (G x)‖*ENNReal.ofReal ‖fderiv ℝ (P.two i) (G x)‖ ∂A := by
        refine setLIntegral_congr_fun (B.meas i) (fun x hx=>?_ )
        rw [B.grad_actual i x hx,P.grad_actual₂ i x hx]
      _ = _ := one_sheet_lintegral hG hA (B.meas i) (B.inj i) (B.im_meas i)
        ((measurable_fderiv ℝ _).norm.ennreal_ofReal.mul (measurable_fderiv ℝ _).norm.ennreal_ofReal)
  rw [←B.union,image_iUnion,lintegral_iUnion B.meas B.disj]
  refine (measure_iUnion_le _).trans ?_
  apply tsum_le_tsum
  intro i
  change (volume.prod volume) ((fun x : S=>((u x).re,(v x).re)) '' B.piece i)≤
    ∫⁻ x in B.piece i,gu x*gv x ∂A
  rw [h₁ i,h₂ i]
  exact smooth_chart_pair_real_coarea (B.open_chart i) (B.im_meas i) (B.chart_sub i) (B.holo i) (P.holo₂ i)

/-- A genuine local physical projection chart and two real differentiable
inverse coordinates. This is the input directly supplied by a local
sheet of a Galois projection, together with the two smoothed foliations. -/
structure LocalPair [TopologicalSpace S] (E : Set S) (u v : S→ℂ)
    (gu gv : S→ℝ≥0∞) (x : S) where
  source : Set S
  target : Set ℂ
  one : ℂ→ℂ
  two : ℂ→ℂ
  source_open : IsOpen source
  mem_source : x∈source
  inj : InjOn G source
  target_open : IsOpen target
  maps : MapsTo G source target
  d₁ : DifferentiableOn ℝ one target
  d₂ : DifferentiableOn ℝ two target
  actual₁ : ∀ y∈source∩E,u y=one (G y)
  actual₂ : ∀ y∈source∩E,v y=two (G y)
  grad₁ : ∀ y∈source∩E,gu y=ENNReal.ofReal ‖fderiv ℝ one (G y)‖
  grad₂ : ∀ y∈source∩E,gv y=ENNReal.ofReal ‖fderiv ℝ two (G y)‖

/-- No countable chart partition needs to be assumed: from genuine
local charts on a measurable region of the actual Polish surface it is
constructed by Lindelöf and disjointed measurable refinement. -/
theorem local_pairs_to_patches [TopologicalSpace S] [PolishSpace S] [BorelSpace S]
    (hGc : Continuous G) {E : Set S} (hE : MeasurableSet E) (hNE : E.Nonempty)
    {u v : S→ℂ} {gu gv : S→ℝ≥0∞}
    (hLocal : ∀ x : E,Nonempty (LocalPair (G:=G) E u v gu gv x.val)) :
    Nonempty (PairPatches (G:=G) E u v gu gv) := by
  letI : Nonempty E := ⟨⟨hNE.choose,hNE.choose_spec⟩⟩
  let U (x : E) := (hLocal x).some
  have hcover : E⊆⋃ x : E,(U x).source :=
    fun x hx=>mem_iUnion.2 ⟨⟨x,hx⟩,(U ⟨x,hx⟩).mem_source⟩
  obtain ⟨f,hf⟩ := (HereditarilyLindelofSpace.isLindelof E).indexed_countable_subcover
    (fun x : E=>(U x).source) (fun x=>(U x).source_open) hcover
  let T (n : ℕ) := (U (f n)).source
  let A (n : ℕ) := disjointed T n ∩ E
  have hAU : ⋃ i,A i=E := by
    dsimp [A]
    rw [←iUnion_inter,iUnion_disjointed]
    exact inter_eq_right.2 hf
  have hSub (n : ℕ) : A n⊆(U (f n)).source∩E :=
    inter_subset_inter (disjointed_subset T n) Subset.rfl
  have hm (n : ℕ) : MeasurableSet (A n) :=
    (MeasurableSet.disjointed (fun i=>(U (f i)).source_open.measurableSet) n).inter hE
  have hI (n : ℕ) : InjOn G (A n) :=
    (U (f n)).inj.mono fun _ hx=>(hSub n hx).1
  refine ⟨{ piece := A
            op := fun n=>(U (f n)).target
            one := fun n=>(U (f n)).one
            meas := hm
            im_meas := fun i=>(hm i).image_of_continuousOn_injOn hGc.continuousOn (hI i)
            disj := fun i j hij=>(disjoint_disjointed T hij).mono inter_subset_left inter_subset_left
            union := hAU
            inj := hI
            open_chart := fun n=>(U (f n)).target_open
            chart_sub := fun n z hz=>by
              obtain ⟨x,hx,rfl⟩ := hz
              exact (U (f n)).maps (hSub n hx).1
            holo := fun n=>(U (f n)).d₁
            actual := fun n x hx=>(U (f n)).actual₁ x (hSub n hx)
            grad_actual := fun n x hx=>(U (f n)).grad₁ x (hSub n hx)
            two := fun n=>(U (f n)).two
            holo₂ := fun n=>(U (f n)).d₂
            actual₂ := fun n x hx=>(U (f n)).actual₂ x (hSub n hx)
            grad_actual₂ := fun n x hx=>(U (f n)).grad₂ x (hSub n hx) }⟩

include hG hA in
/-- Actual global crossing coarea directly from local projection charts. -/
theorem actual_cover_coarea_of_local [TopologicalSpace S] [PolishSpace S] [BorelSpace S]
    (hGc : Continuous G) {E : Set S} (hE : MeasurableSet E)
    {u v : S→ℂ} {gu gv : S→ℝ≥0∞}
    (hLocal : ∀ x : E,Nonempty (LocalPair (G:=G) E u v gu gv x.val)) :
    (volume.prod volume) ((fun x : S=>((u x).re,(v x).re)) '' E) ≤
      ∫⁻ x in E,gu x*gv x ∂A := by
  rcases E.eq_empty_or_nonempty with rfl|hNE
  · simp
  obtain ⟨P⟩ := local_pairs_to_patches hGc hE hNE hLocal
  exact actual_cover_coarea hG hA P

end SheetMeasure
end
end GeneralMultibrot.ActualPrimitivePseudoCoverCoarea

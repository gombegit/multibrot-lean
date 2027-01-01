/- Finite boundary exceptions for the actual closed canonical harmonic
leaves and ensuing closed-leaf small-overlap. All other physical
island contours are genuine analytic canonical level curves, so a
competing harmonic leaf has finitely many true contour contacts.
-/
module
public import GeneralMultibrot.ActualAnnularTransverseOverlap

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory Complex Metric
open scoped ENNReal
open GeneralMultibrot.ActualPlanarLevelArch GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualAnalyticRingLevel GeneralMultibrot.ActualHarmonicLeafSegments
open GeneralMultibrot.ActualPlanarHarmonicSys GeneralMultibrot.ActualClosedHarmonicStrip
open GeneralMultibrot.ActualAnnularTransverseOverlap GeneralMultibrot.ActualMeasuredAnnularLeaves
open GeneralMultibrot.ActualMeasuredVerticalWidth GeneralMultibrot.BoundedCoverWidth
namespace GeneralMultibrot.ActualClosedHarmonicOverlap
set_option maxHeartbeats 8000000

/-- Any actual continuous completion of the specified canonical chart
has the true physical boundary values and exact deck fibers, by density
of the open strip. In particular applies to the chosen actual Sys. -/
theorem actual_closed_chart_properties {V K:Set ℂ} (hV:TauCeti.IsJordanDomain V) (D:LevelDisk K)
    (hNest:closure K⊆V) (C:RingCoordinates V (closure K)) {F:ℂ→ℂ}
    (hFc:ContinuousOn F (closedStrip C.h)) (hFE:EqOn F (fun z=>C.P (I*z)) (verticalStrip C.h)):
    (∀x:ℝ,closedLeaf F C.h x 0∈frontier V)∧
    (∀x:ℝ,closedLeaf F C.h x C.h∈frontier K)∧
    (∀z∈closedStrip C.h,∀w∈closedStrip C.h,F z=F w↔∃n:ℤ,w=z+(n:ℂ)*I):=by
  obtain ⟨M⟩:=marked_ring_height_exists hV.isOpen D.jordan.isCompact_closure hNest C
  obtain ⟨F',hF'c,hF'E,hF'0,hF'1,hFib,_⟩:=actual_closed_harmonic_strip hV D.jordan.isCompact_closure hNest C M
    D.ambientOpen D.coreCompact D.coreNonempty D.C D.M D.spos D.slt D.closure_eq
  have hCl:closure (verticalStrip C.h)=closedStrip C.h:=by
    change closure (Complex.re ⁻¹' Ioo 0 C.h)=Complex.re ⁻¹' Icc 0 C.h
    rw [Complex.closure_preimage_re,closure_Ioo C.chart.af.h_pos.ne]
  have hEq:EqOn F F' (closedStrip C.h):=(hFE.trans hF'E.symm).of_subset_closure hFc hF'c (fun z hz=>⟨hz.1.le,hz.2.le⟩) (by rw [hCl])
  rw [←D.frontier_eq] at hF'0
  refine ⟨?_,?_,?_⟩
  · intro x
    have hz:((C.h:ℂ)+(x:ℂ)*I)∈closedStrip C.h:=by simp [closedStrip,C.chart.af.h_pos.le]
    have hh:F' ((C.h:ℂ)+(x:ℂ)*I)∈frontier V:=hF'1 ▸ mem_range_self x
    simpa [closedLeaf,hEq hz] using hh
  · intro x
    have hz:((x:ℂ)*I)∈closedStrip C.h:=by simp [closedStrip,C.chart.af.h_pos.le]
    have hh:F' ((x:ℂ)*I)∈frontier K:=hF'0 ▸ mem_range_self x
    have he:closedLeaf F C.h x C.h=F' ((x:ℂ)*I):=by unfold closedLeaf;simp only [sub_self,ofReal_zero,zero_add];exact hEq hz
    exact he.symm ▸ hh
  · intro z hz w hw
    rw [hEq hz,hEq hw];exact hFib z hz w hw

/-- True open part of a closed harmonic leaf is inside its ring. -/
theorem actual_closed_leaf_inside {V K:Set ℂ} (C:RingCoordinates V K) {F:ℂ→ℂ}
    (hFE:EqOn F (fun z=>C.P (I*z)) (verticalStrip C.h)) (x:ℝ) {t:ℝ} (ht:t∈Ioo 0 C.h):
    closedLeaf F C.h x t∈V\K:=by
  let z:ℂ:=((C.h-t:ℝ):ℂ)+(x:ℂ)*I
  have hz:z∈verticalStrip C.h:=by
    change 0<z.re∧z.re<C.h
    simp [z];constructor <;> linarith [ht.1,ht.2]
  unfold closedLeaf
  rw [hFE hz]
  exact C.chart.af.maps (GeneralMultibrot.CanonicalFullContinuum.rotate_to_horizontal hz)

/-- Complete distinct closed harmonic leaves at angles in (0,1)
remain disjoint including their physical endpoints. -/
def closedHarmonicLeaf (F:ℂ→ℂ) (h x:ℝ):Set ℂ:=closedLeaf F h x '' Icc 0 h

theorem actual_closed_leaves_disjoint {F:ℂ→ℂ} {h:ℝ}
    (hFib:∀z∈closedStrip h,∀w∈closedStrip h,F z=F w↔∃n:ℤ,w=z+(n:ℂ)*I)
    {x y:ℝ} (hx:x∈Ioo 0 1) (hy:y∈Ioo 0 1) (hne:x≠y):
    Disjoint (closedHarmonicLeaf F h x) (closedHarmonicLeaf F h y):=by
  apply disjoint_left.2
  intro z hz hz'
  obtain ⟨t,ht,rfl⟩:=hz
  obtain ⟨s,hs,he⟩:=hz'
  have hDom(x t:ℝ)(ht:t∈Icc 0 h):((h-t:ℝ):ℂ)+(x:ℂ)*I∈closedStrip h:=by
    change 0≤(((h-t:ℝ):ℂ)+(x:ℂ)*I).re∧(((h-t:ℝ):ℂ)+(x:ℂ)*I).re≤h
    simp;constructor <;> linarith [ht.1,ht.2]
  obtain ⟨n,hn⟩:=(hFib _ (hDom y s hs) _ (hDom x t ht)).1 he
  have hθ:x=y+n:=by simpa using congrArg Complex.im hn
  have hN:n=0:=by
    have hlo:(-1:ℤ)<n:=by exact_mod_cast (show -(1:ℝ)<(n:ℝ) by linarith [hx.1,hx.2,hy.1,hy.2])
    have hhi:n<1:=by exact_mod_cast (show (n:ℝ)<1 by linarith [hx.1,hx.2,hy.1,hy.2])
    omega
  exact hne (by simpa [hN] using hθ)

/-- A finite collection of actual physical points can meet only
finitely many complete disjoint closed harmonic leaves. -/
theorem finite_closed_leaf_point_hits {F:ℂ→ℂ} {h:ℝ}
    (hFib:∀z∈closedStrip h,∀w∈closedStrip h,F z=F w↔∃n:ℤ,w=z+(n:ℂ)*I)
    {E:Set ℝ} (hE:E⊆Ioo 0 1) {P:Set ℂ} (hP:P.Finite):
    {x∈E|∃z∈P,z∈closedHarmonicLeaf F h x}.Finite:=by
  classical
  let A: Set ℝ:={x∈E|∃z∈P,z∈closedHarmonicLeaf F h x}
  have he(x:A):∃z∈P,z∈closedHarmonicLeaf F h x:=x.2.2
  choose f hf hLeaf using he
  have hInj:Injective f:=by
    intro x y he
    apply Subtype.ext
    by_contra hne
    exact disjoint_left.1 (actual_closed_leaves_disjoint hFib (hE x.2.1) (hE y.2.1) hne) (hLeaf x) (he ▸ hLeaf y)
  letI:Finite (range f):=(hP.subset (by rintro _ ⟨x,rfl⟩;exact hf x)).to_subtype
  let g : A → ↥(range f) := fun x=>⟨f x,mem_range_self x⟩
  have hg:Injective g:=fun x y he=>hInj (congrArg Subtype.val he)
  letI:Finite A := Finite.of_injective g hg
  exact Set.toFinite A

/-- A genuine complete competing harmonic leaf meets any distinct
analytic island contour at finitely many true times; same target
boundary is only met at its endpoint. -/
theorem actual_closed_leaf_boundary_contact_finite {V K K':Set ℂ} (hV:TauCeti.IsJordanDomain V)
    (D:LevelDisk K) (D':LevelDisk K') (hNest:closure K⊆V) (hNest':closure K'⊆V)
    (hDis:K=K'∨Disjoint (closure K) (closure K'))
    (C':RingCoordinates V (closure K')) {F':ℂ→ℂ}
    (hFE:EqOn F' (fun z=>C'.P (I*z)) (verticalStrip C'.h)) (y:ℝ):
    {t∈Icc 0 C'.h|closedLeaf F' C'.h y t∈frontier V∪frontier K}.Finite:=by
  let E: Set ℝ:={t∈Icc 0 C'.h|closedLeaf F' C'.h y t∈frontier V∪frontier K}
  have hOpen(t:ℝ)(ht:t∈Ioo 0 C'.h):closedLeaf F' C'.h y t∈V\closure K':=actual_closed_leaf_inside C' hFE y ht
  have hForm(t:ℝ)(ht:t∈Ioo 0 C'.h):closedLeaf F' C'.h y t=harmonicLeaf C' (-y) (C'.h-t):=by
    let z:ℂ:=((C'.h-t:ℝ):ℂ)+(y:ℂ)*I
    have hz:z∈verticalStrip C'.h:=by
      change 0<z.re∧z.re<C'.h
      simp [z];constructor <;> linarith [ht.1,ht.2]
    unfold closedLeaf harmonicLeaf
    rw [hFE hz]
    change C'.P (I*(((C'.h-t:ℝ):ℂ)+(y:ℂ)*I))=C'.P (((-y:ℝ):ℂ)+((C'.h-t:ℝ):ℂ)*I)
    congr 1
    push_cast
    linear_combination (y:ℂ)*I_sq
  have hEnd:({0,C'.h}:Set ℝ).Finite:=Set.finite_singleton _ |>.insert _
  rcases hDis with he|hd
  · refine hEnd.subset ?_
    intro t ht
    by_contra! hn
    have h0:t≠0:=fun e=>hn (Or.inl e)
    have h1:t≠C'.h:=fun e=>hn (Or.inr e)
    have ht':t∈Ioo 0 C'.h:=⟨lt_of_le_of_ne ht.1.1 (Ne.symm h0),lt_of_le_of_ne ht.1.2 h1⟩
    rcases ht.2 with hfr|hfr
    · exact (show closedLeaf F' C'.h y t∉V from (hV.isOpen.frontier_eq ▸ hfr).2) (hOpen t ht').1
    · have hSub:frontier K⊆closure K':=by rw [←he];exact frontier_subset_closure
      exact (hOpen t ht').2 (hSub hfr)
  · obtain ⟨ha,hCurve,hMap⟩:=D.contour
    have hMap':MapsTo (levelCurve D.C D.s) univ (V\closure K'):=by
      intro t ht
      have hk:=frontier_subset_closure (hMap ht)
      exact ⟨hNest hk,fun hk'=>disjoint_left.1 hd hk hk'⟩
    obtain ⟨ξ,B,hB,hXi,hFin,_⟩:=actual_harmonic_leaf_finite_contour_contacts hV.isOpen D'.jordan.isCompact_closure C' ha hMap'
    let T: Set ℝ:={s∈Ioo 0 C'.h|harmonicLeaf C' (-y) s∈levelCurve D.C D.s '' Icc 0 1}
    have hT:T.Finite:=hFin (-y)
    refine (hEnd.union (hT.image (fun s:ℝ=>C'.h-s))).subset ?_
    intro t ht
    by_cases h0:t=0
    · exact Or.inl (Or.inl h0)
    by_cases h1:t=C'.h
    · exact Or.inl (Or.inr h1)
    have ht':t∈Ioo 0 C'.h:=⟨lt_of_le_of_ne ht.1.1 (Ne.symm h0),lt_of_le_of_ne ht.1.2 h1⟩
    rcases ht.2 with hfr|hfr
    · exact False.elim ((show closedLeaf F' C'.h y t∉V from (hV.isOpen.frontier_eq ▸ hfr).2) (hOpen t ht').1)
    · refine Or.inr ⟨C'.h-t,⟨⟨by linarith [ht'.2],by linarith [ht'.1]⟩,?_⟩,by ring⟩
      rw [hCurve,←hForm t ht'];exact hfr


/-- True closed angular hit sets, including all landing endpoints. -/
def annularClosedHits (F:ℂ→ℂ) (h:ℝ) (F':ℂ→ℂ) (h':ℝ) (E:Set ℝ) (y:ℝ):Set ℝ:=
  {x∈E|¬Disjoint (closedHarmonicLeaf F h x) (closedHarmonicLeaf F' h' y)}

/-- Finite actual exceptions at physical boundaries cost zero angular
mass. Hence true closed-leaf intersection measure is no larger than
open-leaf intersection measure for analytic level islands. -/
theorem actual_closed_hit_mass_le_open {V K K':Set ℂ} (hV:TauCeti.IsJordanDomain V)
    (D:LevelDisk K) (D':LevelDisk K') (hNest:closure K⊆V) (hNest':closure K'⊆V)
    (hDis:K=K'∨Disjoint (closure K) (closure K'))
    (C:RingCoordinates V (closure K)) (C':RingCoordinates V (closure K'))
    {F F':ℂ→ℂ} (hFc:ContinuousOn F (closedStrip C.h))
    (hFE:EqOn F (fun z=>C.P (I*z)) (verticalStrip C.h))
    (hF'E:EqOn F' (fun z=>C'.P (I*z)) (verticalStrip C'.h))
    (E:Set ℝ) (hE:E⊆Ioo 0 1) (y:ℝ):
    volume (annularClosedHits F C.h F' C'.h E y)≤volume (annularOpenHits C C' E y):=by
  classical
  obtain ⟨hStart,hEnd,hFib⟩:=actual_closed_chart_properties hV D hNest C hFc hFE
  let T: Set ℝ:={t∈Icc 0 C'.h|closedLeaf F' C'.h y t∈frontier V∪frontier K}∪{0,C'.h}
  have hT:T.Finite:=(actual_closed_leaf_boundary_contact_finite hV D D' hNest hNest' hDis C' hF'E y).union (Set.finite_singleton _ |>.insert _)
  let P:=closedLeaf F' C'.h y '' T
  let A: Set ℝ:={x∈E|∃z∈P,z∈closedHarmonicLeaf F C.h x}
  have hP:P.Finite:=hT.image _
  have hA:A.Finite:=finite_closed_leaf_point_hits hFib hE hP
  have hSub:annularClosedHits F C.h F' C'.h E y⊆annularOpenHits C C' E y∪A:=by
    intro x hx
    have hxE:x∈E:=hx.1
    obtain ⟨w,hw,hw'⟩:=not_disjoint_iff.1 hx.2
    obtain ⟨s,hs,hws⟩:=hw
    obtain ⟨t,ht,hwt⟩:=hw'
    have hExc(t':ℝ)(ht':t'∈T)(he:closedLeaf F' C'.h y t'=w):x∈A:=⟨hxE,w,⟨t',ht',he⟩,s,hs,hws⟩
    by_cases ht0:t=0
    · exact Or.inr (hExc t (Or.inr (Or.inl ht0)) hwt)
    by_cases ht1:t=C'.h
    · exact Or.inr (hExc t (Or.inr (Or.inr ht1)) hwt)
    by_cases hs0:s=0
    · have hwV:w∈frontier V:=by rw [←hws,hs0];exact hStart x
      exact Or.inr (hExc t (Or.inl ⟨ht,Or.inl (hwt.symm ▸ hwV)⟩) hwt)
    by_cases hs1:s=C.h
    · have hwK:w∈frontier K:=by rw [←hws,hs1];exact hEnd x
      exact Or.inr (hExc t (Or.inl ⟨ht,Or.inr (hwt.symm ▸ hwK)⟩) hwt)
    have hs':s∈Ioo 0 C.h:=⟨lt_of_le_of_ne hs.1 (Ne.symm hs0),lt_of_le_of_ne hs.2 hs1⟩
    have ht':t∈Ioo 0 C'.h:=⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),lt_of_le_of_ne ht.2 ht1⟩
    have hsN:s/C.h∈Ipar:=⟨div_pos hs'.1 C.chart.af.h_pos,(div_lt_one C.chart.af.h_pos).2 hs'.2⟩
    have htN:t/C'.h∈Ipar:=⟨div_pos ht'.1 C'.chart.af.h_pos,(div_lt_one C'.chart.af.h_pos).2 ht'.2⟩
    have h1:=measuredLeaf_eq_closedLeaf C hFE x hsN
    have h2:=measuredLeaf_eq_closedLeaf C' hF'E y htN
    change measuredLeaf C x (s/C.h)=closedLeaf F C.h x (C.h*(s/C.h)) at h1
    change measuredLeaf C' y (t/C'.h)=closedLeaf F' C'.h y (C'.h*(t/C'.h)) at h2
    rw [mul_div_cancel₀ _ C.chart.af.h_pos.ne'] at h1
    rw [mul_div_cancel₀ _ C'.chart.af.h_pos.ne'] at h2
    exact Or.inl ⟨hxE,s/C.h,hsN,t/C'.h,htN,h1.trans (hws.trans (hwt.symm.trans h2.symm))⟩
  have h0:volume A=0:=hA.countable.measure_zero _
  have H:volume (annularClosedHits F C.h F' C'.h E y)≤volume (annularOpenHits C C' E y)+volume A:=
    (measure_mono hSub).trans (measure_union_le _ _)
  simpa [h0] using H

/-- Actual closed harmonic small-overlap; endpoints and tangencies
are genuine physical, not deleted from the four buffer leaves. -/
theorem actual_annular_closed_small_overlap {V K K':Set ℂ} (hV:TauCeti.IsJordanDomain V)
    (D:LevelDisk K) (D':LevelDisk K') (hNest:closure K⊆V) (hNest':closure K'⊆V)
    (hDis:K=K'∨Disjoint (closure K) (closure K'))
    (C:RingCoordinates V (closure K)) (C':RingCoordinates V (closure K'))
    {F F':ℂ→ℂ} (hFc:ContinuousOn F (closedStrip C.h))
    (hFE:EqOn F (fun z=>C.P (I*z)) (verticalStrip C.h))
    (hF'E:EqOn F' (fun z=>C'.P (I*z)) (verticalStrip C'.h))
    (E G:Set ℝ) (hE:E⊆Ioo 0 1) (hG:G⊆Ioo 0 1) (hEm:MeasurableSet E) (hGm:MeasurableSet G)
    (hAlpha:(8:ℝ≥0∞)<GeneralMultibrot.ParametricWidth.width volume (measuredLeaves C E))
    (hBeta:(4:ℝ≥0∞)≤GeneralMultibrot.ParametricWidth.width volume (measuredLeaves C' G)):
    ∃y∈G,volume (annularClosedHits F C.h F' C'.h E y)<volume E/4:=by
  obtain ⟨y,hy,hlt⟩:=actual_annular_open_small_overlap C C' E G hE hG hEm hGm hAlpha hBeta
  exact ⟨y,hy,(actual_closed_hit_mass_le_open hV D D' hNest hNest' hDis C C' hFc hFE hF'E E hE y).trans_lt hlt⟩

end GeneralMultibrot.ActualClosedHarmonicOverlap

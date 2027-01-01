/-
Actual finite stage segmentation of harmonic leaves across finitely
many analytic Jordan islands. Contact finiteness and the finite
exceptional tangency phases are derived in the actual lift chart;
between contacts the connected physical subpath is in one unique
island interior or wholly outside their closed union.
-/
module
public import GeneralMultibrot.ActualHarmonicContourContacts
public import GeneralMultibrot.ActualDynamicalRayOrder

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualHarmonicContourContacts
open GeneralMultibrot.ActualDynamicalRayOrder (phaseAngle phaseAngle_add_int)
namespace GeneralMultibrot.ActualHarmonicLeafSegments
set_option maxHeartbeats 6000000

def harmonicLeaf {U K:Set ℂ} (C:RingCoordinates U K) (x y:ℝ):ℂ:=
  C.P ((x:ℂ)+(y:ℂ)*Complex.I)

theorem harmonic_leaf_continuousOn {U K:Set ℂ} (C:RingCoordinates U K) (x:ℝ):
    ContinuousOn (harmonicLeaf C x) (Ioo 0 C.h):=
  C.chart.af.diff.continuousOn.comp (by fun_prop) (fun y hy=>by simpa [S])

theorem harmonic_leaf_injOn {U K:Set ℂ} (C:RingCoordinates U K) (x:ℝ):
    InjOn (harmonicLeaf C x) (Ioo 0 C.h):=by
  intro y hy v hv he
  have hz:(x:ℂ)+(y:ℂ)*Complex.I∈S C.h:=by simpa [S] using hy
  have hz':(x:ℂ)+(v:ℂ)*Complex.I∈S C.h:=by simpa [S] using hv
  obtain ⟨n,hn⟩:=C.fibers _ hz _ hz' he
  simpa only [add_im,mul_im,ofReal_re,ofReal_im,Complex.I_im,Complex.I_re,mul_one,mul_zero,zero_mul,add_zero,zero_add,intCast_im] using (congrArg Complex.im hn).symm

/-- True intersection *heights along the physical leaf*, not
only a finite set of contour parameters; finite exceptional
phases include every tangency in the actual lift coordinate. -/
theorem actual_harmonic_leaf_finite_contour_contacts {U K:Set ℂ} (hU:IsOpen U) (hK:IsCompact K)
    (C:RingCoordinates U K) {curve:ℝ→ℂ} (A:AnalyticContour curve)
    (hMap:MapsTo curve univ (U\K)):
    ∃(ζ:ℝ→ℂ)(E:Set ℂ),E.Finite∧(∀t:ℝ,C.P (ζ t)=curve t)∧
      (∀x:ℝ,{y∈Ioo 0 C.h|harmonicLeaf C x y∈curve '' Icc 0 1}.Finite)∧
      ∀x y t:ℝ,phaseAngle x∉E→y∈Ioo 0 C.h→t∈Icc 0 1→
        harmonicLeaf C x y=curve t→deriv (fun v:ℝ=>(ζ v).re) t≠0:=by
  obtain ⟨ζ,ζa,ζm,ζP,hFinite,hCrit⟩:=actual_angular_contact_times_finite hU hK C A hMap
  let E:= (fun t:ℝ=>phaseAngle (ζ t).re) '' {t∈Icc (0:ℝ) 1|deriv (fun v:ℝ=>(ζ v).re) t=0}
  refine ⟨ζ,E,hCrit.image _,ζP,?_,?_⟩
  · intro x
    let T:={t∈Icc (0:ℝ) 1|∃n:ℤ,(ζ t).re=x+(n:ℝ)}
    let D:={y∈Ioo (0:ℝ) C.h|harmonicLeaf C x y∈curve '' Icc 0 1}
    have hDT:harmonicLeaf C x '' D⊆curve '' T:=by
      rintro w ⟨y,hy,rfl⟩
      obtain ⟨t,ht,he⟩:=hy.2
      have hz:(x:ℂ)+(y:ℂ)*Complex.I∈S C.h:=by simpa [S] using hy.1
      obtain ⟨n,hn⟩:=C.fibers _ hz _ (ζm t) (he.symm.trans (ζP t).symm)
      have hreal:(ζ t).re=x+(n:ℝ):=by simpa using congrArg Complex.re hn
      exact ⟨t,⟨ht,n,hreal⟩,he⟩
    exact Set.Finite.of_finite_image ((hFinite x).image curve |>.subset hDT)
      ((harmonic_leaf_injOn C x).mono (fun y hy=>hy.1))
  · intro x y t hBad hy ht he hder
    have hz:(x:ℂ)+(y:ℂ)*Complex.I∈S C.h:=by simpa [S] using hy
    obtain ⟨n,hn⟩:=C.fibers _ hz _ (ζm t) (he.trans (ζP t).symm)
    have hreal:(ζ t).re=x+(n:ℝ):=by simpa using congrArg Complex.re hn
    exact hBad ⟨t,⟨ht,hder⟩,by change phaseAngle (ζ t).re=phaseAngle x;rw [hreal,phaseAngle_add_int]⟩

/-- The union of all actual contact heights for a finite family of
analytic Jordan islands is finite, and all but a finite set of
harmonic phases are transverse to every physical island contour. -/
theorem actual_finite_island_leaf_contacts {U K:Set ℂ} (hU:IsOpen U) (hK:IsCompact K)
    (C:RingCoordinates U K) {ι:Type*} [Finite ι]
    (W:ι→Set ℂ) (curve:ι→ℝ→ℂ) (hA:∀i,AnalyticContour (curve i))
    (hMap:∀i,MapsTo (curve i) univ (U\K)) (hFr:∀i,curve i '' Icc 0 1=frontier (W i)):
    ∃(ζ:ι→ℝ→ℂ)(E:Set ℂ),E.Finite∧(∀i t,C.P (ζ i t)=curve i t)∧
      (∀x:ℝ,{y∈Ioo 0 C.h|∃i,harmonicLeaf C x y∈frontier (W i)}.Finite)∧
      ∀i x y t,phaseAngle x∉E→y∈Ioo 0 C.h→t∈Icc 0 1→
        harmonicLeaf C x y=curve i t→deriv (fun v:ℝ=>(ζ i v).re) t≠0:=by
  classical
  choose ζ E hE hζ hTime hTrans using fun i=>
    actual_harmonic_leaf_finite_contour_contacts hU hK C (hA i) (hMap i)
  refine ⟨ζ,⋃i,E i,Set.finite_iUnion hE,hζ,?_,?_⟩
  · intro x
    have H:(⋃i,{y∈Ioo 0 C.h|harmonicLeaf C x y∈frontier (W i)}).Finite:=
      Set.finite_iUnion fun i=>by rw [←hFr i];exact hTime i x
    exact H.subset (by rintro y ⟨hy,i,hyi⟩;exact mem_iUnion.2 ⟨i,hy,hyi⟩)
  · intro i x y t hx hy ht he
    exact hTrans i x y t (fun hx'=>hx (mem_iUnion.2 ⟨i,hx'⟩)) hy ht he

/-- Between successive boundary-hit heights, each connected
subpath of an actual harmonic leaf lies wholly in the interior
of its selected island if it meets that interior. Otherwise,
it lies wholly outside its closure. No assumed route trace. -/
theorem actual_harmonic_segment_side {U K W:Set ℂ} (C:RingCoordinates U K)
    (hW:IsOpen W) {x:ℝ} {J:Set ℝ} (hJ:IsPreconnected J) (hSub:J⊆Ioo 0 C.h)
    (hAvoid:∀y∈J,harmonicLeaf C x y∉frontier W) :
    (∀y∈J,harmonicLeaf C x y∈W)∨(∀y∈J,harmonicLeaf C x y∉closure W):=by
  let F:=harmonicLeaf C x '' J
  have hc:IsPreconnected F:=hJ.image _ ((harmonic_leaf_continuousOn C x).mono hSub)
  have hS:F⊆W∪(closure W)ᶜ:=by
    rintro z ⟨y,hy,rfl⟩
    by_cases h:harmonicLeaf C x y∈W
    · exact Or.inl h
    · refine Or.inr ?_
      intro h'
      exact hAvoid y hy (by rw [hW.frontier_eq];exact ⟨h',h⟩)
  have hd:Disjoint W (closure W)ᶜ:=disjoint_left.2 (fun z hz hn=>hn (subset_closure hz))
  by_cases hMeet:(F∩W).Nonempty
  · left
    have hF:F⊆W:=hc.subset_left_of_subset_union hW isClosed_closure.isOpen_compl hd hS hMeet
    exact fun y hy=>hF (mem_image_of_mem _ hy)
  · right
    intro y hy hCy
    have hh:=hS (mem_image_of_mem _ hy)
    exact hh.elim (fun h=>hMeet ⟨_,mem_image_of_mem _ hy,h⟩) (fun h=>h hCy)

/-- The true finite-island route cell on any contact-free connected
parameter interval. Uniqueness uses physical disjoint closures,
not a symbolic selection of island indices. -/
theorem actual_contact_free_leaf_unique_cell {U K:Set ℂ} (C:RingCoordinates U K)
    {ι:Type*} (W:ι→Set ℂ) (hWo:∀i,IsOpen (W i))
    (hDis:∀i j,i≠j→Disjoint (closure (W i)) (closure (W j)))
    {x:ℝ} {J:Set ℝ} (hJ:IsPreconnected J) (hJn:J.Nonempty) (hSub:J⊆Ioo 0 C.h)
    (hAvoid:∀i y,y∈J→harmonicLeaf C x y∉frontier (W i)):
    (∃!i,∀y∈J,harmonicLeaf C x y∈W i)∨(∀i y,y∈J→harmonicLeaf C x y∉closure (W i)):=by
  classical
  by_cases hi:∃i,∀y∈J,harmonicLeaf C x y∈W i
  · obtain ⟨i,hi⟩:=hi
    obtain ⟨y,hy⟩:=hJn
    exact Or.inl ⟨i,hi,fun j hj=>by
      by_contra hn
      exact disjoint_left.mp (hDis j i hn) (subset_closure (hj y hy)) (subset_closure (hi y hy))⟩
  · right
    intro i
    exact (actual_harmonic_segment_side C (hWo i) hJ hSub (hAvoid i)).resolve_left
      (fun hi'=>hi ⟨i,hi'⟩)

end GeneralMultibrot.ActualHarmonicLeafSegments

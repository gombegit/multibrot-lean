/- All marked-route prefix/terminal homotopy class tuples on a true
measurable first-hit itinerary are measurable. Derive actual endpoint
circle contact, and measurable starting coordinate from the embedded
physical boundary, rather than assume a class partition. -/
module
public import GeneralMultibrot.ActualMeasurableFirstHitLabels
public import GeneralMultibrot.ActualLevelBoundaryRim
public import GeneralMultibrot.ActualPlanarFiniteClassBound
public import GeneralMultibrot.RouteOrderVerified

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.ActualMeasurableFirstHitLabels GeneralMultibrot.ActualMeasurableHittingTime
open GeneralMultibrot.ActualPlanarLevelArch GeneralMultibrot.ActualLevelBoundaryRim
namespace GeneralMultibrot.ActualRimRouteClassMeasurable
set_option maxHeartbeats 7000000

/-- Both actual endpoints of every exterior segment lie in the
physical surface with all interiors removed. This follows from
continuity and the genuine open exterior segment. -/
theorem actual_walk_segment_endpoints {X Isl:Type} [TopologicalSpace X] {A:Arch X Isl}
    {v:ℕ→Option Isl} {m:ℕ} {γ:ℝ→X} {c d:ℕ→ℝ} (w:Wk A v m γ c d) {n:ℕ} (hn:n<m):
    γ (c n)∈A.S ∅ ∧ γ (d n)∈A.S ∅:=by
  have hW:∀t∈Icc (c n) (d n),γ t∈A.W:=fun t ht=>w.mem_W t (w.sub_last hn ht)
  have hExt(J:Isl):MapsTo γ (Ioo (c n) (d n)) (A.intr J)ᶜ:=
    fun t ht hJ=>w.free n hn t ht J (A.sub J hJ)
  have hCl(J:Isl):MapsTo γ (Icc (c n) (d n)) (A.intr J)ᶜ:=by
    have hC:closure (Ioo (c n) (d n))=Icc (c n) (d n):=closure_Ioo (w.lt n hn).ne
    have H:ContinuousOn γ (closure (Ioo (c n) (d n))):=by rw [hC];exact w.cont.mono (w.sub_last hn)
    have h:MapsTo γ (closure (Ioo (c n) (d n))) (closure (A.intr J)ᶜ):=(hExt J).closure_of_continuousOn H
    rwa [hC,(A.io J).isClosed_compl.closure_eq] at h
  have hAll(t:ℝ)(ht:t∈Icc (c n) (d n)):γ t∈A.S ∅:=A.mem_S.2 ⟨hW t ht,fun J _=>hCl J ht⟩
  exact ⟨hAll _ ⟨le_rfl,(w.lt n hn).le⟩,hAll _ ⟨(w.lt n hn).le,le_rfl⟩⟩

/-- Every actual first-hit path endpoint and the starting endpoint of
its terminal exterior segment lies on its true chosen boundary circle.
The boundary marking is not an additional assumption. -/
theorem actual_sys_endpoint_circles {Isl Λ:Type} {A:Arch ℂ Isl} (Z:Sys A Λ) (B:Rim A)
    (κ:∀I,B.Cir I) (hκ:∀I,Subsingleton (B.Cir I)) {x:Λ} {j:ℕ} (hj:1≤j) (hHit:Z.Hits x j):
    (∃I,Z.st x∈range (B.ring I (κ I)).c)∧
    (∃I,Z.term x j 0∈range (B.ring I (κ I)).c)∧
    (∃I,Z.en x j∈range (B.ring I (κ I)).c):=by
  let w:=hHit.wk hj
  have h0:=w.pos
  have hLast:Z.M x j-1<Z.M x j:=by change Z.M x j > 0 at h0;omega
  obtain ⟨R,hR,hMem⟩:=w.mem_c 0 w.pos
  obtain ⟨T,hT,hMemT⟩:=w.mem_c (Z.M x j-1) hLast
  obtain ⟨I,hI,hMemI⟩:=w.mem_d (Z.M x j-1) hLast
  have hB0:Z.γ x (Z.c x 0)∈A.S ∅:=(actual_walk_segment_endpoints w w.pos).1
  obtain ⟨κ0,s,hs,he⟩:=B.cover R _ hMem hB0
  obtain ⟨κT,t,ht,heT⟩:=B.cover T _ hMemT (actual_walk_segment_endpoints w hLast).1
  obtain ⟨κI,u,hu,heI⟩:=B.cover I _ hMemI (actual_walk_segment_endpoints w hLast).2
  have h0':κ0=κ R:=(hκ R).allEq _ _
  have hT':κT=κ T:=(hκ T).allEq _ _
  have hI':κI=κ I:=(hκ I).allEq _ _
  refine ⟨⟨R,s,?_⟩,⟨T,t,?_⟩,⟨I,u,?_⟩⟩
  · simpa [Sys.st,h0'] using he.symm
  · simpa [Sys.term,hT'] using heT.symm
  · simpa [Sys.en,hI'] using heI.symm

/-- The actual circle coordinate in the normalized half-open period
interval is an injective Borel parametrization of the boundary. -/
theorem actual_circular_coordinate_inj (R:RouteOrder.Ring ℂ):InjOn R.c (Ico (0:ℝ) 1):=by
  intro s hs t ht he
  obtain ⟨n,hn⟩:=R.c_inj he
  have hLo:(-1:ℤ)<n:=by exact_mod_cast (show -(1:ℝ)<(n:ℝ) by linarith [hs.1,hs.2,ht.1,ht.2])
  have hHi:n<1:=by exact_mod_cast (show (n:ℝ)<1 by linarith [hs.1,hs.2,ht.1,ht.2])
  have hN:n=0:=by omega
  simpa [hN] using hn.symm

/-- The source starting coordinate is genuinely measurable, from the
actual measurable embedded boundary point function on one fixed circle. -/
theorem actual_measurable_start_coordinate {Λ Isl:Type} [MeasurableSpace Λ] {A:Arch ℂ Isl}
    (Z:Sys A Λ) (B:Rim A) {R:Isl} (κ:B.Cir R)
    (hSt:Measurable (Z.st)) (hRing:∀x,Z.st x∈range (B.ring R κ).c):
    Measurable (Z.coord B):=by
  intro E hE
  let C:=B.ring R κ
  have hM:MeasurableSet (C.c '' (E∩Ico (0:ℝ) 1)):=
    (hE.inter measurableSet_Ico).image_of_continuousOn_injOn C.c_cont.continuousOn ((actual_circular_coordinate_inj C).mono inter_subset_right)
  have hEq:(Z.coord B) ⁻¹' E=(Z.st) ⁻¹' (C.c '' (E∩Ico (0:ℝ) 1)):=by
    ext x
    obtain ⟨s,hs,he⟩:=C.fract (hRing x)
    have H:Z.coord B x=s:=Z.coord_eq B hs he
    constructor
    · intro hx;exact ⟨s,⟨H ▸ hx,hs⟩,he.symm⟩
    · rintro ⟨t,⟨ht,hT⟩,heT⟩
      have hEq':t=s:=actual_circular_coordinate_inj C hT hs (heT.trans he)
      simpa [H,←hEq'] using ht
  rw [hEq]
  exact hSt hM

/-- The ordinary complex plane itself is the genuine degree-one
covering required by the marked rectangle theorem. -/
theorem actual_plane_cov:GeneralMultibrot.PlaneUniversalCover.PlaneCov ℂ:=by
  apply GeneralMultibrot.PlaneUniversalCover.PlaneCov.of_on (π:=id) isOpen_univ
  · exact isCoveringMap_iff_isCoveringMapOn_univ.1 IsCoveringMap.id
  · intro x;exact mem_univ _

/-- On every true fixed ordered itinerary, all combinations of the
actual physical prefix and terminal sliding-end homotopy classes
are measurable. The rectangle theorem is the independently checked
universal-cover/Schoenflies one. -/
theorem actual_measurable_route_class_tuple {Λ Isl:Type} [MeasurableSpace Λ] [MeasurableSingletonClass Λ]
    {A:Arch ℂ Isl} (Z:Sys A Λ) (B:Rim A) {R:Isl} (κ:B.Cir R)
    (hSt:Measurable Z.st) (hRing:∀x,Z.st x∈range (B.ring R κ).c)
    {m:ℕ} (hm:1≤m) (M:Set Λ) (hM:MeasurableSet M)
    (hHits:∀x∈M,Z.Hits x m)
    (hV:∀x∈M,∀y∈M,∀k,1≤k→k≤m→Z.v x (Z.M x k)=Z.v y (Z.M y k))
    (P Q:Fin m→Set Λ):
    MeasurableSet {x|x∈M∧∀i:Fin m,Z.pcls B (i+1) x=P i∧Z.lcls B (i+1) x=Q i}:=by
  have hC:=actual_measurable_start_coordinate Z B κ hSt hRing
  have hRings(I:Isl)(κ':B.Cir I):MeasurableSet {x|Z.st x∈range (B.ring I κ').c}:=
    hSt (B.ring I κ').closed.measurableSet
  have h0(x:Λ)(I:Isl)(hx:Z.Hits x 1):Z.st x∉A.intr I:=by
    have w:=hx.wk le_rfl
    exact (A.mem_S.1 (actual_walk_segment_endpoints w w.pos).1).2 I (by simp)
  exact Sys.meas_cls (Z:=Z) (B:=B) rectFact_checked actual_plane_cov hC hRings h0 hm hM hHits hV P Q

end GeneralMultibrot.ActualRimRouteClassMeasurable

/-
Private general-degree Multibrot. Actual nesting of characteristic
sectors from the already proved normalized root-side marking, and
preservation of the entire earlier old-star exclusion. This is the
correct intermediate-residue route, not a survivor identity for
images of an old raw strip.
-/
module
public import GeneralMultibrot.ActualRawStripNesting
public import GeneralMultibrot.ActualOldBushExclusion

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualNestedRawStripMarks
open GeneralMultibrot.ActualRawStripNesting GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
noncomputable section
namespace GeneralMultibrot.ActualNestedCharacteristicFromHybrid
set_option maxHeartbeats 1500000

/-- The model exclusion of old beta is an exact exclusion from the
true global child characteristic sector, through actual filled-side
correspondence. Together with new divider inside the old punctured
filled phase, this yields actual nested sectors. -/
theorem actual_nested_characteristic_from_hybrid {d:ℕ} (hd:2≤d)
    {c a β b:ℂ} (hc:c∈multibrotSet d) {K:Set ℂ} {J:ℂ→ℂ}
    (hβ:β∈K) (hb:b∈K) (hne:b≠β)
    {A B P Q L R:ℝ}
    (hAB:A<B) (hB1:B<A+1) (hA:A∈landingAngles d hd c β) (hB:B∈landingAngles d hd c β)
    (hPQ:P<Q) (hQ1:Q<P+1) (hP:P∈landingAngles d hd c b) (hQ:Q∈landingAngles d hd c b)
    (hOldK:K\{β}⊆inside hd c β A B)
    (hChart:J '' (K∩inside hd c b P Q)=filledJuliaSet d a∩inside hd a (J b) L R)
    (hβOut:J β∉inside hd a (J b) L R) :
    β∉inside hd c b P Q∧inside hd c b P Q⊆inside hd c β A B := by
  have hβNot:β∉inside hd c b P Q:=by
    intro h
    have e:J β∈J '' (K∩inside hd c b P Q):=mem_image_of_mem J ⟨hβ,h⟩
    rw [hChart] at e
    exact hβOut e.2
  exact ⟨hβNot,actual_nested_characteristic_sectors hd hc hAB hB1 hPQ hQ1 hA hB hP hQ (hOldK ⟨hb,hne⟩) hβNot⟩

/-- Once global characteristic sectors nest, the whole old star
system is excluded from the new raw source at ANY intermediate
residue, using actual ray images and old-orbit forward invariance. -/
theorem actual_nested_characteristic_avoids_older_stars {d n:ℕ} (hd:2≤d)
    {c β b a:ℂ} (hc:c∈multibrotSet d) {X:Set ℂ} {A B P Q H:ℝ}
    (hMap:MapsTo ((criticalIter d c)^[n]) X X)
    (hNest:inside hd c b P Q⊆inside hd c β A B)
    (hOld:Disjoint (oldCuts d hd c X) (inside hd c β A B)) :
    Disjoint (oldCuts d hd c X)
      (connectedComponentIn (((criticalIter d c)^[n])⁻¹' (sectorBelow hd c P Q H b)) a) := by
  apply actual_old_stars_avoid_raw_source hd hc hMap
  exact hOld.mono subset_rfl (fun z hz=>hNest hz.1)

end GeneralMultibrot.ActualNestedCharacteristicFromHybrid

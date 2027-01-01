/- Recovery reconstruction: true tiny actual annular ring bands
for every proper homotopy in the fixed genuine upper thin source. -/
module
public import GeneralMultibrot.ActualALSewnOuterArch
public import GeneralMultibrot.ActualALNestedProperEnds
public import GeneralMultibrot.ActualALSewnUpperFrameAtlas
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnUpperCollarGeometry GeneralMultibrot.ActualALSewnUpperArch
open GeneralMultibrot.ActualALSewnUpperRim GeneralMultibrot.ActualALSewnOuterArch
open GeneralMultibrot.ActualALUpperProperSegments GeneralMultibrot.ActualALNestedProperEnds
open GeneralMultibrot.PrimitiveRingCompression GeneralMultibrot.RouteOrder GeneralMultibrot.RouteArcCount
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualALSewnTinyRingTails
set_option maxHeartbeats 3000000
variable {d t₀ e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t₀]) e}{D:RegularData R}{w:target R}
variable {M:LocalMarks (p:=p) (τ:=τ) D w}
variable (Q:UpperCollars D w M)
variable {S:Type}[TopologicalSpace S][T2Space S]
variable (G:S→target R)(hG:IsCoveringMap G)
variable (hFin:∀x:target R,(G⁻¹'{x}).Finite)
variable [Finite (Isl Q G)]
def lowBand (I:AllRing Q G):Set S:=
  (rings Q G hG hFin I).E '' (univ×ˢ Ioo (0:ℝ) (1/4))

theorem low_band_sub (I:AllRing Q G):lowBand Q G hG hFin I⊆band (rings Q G hG hFin I):=by
  refine image_mono ?_
  intro z hz
  exact ⟨trivial,⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩

/-- Every connected actual path slice in the union of the genuine
disjoint open bands remains in one and the same chosen band. -/
theorem connected_band_fixed {E:Set S}(hE:IsPreconnected E)
    (hU:E⊆⋃j:AllRing Q G,band (rings Q G hG hFin j))(I:AllRing Q G)
    (hMeet:(E∩band (rings Q G hG hFin I)).Nonempty):
    E⊆band (rings Q G hG hFin I):=by
  let W:=⋃j:{j:AllRing Q G//j≠I},band (rings Q G hG hFin j.val)
  have hW:IsOpen W:=isOpen_iUnion fun j=>band_open (rings Q G hG hFin j.val)
  have hDis:Disjoint (band (rings Q G hG hFin I)) W:=by
    apply disjoint_left.2
    intro x hx hy
    obtain ⟨j,hj⟩:=mem_iUnion.1 hy
    exact disjoint_left.1 (actual_bands_disjoint Q G hG hFin j.property.symm) hx hj
  have hCov:E⊆band (rings Q G hG hFin I)∪W:=by
    intro x hx
    obtain ⟨j,hj⟩:=mem_iUnion.1 (hU hx)
    by_cases he:j=I
    · exact Or.inl (he ▸ hj)
    · exact Or.inr (mem_iUnion.2 ⟨⟨j,he⟩,hj⟩)
  exact hE.subset_left_of_subset_union (band_open _) hW hDis hCov hMeet

variable {X:Set S}(E Et:MarkedEnds X (Isl Q G))
variable (hSub:∀i,Et.near i⊆E.near i)
variable (hTiny:∀I:Isl Q G,∀x:X,x∈Et.near (some I)→∃j:AllRing Q G,x.val∈lowBand Q G hG hFin j)

include hSub hTiny
/-- Once the tiny actual collar is in the true low ring bands,
the complete uniform low homotopy must lie in the same one ring,
not merely above the same phase. -/
theorem actual_uniform_low_same_ring
    (F:unitInterval×ActualALUpperProperSegments.J→X)(hF:IsProperMap F)
    (I:Isl Q G)(i:AllRing Q G)
    (hInit:∃r>0,∀t:ActualALUpperProperSegments.J,(t:ℝ)<r→F (0,t)∈E.near (some I))
    (hRing:∃r>0,∀t:ActualALUpperProperSegments.J,(t:ℝ)<r→(F (0,t)).val∈band (rings Q G hG hFin i)):
    ∃r>0,∀s:unitInterval,∀t:ActualALUpperProperSegments.J,(t:ℝ)<r→(F (s,t)).val∈lowBand Q G hG hFin i:=by
  obtain ⟨r,hr,hR⟩:=actual_uniform_nested_low E Et hSub hF (some I) hInit
  obtain ⟨v,hv,hV⟩:=hRing
  refine ⟨min r v,lt_min hr hv,fun s t ht=>?_⟩
  let M₀:unitInterval→S:=fun s=>(F (s,t)).val
  have hM:Continuous M₀:=continuous_subtypeVal.comp (hF.continuous.comp (continuous_id.prodMk continuous_const))
  have hAll(s:unitInterval):∃j:AllRing Q G,M₀ s∈lowBand Q G hG hFin j:=
    hTiny I _ (hR s t (ht.trans_le (min_le_left _ _)))
  have hRange:range M₀⊆⋃j:AllRing Q G,band (rings Q G hG hFin j):=by
    rintro _ ⟨u,rfl⟩
    obtain ⟨j,hj⟩:=hAll u
    exact mem_iUnion.2 ⟨j,low_band_sub Q G hG hFin j hj⟩
  have hM0:M₀ 0∈band (rings Q G hG hFin i):=hV t (ht.trans_le (min_le_right _ _))
  have hFix:=connected_band_fixed Q G hG hFin (isPreconnected_range hM) hRange i
    ⟨M₀ 0,mem_range_self _,hM0⟩
  obtain ⟨j,hj⟩:=hAll s
  have he:j=i:=by
    by_contra hn
    exact disjoint_left.1 (actual_bands_disjoint Q G hG hFin hn) (low_band_sub Q G hG hFin j hj) (hFix (mem_range_self _))
  exact he ▸ hj

theorem actual_uniform_high_same_ring
    (F:unitInterval×ActualALUpperProperSegments.J→X)(hF:IsProperMap F)
    (I:Isl Q G)(i:AllRing Q G)
    (hInit:∃r>0,∀t:ActualALUpperProperSegments.J,1-r<(t:ℝ)→F (0,t)∈E.near (some I))
    (hRing:∃r>0,∀t:ActualALUpperProperSegments.J,1-r<(t:ℝ)→(F (0,t)).val∈band (rings Q G hG hFin i)):
    ∃r>0,∀s:unitInterval,∀t:ActualALUpperProperSegments.J,1-r<(t:ℝ)→(F (s,t)).val∈lowBand Q G hG hFin i:=by
  let T:unitInterval×ActualALUpperProperSegments.J≃ₜunitInterval×ActualALUpperProperSegments.J:=(Homeomorph.refl _).prodCongr revH
  obtain ⟨a,ha,hA⟩:=hInit
  obtain ⟨b,hb,hB⟩:=hRing
  obtain ⟨v,hv,hV⟩:=actual_uniform_low_same_ring Q G hG hFin E Et hSub hTiny (F∘T) (hF.comp T.isProperMap) I i
    ⟨a,ha,fun t ht=>hA (rev t) (by change 1-a<1-(t:ℝ);linarith)⟩
    ⟨b,hb,fun t ht=>hB (rev t) (by change 1-b<1-(t:ℝ);linarith)⟩
  refine ⟨v,hv,fun s t ht=>?_⟩
  have he:=hV s (rev t) (by change 1-(t:ℝ)<v;linarith)
  change (F (s,rev (rev t))).val∈_ at he
  rwa[rev_rev] at he
end GeneralMultibrot.ActualALSewnTinyRingTails

/- Uniform genuine proper homotopies near an actual fine contour
lie on one and the same true lifted annular band, at height less
than one quarter. Disjoint actual bands select the lift, not just
the physical phase. -/
module
public import GeneralMultibrot.ActualPrimitiveTinyEndAtlas
public import GeneralMultibrot.ActualPrimitiveRimPush
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePreparedSource GeneralMultibrot.ActualPrimitiveTargetEndAtlas
open GeneralMultibrot.ActualPrimitiveThinFactorSurface GeneralMultibrot.ActualPrimitiveRim GeneralMultibrot.ActualPrimitiveRimPush
open GeneralMultibrot.ActualPrimitiveTinyEndAtlas GeneralMultibrot.ActualPrimitiveUpperMarkedEnds
open GeneralMultibrot.ActualPrimitivePreparedIslandClamp GeneralMultibrot.ActualPrimitiveUpperArch
open GeneralMultibrot.ActualPrimitiveRawUpperChain GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.PrimitiveActualRegularCover
open GeneralMultibrot.PrimitiveRingCompression GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph (trimmed)
namespace GeneralMultibrot.ActualPrimitiveTinyRingTails
set_option maxHeartbeats 2700000
set_option Elab.async false
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {w Wout Cerr:ℝ}{A:Arcs p 1 w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:Prepared (τ:=τ) (c:=c) hd C H D A b hneq)
variable {S:Type}[TopologicalSpace S][T2Space S]
variable (G:S→↥(regularTarget (d:=d) c (τ*p) U))(hG:IsCoveringMap G)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable (hGp:IsProperMap G)
variable (hFin:∀x:↥(regularTarget (d:=d) c (τ*p) U),(G ⁻¹' {x}).Finite)
variable [Finite (Isl Q G)]

def lowBand (I:AllRing Q G):Set S:=
  (rings Q G hG hFin I).E '' (univ×ˢ Ioo (0:ℝ) (1/4))

theorem low_band_sub (I:AllRing Q G):lowBand Q G hG hFin I⊆band (rings Q G hG hFin I):=by
  refine image_mono ?_
  intro z hz
  exact ⟨trivial,⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩

/-- Exact actual pointwise representation of any tiny-collar
physical lifted point by one true upper ring at low normalized
positive height. -/
theorem actual_tiny_point (i:ZMod p)(z:upperThin Q G)
    (hz:projectionThin Q G z∈tinyEnd Q (some (phase i))):
    ∃I:AllRing Q G,z.val∈lowBand Q G hG hFin I:=by
  obtain ⟨u,hu,hEq⟩:=id hz
  have huR:u∈GeneralMultibrot.CanonicalQuadCore.S (Rbig Q i):=
    S_mono (tiny_bounds Q (some (phase i))).2.2.le hu
  let v:GeneralMultibrot.PrimitiveFiniteStripLiftPeriod.Strip (Rbig Q i):=⟨u,huR⟩
  have hPr:G z.val=pr Q i v:=by
    apply Subtype.ext
    change (G z.val).val=P (some (phase i)) u
    rw [←actual_thin_projection_coordinate Q G z]
    exact hEq.symm
  have huLower:t Q i<u.im:=by
    have hTrim:(projectionThin Q G z).val∈trimmed H Q.L Q.r:=(projectionThin Q G z).property
    exact hTrim.2 (some (phase i)) u (S_mono ((tiny_bounds Q _).2.2.le.trans (radius_bounds Q _).2.2.le) hu) hEq
  have huUpper:u.im<t Q i+delta Q i/4:=by have h:=hu.2; rwa [tiny_inner_eq Q i] at h
  let r:ℝ:=(u.im-t Q i)/delta Q i
  have hδ:0<delta Q i:=(delta_bounds Q i).1
  have hr:0<r∧r<1/4:=⟨div_pos (sub_pos.2 huLower) hδ,(div_lt_iff₀ hδ).2 (by linarith)⟩
  have he:u.im=t Q i+delta Q i*r:=by dsimp [r];field_simp [hδ.ne'] <;> ring
  have hIs:z.val∈islandRegion Q G i:=true_target_low_inner Q G i z (tiny_end_subset Q _ hz)
  obtain ⟨I,hI,hIz⟩:=actual_island_component_at Q G i z.val hIs
  subst i
  obtain ⟨j,s,hs⟩:=actual_ring_height_exhaust Q G hG hFin I hIz v hPr r
    ⟨by linarith [hr.1],by linarith [hr.2]⟩ he
  exact ⟨⟨I,j⟩,(s,r),⟨trivial,hr⟩,hs.symm⟩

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

include Ex hGp in
theorem actual_uniform_low_same_ring
    (B:unitInterval×J→upperThin Q G)(hB:IsProperMap B)(i:ZMod p)(I:AllRing Q G)
    (hInit:∃r>0,∀t:J,(t:ℝ)<r→projectionThin Q G (B (0,t))∈endSet Q (some (phase i)))
    (hRing:∃r>0,∀t:J,(t:ℝ)<r→(B (0,t)).val∈band (rings Q G hG hFin I)):
    ∃r>0,∀s:unitInterval,∀t:J,(t:ℝ)<r→(B (s,t)).val∈lowBand Q G hG hFin I:=by
  obtain ⟨r,hr,hR⟩:=actual_uniform_tiny_low Q Ex ((actual_thin_projection_cover Q G hG hGp).2.comp hB) (some (phase i)) hInit
  obtain ⟨v,hv,hV⟩:=hRing
  refine ⟨min r v,lt_min hr hv,fun s t ht=>?_⟩
  let M:unitInterval→S:=fun s=>(B (s,t)).val
  have hM:Continuous M:=continuous_subtype_val.comp (hB.continuous.comp (continuous_id.prodMk continuous_const))
  have hAll(s:unitInterval):∃j:AllRing Q G,M s∈lowBand Q G hG hFin j:=
    actual_tiny_point Q G hG hFin i (B (s,t)) (hR s t (ht.trans_le (min_le_left _ _)))
  have hSub:range M⊆⋃j:AllRing Q G,band (rings Q G hG hFin j):=by
    rintro _ ⟨v,rfl⟩
    obtain ⟨j,hj⟩:=hAll v
    exact mem_iUnion.2 ⟨j,low_band_sub Q G hG hFin j hj⟩
  have hM0:M 0∈band (rings Q G hG hFin I):=hV t (ht.trans_le (min_le_right _ _))
  have hFix:range M⊆band (rings Q G hG hFin I):=
    connected_band_fixed Q G hG hFin (isPreconnected_range hM) hSub I ⟨M 0,mem_range_self 0,hM0⟩
  obtain ⟨j,hj⟩:=hAll s
  have he:j=I:=by
    by_contra hn
    exact disjoint_left.1 (actual_bands_disjoint Q G hG hFin hn) (low_band_sub Q G hG hFin j hj) (hFix (mem_range_self _))
  exact he ▸ hj

include Ex hGp in
theorem actual_uniform_high_same_ring
    (B:unitInterval×J→upperThin Q G)(hB:IsProperMap B)(i:ZMod p)(I:AllRing Q G)
    (hInit:∃r>0,∀t:J,1-r<(t:ℝ)→projectionThin Q G (B (0,t))∈endSet Q (some (phase i)))
    (hRing:∃r>0,∀t:J,1-r<(t:ℝ)→(B (0,t)).val∈band (rings Q G hG hFin I)):
    ∃r>0,∀s:unitInterval,∀t:J,1-r<(t:ℝ)→(B (s,t)).val∈lowBand Q G hG hFin I:=by
  let R:unitInterval×J≃ₜunitInterval×J:=(Homeomorph.refl _).prodCongr revH
  have hR:IsProperMap (B∘R):=hB.comp R.isProperMap
  obtain ⟨a,ha,hA⟩:=hInit
  obtain ⟨b,hb,hD⟩:=hRing
  obtain ⟨v,hv,hV⟩:=actual_uniform_low_same_ring Q G hG Ex hGp hFin (B∘R) hR i I
    ⟨a,ha,fun t ht=>hA (rev t) (by change 1-a<1-(t:ℝ);linarith)⟩
    ⟨b,hb,fun t ht=>hD (rev t) (by change 1-b<1-(t:ℝ);linarith)⟩
  refine ⟨v,hv,fun s t ht=>?_⟩
  have he:=hV s (rev t) (by change 1-(t:ℝ)<v;linarith)
  change (B (s,rev (rev t))).val∈_
    at he
  rwa [rev_rev] at he
end GeneralMultibrot.ActualPrimitiveTinyRingTails

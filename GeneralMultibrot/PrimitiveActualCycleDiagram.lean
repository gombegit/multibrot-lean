/-
SPDX-License-Identifier: Apache-2.0
Actual planar unicritical primitive canonical diagram with the true
uniform local scale w/d≤w_i≤w. Core neighborhoods are required to
have the exact actual preimage-component identities; this module
does not assert that arbitrary marked renormalization data exist.
-/
module
public import GeneralMultibrot.PrimitiveCommonHoleCharts
public import GeneralMultibrot.PrimitiveFullPuncturedPreimage
public import GeneralMultibrot.PrimitivePhysicalCyclicScale

@[expose] public section
open Set Filter Topology Function Complex Bornology
open scoped Classical
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.PrimitiveCommonHoleCharts
open GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.PrimitivePhysicalLocalDegreeWidth GeneralMultibrot.PrimitivePeripheralWidth
open GeneralMultibrot.PrimitiveCanonicalFullDiagram GeneralMultibrot.PrimitiveCanonicalLeafRealization
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitivePhysicalExteriorRank
open GeneralMultibrot.PrimitiveFullPuncturedPreimage
namespace GeneralMultibrot.PrimitiveActualCycleDiagram
noncomputable section
set_option maxHeartbeats 4500000

/-- Exact actual planar polynomial cycle neighborhood data. The
chosen point in each core marks the genuine open inverse component
of the next full neighborhood; its inverse core is exactly K_i. -/
structure PolynomialPhaseNeighborhoods (d p : ℕ) [NeZero p] (c : ℂ)
    (U : Set ℂ) (K : Fin p→Set ℂ) where
  V : Fin p→Set ℂ
  x : Fin p→ℂ
  Vopen : ∀ i,IsOpen (V i)
  Vbounded : ∀ i,IsBounded (V i)
  Vfull : ∀ i,IsPreconnected (V i)ᶜ
  Vconn : ∀ i,IsPreconnected (V i)
  Vsub : ∀ i,V i⊆U
  Vdisj : ∀ i j,i≠j→Disjoint (V i) (V j)
  Ksub : ∀ i,K i⊆V i
  point : ∀ i,x i∈K i
  core : ∀ i,K i=connectedComponentIn ((criticalIter d c)⁻¹' V (next i)) (x i)∩
    (criticalIter d c)⁻¹' K (next i)
  zero : (0:ℂ)∈K (phase 0)
  preU : (criticalIter d c)⁻¹' U⊆U

variable {d p : ℕ} [NeZero p] {c : ℂ} {U : Set ℂ} {K : Fin p→Set ℂ}
variable (M : PolynomialPhaseNeighborhoods d p c U K)

namespace PolynomialPhaseNeighborhoods
include M
local notation "F" => criticalIter d c
def W (i : Fin p) : Set ℂ := connectedComponentIn (F⁻¹' M.V (next i)) (M.x i)

theorem Kmap (i : Fin p) : MapsTo F (K i) (K (next i)) := by
  intro z hz
  rw [M.core i] at hz
  exact hz.2

theorem KW (i : Fin p) : K i⊆M.W i := by
  intro z hz
  rw [M.core i] at hz
  exact hz.1

theorem Wpre (i : Fin p) : M.W i⊆F⁻¹' M.V (next i) := connectedComponentIn_subset _ _

theorem critical_value_mem (hd : 2≤d) : c∈K (next (phase 0)) := by
  have h := M.Kmap (phase 0) M.zero
  simpa [PolynomialCovering.criticalIter_zero (show 0<d by omega) c] using h

theorem zero_W_iff (hd : 2≤d) (i : Fin p) : (0:ℂ)∈M.W i ↔ i=phase 0 := by
  constructor
  · intro h
    have hc₁ : c∈M.V (next i) := by
      have h' := M.Wpre i h
      change F 0∈M.V (next i) at h'
      simpa [PolynomialCovering.criticalIter_zero (show 0<d by omega) c] using h'
    have hc₂ := M.Ksub _ (M.critical_value_mem hd)
    by_contra hn
    exact disjoint_left.mp (M.Vdisj _ _ (fun he=>hn (next_inj he))) hc₁ hc₂
  · rintro rfl
    exact M.KW _ M.zero

theorem source_subset : F⁻¹' physicalDomain U K⊆physicalDomain U K := by
  intro z hz
  have hz' : F z∈physicalDomain U K := hz
  refine ⟨M.preU hz'.1,?_⟩
  intro hzK
  obtain ⟨i,hi⟩ := mem_iUnion.mp hzK
  exact hz'.2 (mem_iUnion.mpr ⟨next i,M.Kmap i hi⟩)

/-- The selected actual preimage component is a neighborhood of its
core and, after removing its own compact core, lies in the true
punctured preimage exterior. -/
theorem actual_source_neighborhood (hd : 2≤d) (i : Fin p) :
    ∃ O,IsOpen O∧K i⊆O∧O\K i⊆F⁻¹' physicalDomain U K := by
  refine ⟨M.W i,((M.Vopen _).preimage (GeneralMultibrot.PrimitiveActualOneStepSheets.actual_criticalIter_proper hd c).continuous).connectedComponentIn,
    M.KW i,?_⟩
  intro z hz
  have hzV := M.Wpre i hz.1
  change F z∈physicalDomain U K
  refine ⟨M.Vsub _ hzV,?_⟩
  intro hK
  obtain ⟨j,hj⟩ := mem_iUnion.mp hK
  have he : j=next i := by
    by_contra hn
    exact disjoint_left.mp (M.Vdisj _ _ hn) (M.Ksub j hj) hzV
  subst j
  exact hz.2 (by rw [M.core];exact ⟨hz.1,hj⟩)

end PolynomialPhaseNeighborhoods
include M

/-- Complete actual canonical measured diagram on a true planar
unicritical polynomial cycle. All chart marking, physical
connectedness, exact local widths, incidence, full positive
horizontal support and deficit are conclusions. The primitive
period is not used as an upper bound for d. -/
theorem actual_cycle_complete_diagram (hd : 2≤d)
    (L : PhysicalHoles U K) (hUb : IsBounded U) (hUs : IsSimplyConnected U)
    (hconn : ∀ i,IsPreconnected (K i)) (hfull : ∀ i,IsPreconnected (K i)ᶜ)
    (hn : ∀ i,(K i).Nontrivial) :
    ∃ (P : Option (Fin p)→ℂ→ℂ) (h : Option (Fin p)→ℝ)
      (H : Sys (physicalDomain U K) (physicalF U K) P h)
      (R φ θ : Fin p→ℂ→ℂ) (k : Fin p→ℝ)
      (m : ℕ) (a : Fin m→Arc P h) (D : MeasuredCanonicalFamily H a),
      (∀ i,ExteriorPair (K i) (φ i) (θ i)) ∧
      (∀ i,UniversalEnd ((criticalIter d c)⁻¹' physicalDomain U K) (𝓝ˢ (K i)) (θ i) (R i) (k i)) ∧
      (∀ i,UniversalEnd (physicalDomain U K) (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i))) ∧
      (∀ i,(1/h (some (phase 0)))/(d:ℝ)≤1/h (some i) ∧ 1/h (some i)≤1/h (some (phase 0))) ∧
      Fintype.card {i : Fin m // 0<D.X i}+3≤3*p ∧
      (∀ i j,i≠j→¬(a i).Rel H.pos (a j)) ∧
      (∀ b : Arc P h,2<b.wid→∃ i,b.Rel H.pos (a i)∧0<D.X i) ∧
      (∀ e,∑ k,incid a k e*D.X k≤1/h e) ∧
      ∑ e,(1/h e-∑ k,incid a k e*D.X k)≤53*p := by
  let F := criticalIter d c
  let Y := physicalDomain U K
  let X := F⁻¹' Y
  have Lall : PhysicalHoles (univ:Set ℂ) K :=
    ⟨L.two,isOpen_univ,L.compact,fun _=>subset_univ _,L.disj⟩
  have hSall : IsSimplyConnected (univ:Set ℂ) := convex_univ.isSimplyConnected univ_nonempty
  have hFull : IsPreconnected (⋃i,K i)ᶜ := by
    have he : (⋃i,K i)ᶜ=physicalDomain univ K := by ext z; simp [physicalDomain]
    rw [he]
    exact physical_domain_preconnected Lall hSall hconn hfull hn
  have hcK : c∈⋃i,K i := mem_iUnion.mpr ⟨_,M.critical_value_mem hd⟩
  have hcY : c∉Y := fun hc=>hc.2 hcK
  obtain ⟨hXo,hXb,hXc⟩ := actual_punctured_preimage_geometry hd c L.openU hUb
    hUs.isPathConnected.isConnected.isPreconnected (isCompact_iUnion L.compact) hFull
    (iUnion_subset L.sub) hcK
  obtain ⟨P,h,H,R,φ,θ,k,hYc,Ex,TurnOut,TurnIn,E,A,B⟩ :=
    actual_common_hole_system L hUb hUs hconn hfull hn hXo hXb hXc M.source_subset
      (M.actual_source_neighborhood hd)
  have hYK (i : Fin p) : Y⊆(K i)ᶜ := fun z hz hk=>hz.2 (mem_iUnion.mpr ⟨i,hk⟩)
  let w : Fin p→ℝ := fun i=>1/h (some i)
  have hEdge (i : Fin p) : w i≤(if i=phase 0 then (d:ℝ) else 1)*w (next i) := by
    have hx : F (M.x i)∈M.V (next i) := M.Ksub _ (M.Kmap i (M.point i))
    have hWidth := actual_unicritical_local_degree_width hd c (A i) (B (next i)) L.openDomain hcY
      (M.Vopen _) (M.Vconn _) (M.Vbounded _) (M.Vfull _) (M.Ksub _) hx (M.core i)
    have hIncl := same_hole_width_inclusion (E i) (M.source_subset.trans (hYK i)) (hYK i)
      M.source_subset (A i) (B i)
    change w i≤1/k i at hIncl
    change 1/k i=(if (0:ℂ)∈M.W i then (d:ℝ) else 1)*w (next i) at hWidth
    rw [M.zero_W_iff hd] at hWidth
    by_cases hi : i=phase 0 <;> simp only [hi,ite_true,ite_false] at hWidth hIncl ⊢ <;> exact hIncl.trans_eq hWidth
  have hScale := actual_cyclic_width_scale (show 0<d by omega) w hEdge
  obtain ⟨m,a,D,_,hneq,hcomplete,hinc,herr⟩ := full_measured_diagram H L.openDomain L.two
    (L.core_area H hYc Ex TurnOut TurnIn)
  obtain ⟨S⟩ := actual_low_system L H Ex
  have hRank := actual_exterior_homology_rank L hUb hUs hconn hfull hn
  exact ⟨P,h,H,R,φ,θ,k,m,a,D,E,A,B,hScale,
    complete_positive_card H D S L.openDomain (physical_end_avoids_compact L) hneq L.two hRank,
    hneq,hcomplete,hinc,herr⟩

end
end GeneralMultibrot.PrimitiveActualCycleDiagram

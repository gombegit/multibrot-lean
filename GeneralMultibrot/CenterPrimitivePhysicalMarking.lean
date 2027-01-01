/-
SPDX-License-Identifier: Apache-2.0
Physical marked crossing data specialized to the genuine all-degree
center sphere: the full source Kahn proof is derived independently,
and cut/whole concatenations arise from ordered physical restrictions.
-/
module
public import GeneralMultibrot.CenterPrimitiveKahnSource
public import GeneralMultibrot.PrimitivePhysicalSegmentDecomposition
public import GeneralMultibrot.PrimitiveRetainedAlignment

@[expose] public section
open Set Topology Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveLevelHull GeneralMultibrot.CenterPrimitiveKahnSphereBase
open GeneralMultibrot.CenterPrimitiveKahnSource GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.PrimitivePhysicalSegmentDecomposition GeneralMultibrot.PrimitiveRetainedAlignment
open GeneralMultibrot.PrimitiveQuantitative
open scoped Classical
namespace GeneralMultibrot.CenterPrimitivePhysicalMarking
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
local notation "I" => unitInterval
local notation "Sph" => GeneralMultibrot.PrimitiveSphereHorizontal.Sph
local notation "Disk" => GeneralMultibrot.PrimitiveSphereHorizontal.diskImage
local notation "Hole" => GeneralMultibrot.PrimitiveSphereHorizontal.holes
local notation "PHom" => GeneralMultibrot.PrimitiveSphereHorizontal.Hom

variable {d p : ℕ} [NeZero p] {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
variable (hDisj : ∀ i : ℕ,i<p→ ∀ j : ℕ,j<p→ i≠j→ Disjoint (closure (U d c i)) (closure (U d c j)))
variable (hp : 2≤p)
local notation "D(" m ")" => preDiskUnion d p c m
local notation "S" => centerSys hd hc M hDisj hp

variable {κ w Wout Cerr : ℝ} (B : Arcs p κ w Wout Cerr) (Λ : Type) (N : ℕ)

/-- Genuine physical marking data only: actual center sphere marked
classes and exact subdivisions by the actual preimage disks. It does
not include any aligned graph property, Kahn hypothesis or Conc/Hom
concatenation assumptions. -/
structure PhysicalSegments where
  rev_ne : ∀ α,B.rev α≠α
  mark : B.Arc→C(I,Sph)
  mark_arc : ∀ α,SphereHArc D(0) (mark α)
  mark_src : ∀ α,mark α 0∈Disk (closure (U d c (B.asrc α).val))
  mark_rev : ∀ α,PHom D(0) (mark (B.rev α)) (revp (mark α))
  mark_disj : ∃ R : B.Arc→C(I,Sph),
    (∀ α,PHom D(0) (mark α) (R α)∧Function.Injective (R α))∧
      (∀ α,range (R (B.rev α))=range (R α))∧
      ∀ α α',α'≠α→α'≠B.rev α→Disjoint (range (R α)) (range (R α'))
  arc : Λ→B.Arc
  tlen : ℕ→Λ→ℕ
  tseg : ℕ→Λ→ℕ→C(I,Sph)
  tseg_arc : ∀ t≤N,∀ ℓ,∀ n<tlen t ℓ,SphereHArc D(t) (tseg t ℓ n)
  cut : ∀ t<N,∀ ℓ,∀ n<tlen t ℓ,∃ a : C(I,Sph),∃ L,
    PHom D(t) a (tseg t ℓ n)∧(∀ a∈L,∃ i<tlen (t+1) ℓ,a=tseg (t+1) ℓ i)∧
    PhysicalCuts a (Disk D(t+1)\Disk D(t)) (Hole D(t+1)) 0 1 L
  whole : ∀ t≤N,∀ ℓ,∃ b : C(I,Sph),PHom D(0) b (mark (arc ℓ))∧
    PhysicalCuts b (Disk D(t)\Disk D(0)) (Hole D(t)) 0 1
      ((List.range (tlen t ℓ)).map (tseg t ℓ))

variable {B Λ N} (P : PhysicalSegments (d:=d) (c:=c) B Λ N)

/-- Build the genuine source marking via the proved actual Kahn model
and the proved physical crossing concatenation lemma. -/
def actual_segment_alignment : SegmentAlign B Λ N where
  M := S
  K := actual_source_kahn hd hc M hDisj hp
  rev_ne := P.rev_ne
  mark := P.mark
  mark_arc α := (actual_HArc hd hc M hDisj hp 0 _).2 (P.mark_arc α)
  mark_src := P.mark_src
  mark_rev α := by
    rw [actual_Fl hd hc M hDisj hp 0]
    exact sphere_hom_iff.2 (P.mark_rev α)
  mark_disj := by
    obtain ⟨R,hR,hRev,hDis⟩ := P.mark_disj
    refine ⟨R,fun α=>?_,hRev,hDis⟩
    rw [actual_Fl hd hc M hDisj hp 0]
    exact ⟨sphere_hom_iff.2 (hR α).1,(hR α).2⟩
  arc := P.arc
  tlen := P.tlen
  tseg := P.tseg
  tseg_arc t ht ℓ n hn := (actual_HArc hd hc M hDisj hp t _).2 (P.tseg_arc t ht ℓ n hn)
  cut t ht ℓ n hn := by
    obtain ⟨a,L,hA,hL,hC⟩ := P.cut t ht ℓ n hn
    have hH₀ := sphere_hom_iff.2 hA
    obtain ⟨b,hB,hH⟩ := actual_physical_realization hH₀.left hC
    refine ⟨L,b,hL,?_,?_⟩
    · rw [actual_Dl hd hc M hDisj hp,actual_Dl hd hc M hDisj hp]
      exact hB
    · rw [actual_Fl hd hc M hDisj hp]
      exact hH.trans hH₀
  whole t ht ℓ := by
    obtain ⟨a,hA,hC⟩ := P.whole t ht ℓ
    have hH := sphere_hom_iff.2 hA
    obtain ⟨b,hB,hH'⟩ := actual_physical_realization hH.left hC
    refine ⟨b,?_,?_⟩
    · rw [actual_Dl hd hc M hDisj hp,actual_Dl hd hc M hDisj hp]
      exact hB
    · rw [actual_Fl hd hc M hDisj hp]
      exact hH'.trans hH

end
end GeneralMultibrot.CenterPrimitivePhysicalMarking

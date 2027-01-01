/- Source-only corrected-map integration; not a post-recovery kernel lock. -/
/- All true fine contour rings of the actual regular Galois
surface have pairwise disjoint physical bands. Their positive
push gives the genuine thin interior by removing exactly the
actual closed contour marks, not any abstract holes. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoRim
public import GeneralMultibrot.PrimitiveRingPositivePush
public import GeneralMultibrot.ActualPrimitiveThinCoverEndsChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoRawUpperChain
open GeneralMultibrot.ActualPrimitivePseudoTargetEndAtlas
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoUpperMarkedEnds
open GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp GeneralMultibrot.ActualPrimitivePseudoUpperArch
open GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface GeneralMultibrot.ActualPrimitivePseudoRim
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.PrimitiveActualRegularCover
open GeneralMultibrot.PrimitiveActualCircleAtlas GeneralMultibrot.PrimitiveRingCompression
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.RouteOrder
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph (trimmed)
namespace GeneralMultibrot.ActualPrimitivePseudoRimPush
set_option maxHeartbeats 2500000
set_option Elab.async false
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer
variable {S:Type}[TopologicalSpace S][T2Space S]
variable (G:S→↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer))(hG:IsCoveringMap G)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable (hFin:∀x:↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer),(G ⁻¹' {x}).Finite)
variable [Finite (Isl Q G)]

abbrev AllRing:=ΣI:Isl Q G,GeneralMultibrot.ActualPrimitivePseudoRim.Circle Q G I
def rings (j:AllRing Q G):GeneralMultibrot.RouteOrder.Ring S:=ring Q G hG hFin j.1 j.2

theorem actual_bands_disjoint:Pairwise (Disjoint on fun i:AllRing Q G=>band (rings Q G hG hFin i)):=by
  intro u v huv
  apply disjoint_left.2
  rintro x ⟨z,hz,rfl⟩ ⟨z',hz',he⟩
  obtain ⟨ho,p,hp,hL⟩:=ring_lift_point Q G hG hFin u.1 u.2 z.1 z.2 hz.2
  obtain ⟨ho',p',hp',hL'⟩:=ring_lift_point Q G hG hFin v.1 v.2 z'.1 z'.2 hz'.2
  have hI:u.1=v.1:=actual_component_mark_unique Q G u.1 v.1 ho (he ▸ ho')
  rcases u with ⟨I,u⟩
  rcases v with ⟨J,v⟩
  change I=J at hI
  subst J
  apply huv
  congr 1
  apply Subtype.ext
  rw [←chosen_line (pr Q I.1) (t_pos Q I.1) (t_lt Q I.1) I.2.val u,
    ←chosen_line (pr Q I.1) (t_pos Q I.1) (t_lt Q I.1) I.2.val v]
  exact same_line_of_meet hG (pr Q I.1) (t_pos Q I.1) (t_lt Q I.1) I.2.val
    (pr_period Q I.1) (pr_exact Q I.1) _ _ (hL.symm.trans (he.symm.trans hL'))

theorem actual_thin_closed_minus_circles:
    upperThin Q G=(arch Q G hG Ex).S ∅\⋃i:AllRing Q G,range (rings Q G hG hFin i).c:=by
  ext x
  have hEqu:x∈upperThin Q G↔physicalG G x∈U\⋃i:ZMod p,closure (Q.M.B i):=by
    change (G x:X₀).val∈trimmed H Q.L Q.r↔_
    rw [Q.hV]
    rfl
  constructor
  · intro hx
    have hX:=hEqu.1 hx
    have hxV:x∈(arch Q G hG Ex).S ∅:=(arch_S_empty_iff Q G hG Ex x).2
      (fun i hi=>hX.2 (mem_iUnion.2 ⟨i,subset_closure hi⟩))
    refine ⟨hxV,?_⟩
    intro h
    obtain ⟨i,s,hs⟩:=mem_iUnion.1 h
    have hClosed:x∈fineClosed Q G i.1:=hs ▸ ring_on_fine Q G hG hFin i.1 i.2 s
    exact hX.2 (mem_iUnion.2 ⟨i.1.1,hClosed.2⟩)
  · rintro ⟨hxV,hRing⟩
    refine hEqu.2 ⟨(G x).property.1,?_⟩
    intro h
    obtain ⟨i,hi⟩:=mem_iUnion.1 h
    have hR:=Rbig_bounds Q i
    have hL:x∈islandRegion Q G i:=actual_closed_fine_in_large Q i (Rbig Q i) hR.1 hR.2 (G x) hi
    obtain ⟨I,hI,hxI⟩:=actual_island_component_at Q G i x hL
    have hClosed:x∈fineClosed Q G I:=⟨hxI,by simpa [hI] using hi⟩
    obtain ⟨j,s,hs,he⟩:=ring_cover Q G hG Ex hFin I x hClosed hxV
    exact hRing (mem_iUnion.2 ⟨⟨I,j⟩,s,he.symm⟩)

include hFin in
/-- Genuine joint positive push on the complete actual regular
Galois surface, preserving the true thin surface for all times
and sending the full closed fine-mark exterior into it at positive
times. -/
theorem actual_upper_positive_push:
    ∃Push:unitInterval×S→S,
      Continuous Push∧(∀x,Push (0,x)=x)∧
      (∀s x,x∈upperThin Q G→Push (s,x)∈upperThin Q G)∧
      ∀s:unitInterval,0<(s:ℝ)→∀x∈(arch Q G hG Ex).S ∅,Push (s,x)∈upperThin Q G:=by
  letI:∀I:Isl Q G,Finite (GeneralMultibrot.ActualPrimitivePseudoRim.Circle Q G I):=circle_finite Q G hG hFin
  letI:Finite (AllRing Q G):=inferInstance
  letI:Fintype (AllRing Q G):=Fintype.ofFinite _
  letI:DecidableEq (AllRing Q G):=Classical.decEq _
  let R:=rings Q G hG hFin
  have hSide(i:AllRing Q G):Side ((arch Q G hG Ex).S ∅) (R i):=ring_side Q G hG Ex hFin i.1 i.2 ∅ (by simp)
  have hp:=GeneralMultibrot.PrimitiveRingPositivePush.actual_full_positive_push R hSide
    (actual_bands_disjoint Q G hG hFin) (actual_thin_closed_minus_circles Q G hG Ex hFin)
  exact ⟨GeneralMultibrot.PrimitiveRingPositivePush.fullPush R,hp⟩
end GeneralMultibrot.ActualPrimitivePseudoRimPush

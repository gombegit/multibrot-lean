/- All original (untrimmed) physical-level AF marked systems are
chosen from the literal actual compact PartTower BEFORE refining any
positive contours. Retain the ordinary exterior coordinates used
for actual whole-Arc projection along the same physical covering. -/
module
public import GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
public import GeneralMultibrot.CanonicalActualSharedInnerEnds
public import GeneralMultibrot.ActualPrimitiveOriginalLowPreselection
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric Bornology
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalActualSharedInnerEnds
open GeneralMultibrot.ActualPrimitiveOriginalLowPreselection
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
namespace GeneralMultibrot.ActualPrimitiveOriginalAtlasFamily
set_option maxHeartbeats 3500000
variable {F:ℂ→ℂ}{K:Set ℂ}(Q:PartTower F K)
theorem actual_part_card_mono(t:ℕ):(Q.P t).n≤(Q.P (t+1)).n:=by
  have hI:Injective (Q.old t):=by
    intro i j he
    by_contra hn
    obtain ⟨x,hx⟩:=(Q.P t).nonempty i
    have hEq:(Q.P t).E i=(Q.P t).E j:=(Q.old_eq t i).symm.trans (he ▸ Q.old_eq t j)
    exact disjoint_left.1 ((Q.P t).disj hn) hx (hEq ▸ hx)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (Q.old t) hI
theorem actual_part_at_least_two(h:2≤(Q.P 0).n)(t:ℕ):2≤(Q.P t).n:=by
  induction t with
  | zero=>exact h
  | succ t ih=>exact ih.trans (actual_part_card_mono Q t)

structure Atlas (t:ℕ)(V:Set ℂ) where
  holes:PhysicalHoles V (Q.P t).E
  P:Option (Fin (Q.P t).n)→ℂ→ℂ
  h:Option (Fin (Q.P t).n)→ℝ
  H:Sys (physicalDomain V (Q.P t).E) (physicalF V (Q.P t).E) P h
  Ex:EndExhaustion (U:=V) (K:=(Q.P t).E) P h
  φ:Fin (Q.P t).n→ℂ→ℂ
  θ:Fin (Q.P t).n→ℂ→ℂ
  outside:∀i,ExteriorPair ((Q.P t).E i) (φ i) (θ i)
  global:∀i,UniversalEnd (physicalDomain V (Q.P t).E) (𝓝ˢ ((Q.P t).E i)) (θ i) (P (some i)) (h (some i))
  lowPlan:LowPlan H
variable (t:ℕ)(V:Set ℂ)
variable (hTwo:2≤(Q.P 0).n)
variable (hVo:IsOpen V)(hVb:IsBounded V)(hVs:IsSimplyConnected V)
variable (hSub:core F K t⊆V)
include hTwo hVo hVb hVs hSub in
theorem actual_original_level_atlas:Nonempty (Atlas Q t V):=by
  let C:PhysicalHoles V (Q.P t).E:=
    ⟨actual_part_at_least_two Q hTwo t,hVo,(Q.P t).compact,fun i=>(Q.P t).sub i |>.trans hSub,
      fun i j hn=>(Q.P t).disj hn⟩
  choose φ θ hE using fun i=>exterior_pair_exists ((Q.P t).compact i) ((Q.P t).connected i)
    ((Q.P t).full i) ((Q.P t).nontriv i)
  obtain ⟨P,h,H,_,Ex,_,_,hM⟩:=actual_physical_marked_inner_system C hVb hVs (Q.P t).connected
    (Q.P t).full (Q.P t).nontriv hE
  obtain ⟨L⟩:=actual_original_low_plan C H Ex
  exact ⟨⟨C,P,h,H,Ex,φ,θ,hE,hM,L⟩⟩

variable {T:Type}[Finite T](level:T→ℕ)(Vt:T→Set ℂ)
variable (hO:∀t,IsOpen (Vt t))(hB:∀t,IsBounded (Vt t))(hS:∀t,IsSimplyConnected (Vt t))
variable (hCore:∀t,core F K (level t)⊆Vt t)
include hTwo hO hB hS hCore in
theorem actual_original_atlas_family:Nonempty (∀t:T,Atlas Q (level t) (Vt t)):=by
  exact ⟨fun t=>(actual_original_level_atlas Q (level t) (Vt t) hTwo (hO t) (hB t) (hS t) (hCore t)).some⟩

namespace Atlas
variable {Q t V}(A:Atlas Q t V)
theorem actual_original_outer_domain_eq:
    physicalDomain V (Q.P t).E=V\core F K t:=by rw [physicalDomain,←(Q.P t).actual_whole_union]
end Atlas
end GeneralMultibrot.ActualPrimitiveOriginalAtlasFamily
#print axioms GeneralMultibrot.ActualPrimitiveOriginalAtlasFamily.actual_original_atlas_family

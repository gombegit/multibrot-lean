/- The actual corrected full Galois frame, its same finite small
island labels, actual enlarged canonical collars and true lifted
Rim. Local circle count and rank use each actual |H_i|. This is
independent of the pending retained-leaf Prepared assembly. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoActualTargetAtlas
public import GeneralMultibrot.ActualPrimitivePseudoEnlargedFiberRank
public import GeneralMultibrot.ActualPrimitivePseudoSmallIslandRank
public import GeneralMultibrot.ActualPrimitivePseudoSmallIslandDown
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitiveCycleIndex GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.ActualPrimitivePseudoGaloisFrame GeneralMultibrot.ActualPrimitivePseudoFrameChart
open GeneralMultibrot.ActualPrimitivePseudoActualEnlargedMarks GeneralMultibrot.ActualPrimitivePseudoActualEnlargedClosure
open GeneralMultibrot.ActualPrimitivePseudoActualArch GeneralMultibrot.ActualPrimitivePseudoActualRim
open GeneralMultibrot.ActualPrimitivePseudoActualTargetAtlas GeneralMultibrot.ActualPrimitivePseudoEnlargedFiberRank
open GeneralMultibrot.ActualPrimitivePseudoPhysicalCollarClamp GeneralMultibrot.ActualPrimitivePseudoSmallIslandLabels
open GeneralMultibrot.ActualPrimitivePseudoSmallIslandRank GeneralMultibrot.ActualPrimitivePseudoSmallIslandDown
open GeneralMultibrot.PrimitiveActualGaloisFactor GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.RouteOrder GeneralMultibrot.RoutePunct
namespace GeneralMultibrot.ActualPrimitivePseudoActualFrameArchRim
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M:PseudoMarked d p c φ}
variable (O:Outer M)(hd:2≤d){K:Fin p→Set ℂ}(A:PhysicalHoles O.U K)
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (H:GeneralMultibrot.CanonicalIdeal.Sys (physicalDomain O.U K) (physicalF O.U K) P h)(L:LowSystem H)
variable (Ex:EndExhaustion (U:=O.U) (K:=K) P h)
variable (r R:Fin p→ℝ)(hr:∀i,0<r i∧r i<R i)(hR:∀i,R i<L.k (some i))
variable (hK:∀i:ZMod p,M.K i=K (phase i))
variable (hB:∀i:ZMod p,M.B i=fill (K:=K) (P:=P) (phase i) (r (phase i)))
variable (hFr:∀i:ZMod p,frontier (M.B i)=(fun x:ℝ=>P (some (phase i)) ((x:ℂ)+(r (phase i):ℂ)*I)) '' Icc 0 1)
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) O
local notation "B₀"=>fun i:ZMod p=>large (τ:=τ) O (K:=K) (P:=P) i (R (phase i))
local notation "D₀"=>C (τ:=τ) O
local notation "π₀"=>π (τ:=τ) O
local notation "baseX"=>commonPoint (τ:=τ) O
local notation "hp₀"=>covered (τ:=τ) O hd
local notation "G₀"=>globalGroup (τ:=τ) O hd
local notation "H₀"=>localGroup (τ:=τ) O hd
variable {m:ℕ}(u:Fin (m+1)≃↥(Sheet (τ:=τ) O))
local notation "S₀"=>↥(Regular (P:=π₀) (x₀:=baseX) (m:=m) u)
local notation "g₀"=>projection (P:=π₀) (x₀:=baseX) (m:=m) u
local notation "J₀"=>Island (G:=g₀) D₀
variable [lpc:LocallyPathConnectedSpace ↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) O)]
variable (W:FrameData O hd u)
local notation "hrₛ"=>fun i:Fin p=>⟨(hr i).1,(hr i).2.trans (hR i)⟩
omit lpc in
include A H L Ex r hr hR in
lemma mark_big_open (i:ZMod p):IsOpen (B₀ i):=
  actual_large_open (τ:=τ) O A H L Ex r hrₛ i (R (phase i)) (hr _).2 (hR _)
omit lpc in
include A H L Ex r hr hR hK hB W in
lemma mark_big_reflect (i:ZMod p)(a b:S₀)(ha:g₀ a∈D₀ i)(hb:g₀ b∈D₀ i)
    (hab:b∈connectedComponentIn (g₀⁻¹'B₀ i) a):b∈connectedComponentIn (g₀⁻¹'D₀ i) a:=
  (actual_enlarged_mark_components (τ:=τ) O A H L Ex r hrₛ hK hB i (R (phase i)) (hr _).2 (hR _) W.projCover).1 a b ha hb hab
omit lpc in
include A H L Ex r hr hR hK hB W in
lemma mark_big_meets (i:ZMod p)(a:S₀)(ha:g₀ a∈B₀ i):
    ∃b:S₀,g₀ b∈D₀ i∧b∈connectedComponentIn (g₀⁻¹'B₀ i) a:=
  (actual_enlarged_mark_components (τ:=τ) O A H L Ex r hrₛ hK hB i (R (phase i)) (hr _).2 (hR _) W.projCover).2 a ha
omit lpc in
include r hr hB hFr in
lemma mark_closure (i:ZMod p):closure (D₀ i)⊆B₀ i:=
  actual_punctured_small_closure (τ:=τ) O r R hr hB hFr i
omit lpc in
include A H L hR in
lemma mark_big_disjoint:Pairwise (Disjoint on B₀):=
  actual_large_physical_disj (τ:=τ) O A H L R hR
include hd lpc in
lemma islands_fin:Finite J₀:=actual_fine_islands_finite O hd u
def actualArch:Arch S₀ J₀:=
  arch W.projCover D₀ B₀ (Copen O)
    (mark_big_open O A H L Ex r R hr hR)
    (mark_closure O r R hr hB hFr)
    (mark_big_reflect O hd A H L Ex r R hr hR hK hB u W)
    (mark_big_disjoint O A H L R hR) (islands_fin O hd u)
def actualRim:Rim (actualArch O hd A H L Ex r R hr hR hK hB hFr u W):=
  rim W.projCover D₀ B₀ (Copen O)
    (mark_big_open O A H L Ex r R hr hR)
    (mark_closure O r R hr hB hFr)
    (mark_big_reflect O hd A H L Ex r R hr hR hK hB u W)
    (mark_big_disjoint O A H L R hR) (islands_fin O hd u)
    (atlas (τ:=τ) O H L r R hr hR hK hB hFr) W.frameFin

include A H L Ex r hr hR hK hB hFr W in
/-- Every actual component has its literal same phase label, with
size and rank bounded by its original local monodromy, even after
enlargement. -/
theorem actual_large_region_local_rank (i:ZMod p)(g:G₀):
    let J:=bigIsland D₀ B₀ (isl O hd u i g)
    (∀y:X₀,(J∩g₀⁻¹'{y}).encard≤Nat.card ↥(H₀ i))∧Gen (Nat.card ↥(H₀ i)*τ) J:=by
  let x:=marked O hd u i g
  have hx:g₀ x∈D₀ i:=marked_mem O hd u i g
  have hSub:D₀ i⊆B₀ i:=subset_closure.trans (mark_closure O r R hr hB hFr i)
  obtain ⟨T,h0,hIn,h1,hSm⟩:=actual_enlarged_mark_clamp (τ:=τ) O A H L Ex r hrₛ hK hB i (R (phase i)) (hr _).2 (hR _)
  have he:bigIsland D₀ B₀ (isl O hd u i g)=connectedComponentIn (g₀⁻¹'B₀ i) x:=by
    let I:J₀:=isl O hd u i g
    have hz:point D₀ I∈I.2.val:=by
      rw[point_component]
      exact mem_connectedComponentIn (point_mem D₀ I)
    have hp:point D₀ I∈connectedComponentIn (g₀⁻¹'D₀ i) x:=hz
    exact (connectedComponentIn_eq (connectedComponentIn_mono x (preimage_mono hSub) hp)).symm
  rw[he]
  exact actual_enlarged_component_local_rank W.projCover hSub
    (mark_big_open O A H L Ex r R hr hR i) T h0 hIn h1 hSm
    (actual_frame_projection_proper O hd u W) W.frameFin hx
    (localPoint (τ:=τ) O i).property (localRank (τ:=τ) O i)
    (actual_fine_isl_local_fiber_bound O hd u i g)

/-- Actual number of physical rims of a marked component is bounded
by its local |H_i|, not a global-degree proxy. -/
theorem actual_local_rim_count (i:ZMod p)(g:G₀):
    ENat.card ((actualRim O hd A H L Ex r R hr hR hK hB hFr u W).Cir (isl O hd u i g))≤
      Nat.card ↥(H₀ i):=by
  have h:=actual_large_region_local_rank O hd A H L Ex r R hr hR hK hB hFr u W i g
  exact (circle_count W.projCover D₀ B₀
    (atlas (τ:=τ) O H L r R hr hR hK hB hFr) W.frameFin (isl O hd u i g)).trans (h.1 _)
end GeneralMultibrot.ActualPrimitivePseudoActualFrameArchRim

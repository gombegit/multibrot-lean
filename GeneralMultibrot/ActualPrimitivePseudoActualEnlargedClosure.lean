/- Fine and enlarged physical marks are the actual low strips of the
same canonical corrected cycle. Their true closures remain in the
correct enlarged open mark, and different enlarged marks are disjoint. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoActualEnlargedMarks
public import GeneralMultibrot.ActualPrimitivePseudoEnlargedComponentFineClosure
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitiveCycleIndex GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.ActualPrimitivePseudoGaloisFrame GeneralMultibrot.ActualPrimitivePseudoActualEnlargedMarks
open GeneralMultibrot.ActualPrimitivePseudoPhysicalCollarClamp GeneralMultibrot.ActualPrimitiveFixedHeightCollar
namespace GeneralMultibrot.ActualPrimitivePseudoActualEnlargedClosure
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1900000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M:PseudoMarked d p c φ}
variable (O:Outer M){K:Fin p→Set ℂ}(A:PhysicalHoles O.U K)
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (H:Sys (physicalDomain O.U K) (physicalF O.U K) P h)(L:LowSystem H)
variable (r R:Fin p→ℝ)(hr:∀i,0<r i∧r i<R i)(hR:∀i,R i<L.k (some i))
variable (hB:∀i:ZMod p,M.B i=fill (K:=K) (P:=P) (phase i) (r (phase i)))
variable (hFr:∀i:ZMod p,frontier (M.B i)=(fun x:ℝ=>P (some (phase i)) ((x:ℂ)+(r (phase i):ℂ)*I)) '' Icc 0 1)
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) O
local notation "big"=>fun i=>large (τ:=τ) O (K:=K) (P:=P) i (R (phase i))
include hr hB hFr in
theorem actual_physical_small_closure (i:ZMod p):
    closure (M.B i)⊆fill (K:=K) (P:=P) (phase i) (R (phase i)):=by
  rw[closure_eq_self_union_frontier,hFr,hB]
  apply union_subset
  · exact union_subset_union subset_rfl (image_mono (S_mono (hr _).2.le))
  · rintro _ ⟨t,ht,rfl⟩
    exact Or.inr ⟨(t:ℂ)+(r (phase i):ℂ)*I,by simp[S,(hr _).1,(hr _).2],rfl⟩

include hr hB hFr in
theorem actual_punctured_small_closure (i:ZMod p):
    closure (C (τ:=τ) O i)⊆big i:=by
  have hX:=targetOpen (τ:=τ) O
  change closure (Subtype.val ⁻¹' M.B i:Set X₀)⊆Subtype.val ⁻¹' fill (K:=K) (P:=P) (phase i) (R (phase i))
  rw[←hX.isOpenMap_subtype_val.preimage_closure_eq_closure_preimage continuous_subtype_val]
  exact preimage_mono (actual_physical_small_closure r R hr hB hFr i)

include A H hR in
theorem actual_large_physical_disj:Pairwise (Disjoint on fun i:ZMod p=>big i):=by
  intro i j hij
  apply disjoint_left.2
  intro z hz hz'
  have hI:phase i≠phase j:=(ZMod.finEquiv p).symm.injective.ne hij
  change (z:ℂ)∈K (phase i)∪P (some (phase i)) '' S (R (phase i)) at hz
  change (z:ℂ)∈K (phase j)∪P (some (phase j)) '' S (R (phase j)) at hz'
  have hH(i:Fin p):R i≤h (some i)/2:=(hR i).le.trans (L.half _)
  have hMap(i:Fin p)(y:ℂ)(hy:y∈S (R i)):P (some i) y∈physicalDomain O.U K:=
    (H.af _).maps (S_mono ((hH i).trans (half_le_self (H.pos _).le)) hy)
  rcases hz with hki|⟨a,ha,hea⟩
  · rcases hz' with hkj|⟨b,hb,heb⟩
    · exact disjoint_left.1 (A.disj _ _ hI) hki hkj
    · exact (hMap _ _ hb).2 (mem_iUnion.2 ⟨phase i,heb.symm ▸ hki⟩)
  · rcases hz' with hkj|⟨b,hb,heb⟩
    · exact (hMap _ _ ha).2 (mem_iUnion.2 ⟨phase j,hea.symm ▸ hkj⟩)
    · exact hI (Option.some.inj (actual_sys_half_distinct H (S_mono (hH _) ha) (S_mono (hH _) hb) (hea.trans heb.symm)))
end GeneralMultibrot.ActualPrimitivePseudoActualEnlargedClosure

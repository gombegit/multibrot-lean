/- True retained first-return bound. Isolated broad collars at the
two original canonical ends contain every corresponding low leaf
height; positive primary contours miss the compact middle. Every
fine proper gap lying wholly in such a broad collar is peripheral,
so the actual certified nontrivial retained prefix starts in the
lower band and meets its first terminal primary in the upper band.
This resolves the first-return-versus-whole-base distinction.
Source-only until central retained-walk and collar product cone. -/
module
public import GeneralMultibrot.ActualPrimitiveCollarPeripheralGap
public import GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk
public import GeneralMultibrot.ActualPrimitivePhysicalGapPaths
public import GeneralMultibrot.ActualPrimitiveRetainedPrefixRegular
@[expose] public section
noncomputable section
open Set Function Topology Metric
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery (I₀ J)
open GeneralMultibrot.ActualPrimitiveCollarPeripheralGap
open GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths
open GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk
open GeneralMultibrot.RouteArcCount
namespace GeneralMultibrot.ActualPrimitiveRetainedBandBounds
set_option maxHeartbeats 3500000
variable {q:ℕ}{U:Set ℂ}{KT:Fin q→Set ℂ}{Prim:Set (Fin q)}{g:ℝ→ℂ}{e f:Fin q}
variable (W:PhysicalWalk (U:=U) (K:=KT) Prim g e)
local notation "X"=>physicalDomain U KT
def firstIndex : Fin W.n := ⟨0,W.pos⟩
def last:Fin W.n:=⟨W.n-1,by have:=W.pos;omega⟩
variable (a b:ℝ)(ha:0<a)(hab:a<b)(hb:b<1)
variable (WL WR:Set ℂ)(hLC:IsCompact (closure WL))(hRC:IsCompact (closure WR))
variable (hL:∀u∈Ioc (0:ℝ) a,g u∈closure WL)
variable (hR:∀u∈Ico b (1:ℝ),g u∈closure WR)
variable (hSubL:closure WL\KT e⊆physicalDomain U KT)(hSubR:closure WR\KT f⊆physicalDomain U KT)
variable (EL:↥(Ioc (0:ℝ) 1)×↥(frontier WL)≃ₜ↥(closure WL\KT e))
variable (ER:↥(Ioc (0:ℝ) 1)×↥(frontier WR)≃ₜ↥(closure WR\KT f))
variable (he:e∈Prim)
variable (hHit:∀u∈Ioo (0:ℝ) 1,∀i∈Prim,g u∈KT i→(u≤a∧i=e)∨(b≤u∧i=f))
variable (v:Fin q)(hv:v∈Prim)(hEnd:W.tgt (last W)=some v)
theorem actual_gap_time_range(i:Fin W.n)(u:I₀):
    W.left i+(u:ℝ)*(W.right i-W.left i)∈Icc (W.left i) (W.right i):=by
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg u.property.1 (sub_pos.2 (W.bounds i).2.1).le)
  · nlinarith only [mul_le_mul_of_nonneg_right u.property.2 (sub_pos.2 (W.bounds i).2.1).le]
theorem actual_gap_avoids_mark(i:Fin q):Disjoint X (KT i):=
  disjoint_left.2 (fun _ hz h=>hz.2 (mem_iUnion.2 ⟨i,h⟩))
include hLC hRC hL hR hSubL hSubR EL ER he hHit hv hEnd in
theorem actual_retained_bounds:W.left (firstIndex W)≤a∧b≤W.right (last W)∧v=f:=by
  have noL (i : Fin W.n) : ¬ W.right i ≤ a := by
    intro h
    let s:=W.seg i
    have hRange(t:J):(gapPath s.γ s.inner t:ℂ)∈closure WL:=by
      let u:I₀:=⟨t,t.property.1.le,t.property.2.le⟩
      change s.γ u∈closure WL
      rw[s.eq]
      have hT:=actual_gap_time_range W i u
      exact hL _ ⟨(W.bounds i).1.trans_le hT.1,hT.2.trans h⟩
    exact s.nontriv (actual_collar_excursion_peripheral hLC (actual_gap_avoids_mark (U:=U) (KT:=KT) e) hSubL EL (gapPath s.γ s.inner) s.proper hRange)
  have noR (i : Fin W.n) : ¬ b ≤ W.left i := by
    intro h
    let s:=W.seg i
    have hRange(t:J):(gapPath s.γ s.inner t:ℂ)∈closure WR:=by
      let u:I₀:=⟨t,t.property.1.le,t.property.2.le⟩
      change s.γ u∈closure WR
      rw[s.eq]
      have hT:=actual_gap_time_range W i u
      exact hR _ ⟨h.trans hT.1,hT.2.trans_lt (W.bounds i).2.2⟩
    exact s.nontriv (actual_collar_excursion_peripheral hRC (actual_gap_avoids_mark (U:=U) (KT:=KT) f) hSubR ER (gapPath s.γ s.inner) s.proper hRange)
  have hStart:g (W.left (firstIndex W))∈KT e:=by
    have hS: (W.seg (firstIndex W)).γ 0∈KT (W.src (firstIndex W)):=(W.seg (firstIndex W)).start
    rw[(W.seg (firstIndex W)).eq] at hS
    simpa [firstIndex,W.first] using hS
  have hLHit:=hHit _ ⟨(W.bounds (firstIndex W)).1,(W.bounds (firstIndex W)).2.1.trans (W.bounds (firstIndex W)).2.2⟩ e he hStart
  have hStartBound:W.left (firstIndex W)≤a:=hLHit.elim And.left (fun h=>False.elim
    ((noR (firstIndex W)) h.1))
  have hFinish:g (W.right (last W))∈KT v:=by
    have hS:(W.seg (last W)).γ 1∈endBoundary U KT (some v):=hEnd▸(W.seg (last W)).finish
    rw[(W.seg (last W)).eq] at hS
    simpa [endBoundary] using hS
  have hRHit:=hHit _ ⟨(W.bounds (last W)).1.trans (W.bounds (last W)).2.1,(W.bounds (last W)).2.2⟩ v hv hFinish
  have hFirstRight:W.right (firstIndex W)≤W.right (last W):=by
    by_cases he:(firstIndex W)=last W
    · rw[he]
    · have hLt:(firstIndex W)<last W:=lt_of_le_of_ne (by change (0:ℕ) ≤ (last W).val; omega) he
      exact (W.order (firstIndex W) (last W) hLt).trans (W.bounds (last W)).2.1.le
  rcases hRHit with h|h
  · exact False.elim ((noL (firstIndex W)) (hFirstRight.trans h.1))
  · exact ⟨hStartBound,h.1,h.2⟩
end GeneralMultibrot.ActualPrimitiveRetainedBandBounds

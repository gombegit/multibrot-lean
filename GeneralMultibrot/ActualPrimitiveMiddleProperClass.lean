/- Actual compact representatives with identical preserved source
middle, followed by the endpoint-corrected compact family, yield
the actual open proper homotopy. This is a genuine PHom in the
original older center exterior, not an ordinary homotopy claim. -/
module
public import GeneralMultibrot.ActualPrimitiveCorrectedMiddleCap
public import GeneralMultibrot.ActualPrimitiveWeakRepresentative
public import GeneralMultibrot.ActualPrimitiveCompactEndpointFrontier
public import GeneralMultibrot.ActualPrimitivePHomJoinRecovery
@[expose] public section
noncomputable section
open Set Topology Function Metric
open GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.ActualPrimitiveWeakRepresentative
open GeneralMultibrot.ActualPrimitiveRawSameCompact
open GeneralMultibrot.ActualPrimitiveClosedCompactDeform
open GeneralMultibrot.ActualPrimitiveCompactClassBothWays
open GeneralMultibrot.ActualPrimitiveTrackCorrectedMiddle (pause)
open GeneralMultibrot.ActualPrimitiveCorrectedMiddleCap
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery
open GeneralMultibrot.PrimitivePhysicalSegmentDecomposition (lerpParam lerp_mem)
namespace GeneralMultibrot.ActualPrimitiveMiddleProperClass
set_option maxHeartbeats 3700000
variable {ι:Type*}(E:ι→ℂ≃ₜℂ)
variable (B:ι→ℝ)(hB:∀k,1<B k)(hDis:Pairwise (Disjoint on broad E B))
variable (i j:ι)(l r:J)(hlr:(l:ℝ)<r)

def middleJ(t:I₀):J:=
  let z:=lerpParam (clos l) (clos r) t
  have hz:=lerp_mem (a:=clos l) (b:=clos r) (show clos l≤clos r from hlr.le) t
  ⟨(z:ℝ),l.property.1.trans_le (show (l:ℝ)≤(z:ℝ) from hz.1),
    (show (z:ℝ)≤(r:ℝ) from hz.2).trans_lt r.property.2⟩
lemma middle_mem(t:I₀):(middleJ l r hlr t:ℝ)∈Icc (l:ℝ) (r:ℝ):=
  lerp_mem (a:=clos l) (b:=clos r) (show clos l≤clos r from hlr.le) t
lemma clos_middle(t:I₀):clos (middleJ l r hlr t)=lerpParam (clos l) (clos r) t:=rfl

lemma disk_norm_of_frontier(k:ι){z:ℂ}(hz:z∈frontier (disk E k)):
    ‖(E k).symm z‖=1:=by
  have hC:IsClosed (disk E k):=((isCompact_closedBall (0:ℂ) 1).image (E k).continuous).isClosed
  have hD:z∈disk E k:=by rw [frontier,hC.closure_eq] at hz;exact hz.1
  have hN:‖(E k).symm z‖≤1:=(mem_disk_iff E k z).1 hD
  refine le_antisymm hN (le_of_not_gt ?_)
  intro hn
  have hO:IsOpen (E k ''ball (0:ℂ) 1):=(E k).isOpenMap _ isOpen_ball
  have hI:E k ''ball 0 1⊆interior (disk E k):=interior_maximal (image_mono ball_subset_closedBall) hO
  have hx:z∈E k ''ball 0 1:=⟨(E k).symm z,mem_ball_zero_iff.mpr hn,(E k).apply_symm_apply z⟩
  exact hz.2 (hI hx)

variable {β:J→ext E}
lemma rep_norm_start(R:WeakRepresentative E B β i j l r):
    ‖(E i).symm (R.compact 0)‖=1:=by
  apply disk_norm_of_frontier E i
  exact completed_start_frontier (B:=ext E)
    (((isCompact_closedBall (0:ℂ) 1).image (E i).continuous).isClosed)
    (disjoint_left.2 (fun z hz hi=>hz (mem_iUnion.2 ⟨i,hi⟩))) R.start R.interior
lemma rep_norm_finish(R:WeakRepresentative E B β i j l r):
    ‖(E j).symm (R.compact 1)‖=1:=by
  apply disk_norm_of_frontier E j
  exact completed_finish_frontier (B:=ext E)
    (((isCompact_closedBall (0:ℂ) 1).image (E j).continuous).isClosed)
    (disjoint_left.2 (fun z hz hi=>hz (mem_iUnion.2 ⟨j,hi⟩))) R.finish R.interior

variable (β₀ β₁:J→ext E)
variable (hc₀:Continuous β₀)(hc₁:Continuous β₁)
variable (hl₀:∀t:J,(t:ℝ)≤l→(β₀ t:ℂ)∈broad E B i)
variable (hr₀:∀t:J,(r:ℝ)≤t→(β₀ t:ℂ)∈broad E B j)
variable (hl₁:∀t:J,(t:ℝ)≤l→(β₁ t:ℂ)∈broad E B i)
variable (hr₁:∀t:J,(r:ℝ)≤t→(β₁ t:ℂ)∈broad E B j)
variable (hLo₀:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qL E β₀ i t‖<1+ε)
variable (hHi₀:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qR E β₀ j t‖<1+ε)
variable (hLo₁:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qL E β₁ i t‖<1+ε)
variable (hHi₁:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qR E β₁ j t‖<1+ε)

variable (M:C(I₀×I₀,ℂ))(hM:∀z,M z∈ext E)
variable (hML:∀s:I₀,M (s,0)∈broad E B i)(hMR:∀s:I₀,M (s,1)∈broad E B j)
variable (hM0:∀t:I₀,M (0,t)=(β₀ (middleJ l r hlr (pause t)):ℂ))
variable (hM1:∀t:I₀,M (1,t)=(β₁ (middleJ l r hlr (pause t)):ℂ))

include hB hDis hc₀ hc₁ hl₀ hr₀ hl₁ hr₁ hLo₀ hHi₀ hLo₁ hHi₁ hM hML hMR hM0 hM1 in
theorem actual_corrected_middle_proper_class:PHom β₀ β₁:=by
  obtain ⟨R₀⟩:=actual_weak_compact_representative E B β₀ i j l r hlr.le hB hDis hc₀ hl₀ hr₀ hLo₀ hHi₀
  obtain ⟨R₁⟩:=actual_weak_compact_representative E B β₁ i j l r hlr.le hB hDis hc₁ hl₁ hr₁ hLo₁ hHi₁
  have hS0(t:I₀):M (0,t)=R₀.compact (lerpParam (clos l) (clos r) (pause t)):=by
    rw [←clos_middle l r hlr (pause t),R₀.exactRaw _ (middle_mem l r hlr _)]
    exact hM0 t
  have hS1(t:I₀):M (1,t)=R₁.compact (lerpParam (clos l) (clos r) (pause t)):=by
    rw [←clos_middle l r hlr (pause t),R₁.exactRaw _ (middle_mem l r hlr _)]
    exact hM1 t
  have hComp:=actual_corrected_compact_class E i j l r hlr M hM R₀.compact R₀.interior
    B hB hDis hML hMR R₁.compact R₁.interior
    (rep_norm_start E B i j l r R₀) (rep_norm_finish E B i j l r R₀)
    (rep_norm_start E B i j l r R₁) (rep_norm_finish E B i j l r R₁)
    R₀.startBroad R₀.finishBroad R₁.startBroad R₁.finishBroad hS0 hS1
  let γ₀:=opened E R₀.compact R₀.interior
  let γ₁:=opened E R₁.compact R₁.interior
  have hA:PHom β₀ γ₀:=⟨R₀.H,R₀.proper,R₀.startHom,fun t=>Subtype.ext (R₀.finishHom t)⟩
  have hZ:PHom β₁ γ₁:=⟨R₁.H,R₁.proper,R₁.startHom,fun t=>Subtype.ext (R₁.finishHom t)⟩
  obtain ⟨Q,hQ,hQ0,hQ1⟩:=actual_compact_to_open_class E R₀.compact R₁.compact hComp
  have hMid:PHom γ₀ γ₁:=⟨Q,hQ,fun t=>Subtype.ext (hQ0 t),fun t=>Subtype.ext (hQ1 t)⟩
  exact phom_trans hA (phom_trans hMid (phom_symm hZ))
end GeneralMultibrot.ActualPrimitiveMiddleProperClass
#print axioms GeneralMultibrot.ActualPrimitiveMiddleProperClass.actual_corrected_middle_proper_class

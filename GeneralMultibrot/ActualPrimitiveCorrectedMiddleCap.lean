/- Real compact proper homotopy from a corrected finite middle.
Nothing is presumed about the original paths landing: this lemma
is applied to actual compact representatives with identical raw
middle retained. Arbitrary endpoint cutoff radii are allowed,
including returning arcs at the same physical hole. -/
module
public import GeneralMultibrot.ActualPrimitiveInteriorPause
public import GeneralMultibrot.ActualPrimitiveCompactClassBothWays
@[expose] public section
noncomputable section
open Set Topology Function Metric
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery
open GeneralMultibrot.ActualPrimitiveCompactCapFamily
open GeneralMultibrot.ActualPrimitiveClosedCompactDeform
open GeneralMultibrot.ActualPrimitiveInteriorPause
open GeneralMultibrot.ActualPrimitiveTrackCorrectedMiddle (pause pause_zero pause_one)
open GeneralMultibrot.PrimitivePhysicalSegmentDecomposition (lerpParam lerp_zero lerp_one lerp_mem)
namespace GeneralMultibrot.ActualPrimitiveCorrectedMiddleCap
set_option maxHeartbeats 3500000

variable {ι:Type*}(E:ι→ℂ≃ₜℂ)(i j:ι)(l r:J)(hlr:(l:ℝ)<r)
variable (M:C(I₀×I₀,ℂ))(hM:∀z,M z∈ext E)

def extMiddle(z:I₀×J):ext E:=⟨M (z.1,unitAt l r (clos z.2)),hM _⟩
include hM in
theorem extMiddle_cont:Continuous (extMiddle E l r M hM):=by
  apply Continuous.subtype_mk
  have hc:Continuous clos:=continuous_subtype_val.subtype_mk _
  exact M.continuous.comp (continuous_fst.prodMk
    ((unitAt_cont l r).comp (hc.comp continuous_snd)))
lemma extMiddle_left(s:I₀):(extMiddle E l r M hM (s,l):ℂ)=M (s,0):=by
  change M (s,unitAt l r (clos l))=M (s,0);rw [unitAt_l]
include hlr in
lemma extMiddle_right(s:I₀):(extMiddle E l r M hM (s,r):ℂ)=M (s,1):=by
  change M (s,unitAt l r (clos r))=M (s,1);rw [unitAt_r l r hlr]

def cappedM:C(I₀×I₀,ℂ):=⟨cap E (extMiddle E l r M hM) i j l r hlr,
  cap_cont E _ (extMiddle_cont E l r M hM) i j l r hlr⟩

variable (γ:C(I₀,ℂ))(hγ:∀t:I₀,t≠0→t≠1→γ t∈ext E)

lemma opened_cont:Continuous (opened E γ hγ):=by
  apply Continuous.subtype_mk
  exact γ.continuous.comp (continuous_subtype_val.subtype_mk _)

def referenceCap:C(I₀,ℂ):=
  (⟨cap E (fun z:I₀×J=>opened E γ hγ z.2) i j l r hlr,
    cap_cont E _ ((opened_cont E γ hγ).comp continuous_snd) i j l r hlr⟩:C(I₀×I₀,ℂ)).curry 1

theorem actual_cap_in_middle (H:I₀×J→ext E)(s t:I₀)(ht:(l:ℝ)≤t∧(t:ℝ)≤r):
    cap E H i j l r hlr (s,t)=(H (s,clipped l r hlr t):ℂ):=by
  unfold cap
  by_cases he:(t:ℝ)≤l
  · have h':t=clos l:=Subtype.ext (le_antisymm he ht.1)
    subst t
    rw [if_pos (show (clos l:ℝ)≤l from le_rfl),capLeft_cut,
      clipped_clos l r hlr ⟨le_rfl,hlr.le⟩]
  · rw [if_neg he,if_pos ht.2];rfl

theorem reference_middle(t:I₀)(ht:(l:ℝ)≤t∧(t:ℝ)≤r):
    referenceCap E i j l r hlr γ hγ t=γ t:=by
  change cap E (fun z:I₀×J=>opened E γ hγ z.2) i j l r hlr (1,t)=γ t
  rw [actual_cap_in_middle E i j l r hlr _ 1 t ht]
  change γ (clos (clipped l r hlr t))=γ t
  rw [show clos (clipped l r hlr t)=t from Subtype.ext (clipped_eq l r hlr ht)]

variable {s:I₀}
variable (hSlice:∀t:I₀,M (s,t)=γ (lerpParam (clos l) (clos r) (pause t)))

include hSlice in
theorem actual_capped_slice:
    (cappedM E i j l r hlr M hM).curry s=
      (referenceCap E i j l r hlr γ hγ).comp
        (⟨pauseAt l r,pauseAt_cont l r hlr⟩:C(I₀,I₀)):=by
  have hCutL:extMiddle E l r M hM (s,l)=opened E γ hγ l:=by
    apply Subtype.ext
    rw [extMiddle_left,hSlice,pause_zero,lerp_zero] <;> rfl
  have hCutR:extMiddle E l r M hM (s,r)=opened E γ hγ r:=by
    apply Subtype.ext
    rw [extMiddle_right E l r hlr M hM,hSlice,pause_one,lerp_one] <;> rfl
  ext t
  change cap E (extMiddle E l r M hM) i j l r hlr (s,t)=
    referenceCap E i j l r hlr γ hγ (pauseAt l r t)
  by_cases hLt:(t:ℝ)≤l
  · rw [pauseAt_left l r hLt]
    change cap E (extMiddle E l r M hM) i j l r hlr (s,t)=
      cap E (fun z:I₀×J=>opened E γ hγ z.2) i j l r hlr (1,t)
    simp only [cap,if_pos hLt,capLeft,hCutL]
  by_cases hRt:(r:ℝ)<t
  · rw [pauseAt_right l r hlr hRt]
    change cap E (extMiddle E l r M hM) i j l r hlr (s,t)=
      cap E (fun z:I₀×J=>opened E γ hγ z.2) i j l r hlr (1,t)
    simp only [cap,if_neg hLt,if_neg (not_le.2 hRt),capRight,hCutR]
  have ht:(l:ℝ)≤t∧(t:ℝ)≤r:=⟨(not_le.1 hLt).le,not_lt.1 hRt⟩
  have hq:(l:ℝ)≤pauseAt l r t∧(pauseAt l r t:ℝ)≤r:=by
    rw [pauseAt_middle l r hlr ht]
    exact lerp_mem (a:=clos l) (b:=clos r) (show clos l≤clos r from hlr.le) _
  rw [reference_middle E i j l r hlr γ hγ _ hq,
    actual_cap_in_middle E i j l r hlr _ s t ht]
  change M (s,unitAt l r (clos (clipped l r hlr t)))=γ (pauseAt l r t)
  rw [show clos (clipped l r hlr t)=t from Subtype.ext (clipped_eq l r hlr ht),
    hSlice,pauseAt_middle l r hlr ht]

variable (B:ι→ℝ)(hB:∀k,1<B k)(hDis:Pairwise (Disjoint on broad E B))
variable (hML:∀s:I₀,M (s,0)∈broad E B i)(hMR:∀s:I₀,M (s,1)∈broad E B j)

include hB hDis hML hMR in
theorem actual_capped_family_proper(s:I₀):CompactProper E ((cappedM E i j l r hlr M hM).curry s):=by
  have hE:=cap_ends E (extMiddle E l r M hM) i j l r hlr s
  refine ⟨mem_iUnion.2 ⟨i,hE.1⟩,mem_iUnion.2 ⟨j,hE.2⟩,?_⟩
  exact cap_interior E (extMiddle E l r M hM) i j l r hlr B hB hDis
    (fun s=>by rw [extMiddle_left];exact hML s)
    (fun s=>by rw [extMiddle_right E l r hlr M hM];exact hMR s) s

variable (η:C(I₀,ℂ))(hη:∀t:I₀,t≠0→t≠1→η t∈ext E)
variable (hγ0:‖(E i).symm (γ 0)‖=1)(hγ1:‖(E j).symm (γ 1)‖=1)
variable (hη0:‖(E i).symm (η 0)‖=1)(hη1:‖(E j).symm (η 1)‖=1)
variable (hγL:∀t:I₀,(t:ℝ)≤l→γ t∈broad E B i)(hγR:∀t:I₀,(r:ℝ)≤t→γ t∈broad E B j)
variable (hηL:∀t:I₀,(t:ℝ)≤l→η t∈broad E B i)(hηR:∀t:I₀,(r:ℝ)≤t→η t∈broad E B j)
variable (hS0:∀t:I₀,M (0,t)=γ (lerpParam (clos l) (clos r) (pause t)))
variable (hS1:∀t:I₀,M (1,t)=η (lerpParam (clos l) (clos r) (pause t)))

include hlr hM hγ hη hB hDis hML hMR hγ0 hγ1 hη0 hη1 hγL hγR hηL hηR hS0 hS1 in
theorem actual_corrected_compact_class:CompactHom E γ η:=by
  let Q:=cappedM E i j l r hlr M hM
  have hQ(s:I₀):CompactProper E (Q.curry s):=
    actual_capped_family_proper E i j l r hlr M hM B hB hDis hML hMR s
  have hCQ:CompactHom E (Q.curry 0) (Q.curry 1):=(compactHom_iff E).2 ⟨Q,fun _=>rfl,fun _=>rfl,hQ⟩
  obtain ⟨A,hA0,hA1,hAP⟩:=actual_closed_deform E γ i j l r hlr hγ0 hγ1 hγ B hB hDis hγL hγR
  obtain ⟨Z,hZ0,hZ1,hZP⟩:=actual_closed_deform E η i j l r hlr hη0 hη1 hη B hB hDis hηL hηR
  let A':=referenceCap E i j l r hlr γ hγ
  let Z':=referenceCap E i j l r hlr η hη
  have hA:CompactHom E γ A':=(compactHom_iff E).2 ⟨A,hA0,hA1,hAP⟩
  have hZ:CompactHom E η Z':=(compactHom_iff E).2 ⟨Z,hZ0,hZ1,hZP⟩
  have hPA:CompactProper E A':=by
    have hEq:A.curry 1=A':=ContinuousMap.ext hA1
    exact hEq ▸ hAP 1
  have hPZ:CompactProper E Z':=by
    have hEq:Z.curry 1=Z':=ContinuousMap.ext hZ1
    exact hEq ▸ hZP 1
  let f:C(I₀,I₀):=⟨pauseAt l r,pauseAt_cont l r hlr⟩
  have hRA:=actual_compact_reparam E hPA f (pauseAt_zero l r) (pauseAt_one l r hlr) (pauseAt_interior l r hlr)
  have hRZ:=actual_compact_reparam E hPZ f (pauseAt_zero l r) (pauseAt_one l r hlr) (pauseAt_interior l r hlr)
  have h0:Q.curry 0=A'.comp f:=actual_capped_slice E i j l r hlr M hM γ hγ hS0
  have h1:Q.curry 1=Z'.comp f:=actual_capped_slice E i j l r hlr M hM η hη hS1
  have hA':CompactHom E γ (Q.curry 0):=by rw [h0];exact ContinuousMap.HomotopicWith.trans hA hRA
  have hZ':CompactHom E η (Q.curry 1):=by rw [h1];exact ContinuousMap.HomotopicWith.trans hZ hRZ
  exact ContinuousMap.HomotopicWith.trans hA'
    (ContinuousMap.HomotopicWith.trans hCQ (ContinuousMap.HomotopicWith.symm hZ'))
end GeneralMultibrot.ActualPrimitiveCorrectedMiddleCap
#print axioms GeneralMultibrot.ActualPrimitiveCorrectedMiddleCap.actual_corrected_compact_class

/- A continuous reparametrization inserting pauses only at the two
specified interior cut times. It fixes the two open proper ends,
hence preserves actual compact proper class. -/
module
public import GeneralMultibrot.ActualPrimitiveTrackCorrectedMiddle
public import GeneralMultibrot.ActualPrimitiveClosedCompactDeform
public import GeneralMultibrot.PrimitivePhysicalSegmentDecomposition
public import Mathlib.Analysis.Convex.Basic
@[expose] public section
noncomputable section
open Set Topology Function
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.ActualPrimitiveClosedCompactDeform
open GeneralMultibrot.PrimitivePhysicalSegmentDecomposition (lerpParam lerp_zero lerp_one lerp_mem)
open GeneralMultibrot.ActualPrimitiveTrackCorrectedMiddle (pause pause_zero pause_one)
namespace GeneralMultibrot.ActualPrimitiveInteriorPause
set_option maxHeartbeats 1800000

variable (l r:J)(hlr:(l:ℝ)<r)
def unitAt(t:I₀):I₀:=projIcc 0 1 zero_le_one (((t:ℝ)-(l:ℝ))/((r:ℝ)-(l:ℝ)))
lemma unitAt_cont:Continuous (unitAt l r):=continuous_projIcc.comp (by fun_prop)
lemma unitAt_l:unitAt l r (clos l)=0:=by
  unfold unitAt
  rw [show (((clos l:I₀):ℝ)-(l:ℝ))/((r:ℝ)-(l:ℝ))=0 by change ((l:ℝ)-(l:ℝ))/((r:ℝ)-(l:ℝ))=0;simp]
  exact projIcc_of_mem _ (show (0:ℝ)∈Icc 0 1 by simp)
include hlr in
lemma unitAt_r:unitAt l r (clos r)=1:=by
  unfold unitAt
  rw [show (((clos r:I₀):ℝ)-(l:ℝ))/((r:ℝ)-(l:ℝ))=1 from div_self (sub_ne_zero.mpr hlr.ne')]
  exact projIcc_of_mem _ (show (1:ℝ)∈Icc 0 1 by simp)

def pauseAt(t:I₀):I₀:=
  if (t:ℝ)≤l then t else
    if (t:ℝ)≤r then lerpParam (clos l) (clos r) (pause (unitAt l r t)) else t
include hlr in
lemma pauseAt_cont:Continuous (pauseAt l r):=by
  unfold pauseAt
  refine Continuous.if_le continuous_id
    (Continuous.if_le ((lerpParam (clos l) (clos r)).continuous.comp
      (pause.continuous.comp (unitAt_cont l r))) continuous_id
      continuous_subtype_val continuous_const ?_)
    continuous_subtype_val continuous_const ?_
  · intro t ht
    have he:t=clos r:=Subtype.ext ht
    rw [he,unitAt_r l r hlr,pause_one,lerp_one]
  · intro t ht
    have he:t=clos l:=Subtype.ext ht
    rw [he,if_pos (show (clos l:ℝ)≤r from hlr.le),unitAt_l,pause_zero,lerp_zero]

lemma pauseAt_left {t:I₀}(ht:(t:ℝ)≤l):pauseAt l r t=t:=if_pos ht
include hlr in
lemma pauseAt_right {t:I₀}(ht:(r:ℝ)<t):pauseAt l r t=t:=by
  unfold pauseAt
  rw [if_neg (not_le.2 (hlr.trans ht)),if_neg (not_le.2 ht)]
include hlr in
lemma pauseAt_middle {t:I₀}(ht:(l:ℝ)≤t∧(t:ℝ)≤r):
    pauseAt l r t=lerpParam (clos l) (clos r) (pause (unitAt l r t)):=by
  unfold pauseAt
  by_cases he:(t:ℝ)≤l
  · rw [if_pos he]
    have h':t=clos l:=Subtype.ext (le_antisymm he ht.1)
    rw [h',unitAt_l,pause_zero,lerp_zero]
  · rw [if_neg he,if_pos ht.2]

lemma pauseAt_zero:pauseAt l r 0=0:=pauseAt_left l r l.property.1.le
include hlr in
lemma pauseAt_one:pauseAt l r 1=1:=pauseAt_right l r hlr r.property.2
include hlr in
lemma pauseAt_interior(t:I₀)(ht0:t≠0)(ht1:t≠1):
    pauseAt l r t≠0∧pauseAt l r t≠1:=by
  by_cases hL:(t:ℝ)≤l
  · rw [pauseAt_left l r hL];exact ⟨ht0,ht1⟩
  by_cases hR:(r:ℝ)<t
  · rw [pauseAt_right l r hlr hR];exact ⟨ht0,ht1⟩
  rw [pauseAt_middle l r hlr ⟨(not_le.1 hL).le,(not_lt.1 hR)⟩]
  have hm:=lerp_mem (a:=clos l) (b:=clos r) (show clos l≤clos r from hlr.le) (pause (unitAt l r t))
  constructor
  · intro h
    have he:clos l≤(0:I₀):=h ▸ hm.1
    have hle:(l:ℝ)≤0:=he
    exact l.property.1.not_ge hle
  · intro h
    have he:(1:I₀)≤clos r:=h ▸ hm.2
    have hle:(1:ℝ)≤r:=he
    exact r.property.2.not_ge hle

/-- Interior-only pauses preserve the genuine closed proper class. -/
theorem actual_compact_reparam {ι:Type*}(E:ι→ℂ≃ₜℂ){γ:C(I₀,ℂ)}(hγ:CompactProper E γ)
    (f:C(I₀,I₀))(hf0:f 0=0)(hf1:f 1=1)
    (hfInt:∀t:I₀,t≠0→t≠1→f t≠0∧f t≠1):
    CompactHom E γ (γ.comp f):=by
  let T(s t:I₀):I₀:=lerpParam t (f t) s
  have hc:Continuous (fun z:I₀×I₀=>T z.1 z.2):=by
    apply Continuous.subtype_mk
    change Continuous (fun z:I₀×I₀=>(1-(z.1:ℝ))*(z.2:ℝ)+(z.1:ℝ)*(f z.2:ℝ));fun_prop
  let H:C(I₀×I₀,ℂ):=⟨fun z=>γ (T z.1 z.2),γ.continuous.comp hc⟩
  have hT0(s:I₀):T s 0=0:=by apply Subtype.ext;simp [T,hf0,lerpParam]
  have hT1(s:I₀):T s 1=1:=by apply Subtype.ext;simp [T,hf1,lerpParam] <;> ring
  have hTI(s t:I₀)(h0:t≠0)(h1:t≠1):T s t≠0∧T s t≠1:=by
    have ht: (t:ℝ)∈Ioo 0 1:=⟨lt_of_le_of_ne t.property.1
      (fun e=>h0 (Subtype.ext e.symm)),lt_of_le_of_ne t.property.2
      (fun e=>h1 (Subtype.ext e))⟩
    have hm:=hfInt t h0 h1
    have htF:(f t:ℝ)∈Ioo 0 1:=⟨lt_of_le_of_ne (f t).property.1
      (fun e=>hm.1 (Subtype.ext e.symm)),lt_of_le_of_ne (f t).property.2
      (fun e=>hm.2 (Subtype.ext e))⟩
    have hh:((T s t):ℝ)∈Ioo 0 1:=
      (convex_Ioo (0:ℝ) 1) ht htF (sub_nonneg.2 s.property.2) s.property.1 (by ring)
    exact ⟨fun e=>hh.1.ne' (congrArg Subtype.val e),fun e=>hh.2.ne (congrArg Subtype.val e)⟩
  apply (compactHom_iff E).2
  refine ⟨H,?_,?_,?_⟩
  · intro t;change γ (T 0 t)=γ t;rw [show T 0 t=t from lerp_zero _ _]
  · intro t;change γ (T 1 t)=γ (f t);rw [show T 1 t=f t from lerp_one _ _]
  · intro s
    refine ⟨?_,?_,?_⟩
    · change γ (T s 0)∈_;rw [hT0];exact hγ.1
    · change γ (T s 1)∈_;rw [hT1];exact hγ.2.1
    · intro t h0 h1;change γ (T s t)∈_
      exact hγ.2.2 _ (hTI s t h0 h1).1 (hTI s t h0 h1).2
end GeneralMultibrot.ActualPrimitiveInteriorPause
#print axioms GeneralMultibrot.ActualPrimitiveInteriorPause.pauseAt_interior
#print axioms GeneralMultibrot.ActualPrimitiveInteriorPause.actual_compact_reparam

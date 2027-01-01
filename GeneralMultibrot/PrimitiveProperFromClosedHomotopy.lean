/- Relative closed crosscut homotopies yield genuine proper
interior homotopies after a real positive collar push whose
amount tends to zero at the boundary.  Properness follows from an
actual compact-domain restriction, not a presumed endpoint
extension of arbitrary proper homotopies. -/
module
public import GeneralMultibrot.ActualPrimitivePhysicalGapPaths
public import GeneralMultibrot.RouteOrderB
public import GeneralMultibrot.ActualPrimitiveSegmentClassChain
@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped unitInterval
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteArcCount
open GeneralMultibrot.PrimitiveProperHomotopyTails (J)
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses
open GeneralMultibrot.ActualPrimitiveProperClassEquiv
namespace GeneralMultibrot.PrimitiveProperFromClosedHomotopy
set_option maxHeartbeats 1700000
variable {X:Type}[TopologicalSpace X][T2Space X]
variable {W:Set X}

def restrictOpen (H:unitInterval×unitInterval→X)
    (hIn:∀s:unitInterval,∀t:J,H (s,toClosed t)∈W):unitInterval×J→W:=
  fun z=>⟨H (z.1,toClosed z.2),hIn _ _⟩

/-- Compact restriction proves complete properness of an actual
pushed closed homotopy with its two boundary edges outside W. -/
theorem actual_proper_restriction (H:unitInterval×unitInterval→X)(hH:Continuous H)
    (hIn:∀s:unitInterval,∀t:J,H (s,toClosed t)∈W)
    (h0:∀s,H (s,0)∉W)(h1:∀s,H (s,1)∉W):
    IsProperMap (restrictOpen H hIn):=by
  have hPr:IsProperMap H:=isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨hH,hH.isClosedMap,fun x=>(isClosed_singleton.preimage hH).isCompact⟩
  have hMid(z:H⁻¹' W):0<(z.val.2:ℝ)∧(z.val.2:ℝ)<1:=by
    constructor
    · refine lt_of_le_of_ne z.val.2.property.1 ?_
      intro he
      have he0:z.val.2=0:=Subtype.ext he.symm
      have h:=z.property
      change H (z.val.1,z.val.2)∈W at h
      rw [he0] at h
      exact h0 _ h
    · refine lt_of_le_of_ne z.val.2.property.2 ?_
      intro he
      have he1:z.val.2=1:=Subtype.ext he
      have h:=z.property
      change H (z.val.1,z.val.2)∈W at h
      rw [he1] at h
      exact h1 _ h
  let E:unitInterval×J≃ₜ↥(H⁻¹' W):=
    {toFun:=fun z=>⟨(z.1,toClosed z.2),hIn _ _⟩
     invFun:=fun z=>(z.val.1,⟨z.val.2.val,hMid z⟩)
     left_inv:=fun z=>rfl
     right_inv:=fun z=>rfl
     continuous_toFun:=(continuous_fst.prodMk (toClosed_cont.comp continuous_snd)).subtype_mk _
     continuous_invFun:=(continuous_fst.comp continuous_subtype_val).prodMk
       ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)}
  exact (hPr.restrictPreimage W).comp E.isProperMap

variable {V C₀ C₁:Set X}
variable (Push:unitInterval×X→X)(hPush:Continuous Push)
variable (hId:∀x,Push (0,x)=x)
variable (hIn:∀s x,x∈W→Push (s,x)∈W)
variable (hPos:∀s:unitInterval,0<(s:ℝ)→∀x∈V,Push (s,x)∈W)
variable (hC₀:Disjoint C₀ W)(hC₁:Disjoint C₁ W)

/-- The positive push amount is a genuine continuous height
parameter, zero only on the two boundary edges. -/
def depth (t:unitInterval):unitInterval:=⟨min (t:ℝ) (1-(t:ℝ)),le_min t.property.1 (sub_nonneg.2 t.property.2),
  (min_le_left _ _).trans t.property.2⟩
theorem depth_cont:Continuous depth:=by apply Continuous.subtype_mk;fun_prop
@[simp] theorem depth_zero:depth 0=0:=by apply Subtype.ext;simp [depth]
@[simp] theorem depth_one:depth 1=0:=by apply Subtype.ext;simp [depth]
theorem depth_pos (t:J):0<(depth (toClosed t):ℝ):=lt_min t.property.1 (sub_pos.2 t.property.2)

def amount (s t:unitInterval):unitInterval:=
  ⟨(s:ℝ)*(depth t:ℝ),mul_nonneg s.property.1 (depth t).property.1,
    (mul_le_of_le_one_left (depth t).property.1 s.property.2).trans (depth t).property.2⟩
theorem amount_cont:Continuous (fun z:unitInterval×unitInterval=>amount z.1 z.2):=by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp (depth_cont.comp continuous_snd))
@[simp] theorem amount_zero (t:unitInterval):amount 0 t=0:=by apply Subtype.ext;simp [amount]
@[simp] theorem amount_one (t:unitInterval):amount 1 t=depth t:=by apply Subtype.ext;simp [amount]
@[simp] theorem amount_left (s:unitInterval):amount s 0=0:=by apply Subtype.ext;simp [amount]
@[simp] theorem amount_right (s:unitInterval):amount s 1=0:=by apply Subtype.ext;simp [amount]

variable {a b:unitInterval→X}
variable (ha:Continuous a)(hb:Continuous b)
variable (haW:∀t:J,a (toClosed t)∈W)(hbW:∀t:J,b (toClosed t)∈W)

def aPath:J→W:=fun t=>⟨a (toClosed t),haW t⟩
def bPath:J→W:=fun t=>⟨b (toClosed t),hbW t⟩

include hPush hId hIn ha in
/-- Pushing an already genuine interior crosscut changes no proper
homotopy class. At time zero it is the original exact open path,
and positive push is permitted only because the physical interior
is preserved. -/
theorem actual_push_path (h0:a 0∉W)(h1:a 1∉W):
    PHom (aPath haW) (fun t:J=>⟨Push (depth (toClosed t),a (toClosed t)),hIn _ _ (haW t)⟩:J→W):=by
  let H:unitInterval×unitInterval→X:=fun z=>Push (amount z.1 z.2,a z.2)
  have hH:Continuous H:=hPush.comp (amount_cont.prodMk (ha.comp continuous_snd))
  have hInt(s:unitInterval)(t:J):H (s,toClosed t)∈W:=hIn _ _ (haW t)
  have hH0(s:unitInterval):H (s,0)∉W:=by simpa [H,hId] using h0
  have hH1(s:unitInterval):H (s,1)∉W:=by simpa [H,hId] using h1
  refine ⟨restrictOpen H hInt,actual_proper_restriction H hH hInt hH0 hH1,?_,?_⟩
  · intro t;apply Subtype.ext;change H (0,toClosed t)=a (toClosed t);simp [H,hId]
  · intro t;apply Subtype.ext;change H (1,toClosed t)=Push (depth (toClosed t),a (toClosed t));simp [H]

include hPush hId hIn hPos hC₀ hC₁ ha hb in
theorem actual_relative_hom_to_proper [CompactlyCoherentSpace ↥W] (h:Hom V C₀ C₁ a b):
    PHom (aPath haW) (bPath hbW):=by
  obtain ⟨H,hH,hHV,hH0,hH1,hHa,hHb⟩:=h.exists_map
  let T:unitInterval×unitInterval→X:=fun z=>Push (depth z.2,H z)
  have hT:Continuous T:=hPush.comp ((depth_cont.comp continuous_snd).prodMk hH)
  have hTW(s:unitInterval)(t:J):T (s,toClosed t)∈W:=hPos _ (depth_pos t) _ (hHV _)
  have hT0(s:unitInterval):T (s,0)∉W:=by
    change Push (depth 0,H (s,0))∉W
    rw [depth_zero,hId]
    exact fun hw=>disjoint_left.1 hC₀ (hH0 s) hw
  have hT1(s:unitInterval):T (s,1)∉W:=by
    change Push (depth 1,H (s,1))∉W
    rw [depth_one,hId]
    exact fun hw=>disjoint_left.1 hC₁ (hH1 s) hw
  have hA0:a 0∉W:=fun hw=>disjoint_left.1 hC₀ (by rw [←hHa];exact hH0 0) hw
  have hA1:a 1∉W:=fun hw=>disjoint_left.1 hC₁ (by rw [←hHa];exact hH1 0) hw
  have hB0:b 0∉W:=fun hw=>disjoint_left.1 hC₀ (by rw [←hHb];exact hH0 1) hw
  have hB1:b 1∉W:=fun hw=>disjoint_left.1 hC₁ (by rw [←hHb];exact hH1 1) hw
  have hA:=actual_push_path Push hPush hId hIn ha haW hA0 hA1
  have hB:=actual_push_path Push hPush hId hIn hb hbW hB0 hB1
  have hMid:PHom (fun t:J=>⟨Push (depth (toClosed t),a (toClosed t)),hIn _ _ (haW t)⟩:J→W)
      (fun t:J=>⟨Push (depth (toClosed t),b (toClosed t)),hIn _ _ (hbW t)⟩:J→W):=by
    refine ⟨restrictOpen T hTW,actual_proper_restriction T hT hTW hT0 hT1,?_,?_⟩
    · intro t;apply Subtype.ext;change Push (depth (toClosed t),H (0,toClosed t))=_
      rw [hHa]
    · intro t;apply Subtype.ext;change Push (depth (toClosed t),H (1,toClosed t))=_
      rw [hHb]
  exact phom_trans hA (phom_trans hMid (phom_symm hB))

end GeneralMultibrot.PrimitiveProperFromClosedHomotopy

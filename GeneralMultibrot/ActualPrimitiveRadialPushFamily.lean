/- Exact one-parameter true low-strip radial push. All raw interior
points stay in the same physical positive trim, and the actual
two boundary marks move linearly along their original strip ray. -/
module
public import GeneralMultibrot.ActualPrimitiveRadialJointMotion
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex unitInterval
open scoped Classical
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualPrimitiveRadialJointMotion
namespace GeneralMultibrot.ActualPrimitiveRadialPushFamily
set_option maxHeartbeats 4800000
variable {ι:Type}[Fintype ι]{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
variable (H:Sys Y N P h)(L:LowSystem H)
variable (a:ι→ℝ)(ha:∀e,0≤a e∧a e<L.k e/2)
def pushF(s:I)(e:ι)(t:ℝ):ℝ:=radialPush ((1-(s:ℝ))*a e) (L.k e/2) t
def gap(e:ι):ℝ:=a e*(1-a e/(L.k e/2))
include ha in
theorem gap_pos(e:ι)(he:0<a e):0<gap H L a e:=by
  unfold gap
  exact mul_pos he (sub_pos.2 ((div_lt_one (half_pos (L.pos e))).2 (ha e).2))
include ha in
theorem gap_le(e:ι):a e+gap H L a e≤L.k e/2:=by
  let R:=L.k e/2
  have hR:0<R:=half_pos (L.pos e)
  change a e+a e*(1-a e/R)≤R
  apply le_of_mul_le_mul_right _ hR
  calc
    (a e+a e*(1-a e/R))*R = 2*a e*R-a e*((a e/R)*R) := by ring
    _ = 2*a e*R-a e*a e := by rw [div_mul_cancel₀ _ hR.ne']
    _ ≤ R*R := by nlinarith [sq_nonneg (R-a e)]
include ha in
theorem push_nondec(s:I)(e:ι)(t:ℝ):t≤pushF H L a s e t:=by
  unfold pushF radialPush
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (sub_nonneg.2 s.property.2) (ha e).1) (le_max_left _ _))
theorem push_high(s:I)(e:ι)(t:ℝ)(ht:L.k e/2≤t):pushF H L a s e t=t:=
  radialPush_high (half_pos (L.pos e)) ht
theorem push_joint(e:ι):Continuous (fun z:I×ℝ=>pushF H L a z.1 e z.2):=by
  unfold pushF radialPush;fun_prop
include ha in
theorem push_mapsZero(s:I)(e:ι):MapsTo (pushF H L a s e) (Ioo 0 (L.k e)) (Ioo 0 (L.k e)):=by
  intro t ht
  refine ⟨ht.1.trans_le (push_nondec H L a ha s e t),?_⟩
  by_cases hT:L.k e/2≤t
  · rw [push_high H L a s e t hT];exact ht.2
  · have hR:0<L.k e/2:=half_pos (L.pos e)
    have hU:0≤(1-(s:ℝ))*a e:=mul_nonneg (sub_nonneg.2 s.property.2) (ha e).1
    have hUR:(1-(s:ℝ))*a e<L.k e/2:=lt_of_le_of_lt
      (mul_le_of_le_one_left (ha e).1 (by linarith [s.property.1])) (ha e).2
    change radialPush ((1-(s:ℝ))*a e) (L.k e/2) t<L.k e
    rw [radialPush_low hR (le_of_not_ge hT)]
    have hMul:=mul_le_mul_of_nonneg_left (le_of_not_ge hT)
      (div_nonneg (sub_nonneg.2 hUR.le) hR.le)
    rw [div_mul_cancel₀ _ hR.ne'] at hMul
    linarith [L.pos e]
include ha in
theorem push_mapsTrim(s:I)(e:ι):MapsTo (pushF H L a s e) (Ioo (a e) (L.k e)) (Ioo (a e) (L.k e)):=by
  intro t ht
  exact ⟨ht.1.trans_le (push_nondec H L a ha s e t),(push_mapsZero H L a ha s e ⟨(ha e).1.trans_lt ht.1,ht.2⟩).2⟩
include ha in
theorem push_boundary(s:I)(e:ι):pushF H L a s e (a e)=a e+(1-(s:ℝ))*gap H L a e:=by
  unfold pushF radialPush gap
  rw [max_eq_right (div_nonneg (sub_nonneg.2 (ha e).2.le) (half_pos (L.pos e)).le)]
  have hR:0<L.k e/2:=half_pos (L.pos e)
  rw [sub_div,div_self hR.ne']
  ring
theorem push_one(e:ι)(t:ℝ):pushF H L a 1 e t=t:=by simp [pushF,radialPush]
def pushMap(s:I)(x:trimmed H L (fun _=>0)):ℂ:=radialMap H L (fun _=>0) (pushF H L a s) x
include ha in
theorem actual_push_cont(hY:IsOpen Y)(hCompact:∀C:Set ℂ,IsCompact C→C⊆Y→∀i,Cᶜ∈N i):
    Continuous (fun z:I×trimmed H L (fun _=>0)=>pushMap H L a z.1 z.2):=
  actual_radial_joint_cont H L (fun _=>0) (fun _=>0) (pushF H L a) hY hCompact
    (fun _=>le_rfl) (fun _=>le_rfl) (push_joint H L a) (push_mapsZero H L a ha) (push_high H L a)
def forgetTrim(x:trimmed H L a):trimmed H L (fun _=>0):=⟨x,x.property.1,fun e z hz he=>hz.1⟩
include ha in
theorem push_compat_trim(s:I)(x:trimmed H L a):
    pushMap H L a s (forgetTrim H L a x)=radialMap H L a (pushF H L a s) x:=by
  by_cases he:∃e,(x:ℂ)∈P e '' S (L.k e)
  · obtain ⟨e,z,hz,he⟩:=he
    unfold pushMap
    rw [radialMap_eq H L (fun _=>le_rfl) (fun _=>le_rfl) (push_mapsZero H L a ha s) hz he,
      radialMap_eq H L (fun e=>(ha e).1) (fun e=>(ha e).1) (push_mapsTrim H L a ha s) hz he]
  · have he':¬∃e,(forgetTrim H L a x:ℂ)∈P e '' S (L.k e):=he
    simp only [pushMap,radialMap,dif_neg he,dif_neg he']
    rfl
include ha in
theorem push_trim_interior(s:I)(x:trimmed H L a):pushMap H L a s (forgetTrim H L a x)∈trimmed H L a:=by
  rw [push_compat_trim H L a ha s x]
  exact radialMap_mem H L (fun e=>(ha e).1) (fun e=>(ha e).1) (push_mapsTrim H L a ha s) x
include ha in
theorem push_one_id(x:trimmed H L (fun _=>0)):pushMap H L a 1 x=x:=by
  by_cases hx:∃e,(x:ℂ)∈P e '' S (L.k e)
  · obtain ⟨e,z,hz,he⟩:=hx
    unfold pushMap
    rw [radialMap_eq H L (fun _=>le_rfl) (fun _=>le_rfl) (push_mapsZero H L a ha _) hz he,
      radialLift_fixed (push_one H L a e _),he]
  · rw [pushMap,radialMap,dif_neg hx]
end GeneralMultibrot.ActualPrimitiveRadialPushFamily
#print axioms GeneralMultibrot.ActualPrimitiveRadialPushFamily.actual_push_cont
#print axioms GeneralMultibrot.ActualPrimitiveRadialPushFamily.push_trim_interior

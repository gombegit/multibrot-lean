/- Genuine canonical lift of the literal raw middle of an attached
proper path whose physical tails stay in preselected true low
collars. This works for an arbitrary positive contour W; neither
endpoint need lie on a horizontal level in the global AF chart. -/
module
public import GeneralMultibrot.ActualPrimitiveMarkProperPath
public import GeneralMultibrot.ActualPrimitiveAttachedClassRecovery
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.ActualPrimitiveMarkProperPath
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (middleAt)
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery (J)
namespace GeneralMultibrot.ActualPrimitiveAttachedMiddleLift
set_option maxHeartbeats 3800000
variable {ι:Type}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
variable (H:Sys Y N P h)(L:LowSystem H)
variable (a:Arc P h)(A:MarkedPath (Y:=Y) a)
variable (γ:C(unitInterval,ℂ))(hMiddle:∀t:unitInterval,(A.path (middleAt t):ℂ)=γ t)
variable (hLeft:∀t:J,(t:ℝ)≤1/3→(A.path t:ℂ)∈P a.e '' S (L.k a.e))
variable (hRight:∀t:J,2/3≤(t:ℝ)→(A.path t:ℂ)∈P a.f '' S (L.k a.f))
include hLeft in
theorem actual_attached_left_lift:A.lift (middleAt (0:unitInterval))∈S (L.k a.e):=by
  obtain ⟨r,hr,hR⟩:=A.start (L.k a.e) (L.pos a.e)
  let t:=min r (1/3)/2
  have ht:0<t:=half_pos (lt_min hr (by norm_num))
  have htr:t<r:=(half_lt_self (lt_min hr (by norm_num))).trans_le (min_le_left _ _)
  have ht1:t<1/3:=(half_lt_self (lt_min hr (by norm_num))).trans_le (min_le_right _ _)
  let t₀:J:=⟨t,ht,ht1.trans (by norm_num)⟩
  have hseed:A.lift t₀∈S (L.k a.e):=⟨(A.maps t₀).1,hR t₀ htr⟩
  apply actual_low_lift_stays_between H L a.e A.lift A.maps t₀ (middleAt (0:unitInterval)) hseed
  intro v hv
  rw [A.projects]
  exact hLeft v (hv.2.trans (max_le ht1.le (by change (1+0)/3≤1/3;norm_num)))
include hRight in
theorem actual_attached_right_lift:a.T (A.lift (middleAt (1:unitInterval)))∈S (L.k a.f):=by
  obtain ⟨r,hr,hR⟩:=A.finish (L.k a.f) (L.pos a.f)
  let t:=min r (1/3)/2
  have ht:0<t:=half_pos (lt_min hr (by norm_num))
  have htr:t<r:=(half_lt_self (lt_min hr (by norm_num))).trans_le (min_le_left _ _)
  have ht1:t<1/3:=(half_lt_self (lt_min hr (by norm_num))).trans_le (min_le_right _ _)
  let t₁:J:=⟨1-t,by linarith,by linarith⟩
  let u:C(J,ℂ):=⟨a.T∘A.lift,a.L.d.continuousOn.comp_continuous A.lift.continuous A.maps⟩
  have hm(v:J):u v∈S (h a.f):=a.L.m (A.maps v)
  have hseed:u t₁∈S (L.k a.f):=⟨(hm t₁).1,hR t₁ (by change 1-r<1-t;linarith)⟩
  apply actual_low_lift_stays_between H L a.f u hm t₁ (middleAt (1:unitInterval)) hseed
  intro v hv
  change P a.f (a.T (A.lift v))∈P a.f '' S (L.k a.f)
  rw [a.L.c _ (A.maps v),A.projects]
  exact hRight v ((le_min (by change 2/3≤1-t;linarith) (by change 2/3≤(1+1)/3;norm_num)).trans hv.1)
include hLeft hRight hMiddle in
theorem actual_literal_middle_lift:
    ∃u:C(unitInterval,ℂ),(∀t,u t∈S (h a.e))∧(∀t,P a.e (u t)=γ t)∧
      (u 0).im<L.k a.e∧(a.T (u 1)).im<L.k a.f:=by
  let f:unitInterval→J:=middleAt
  have hf:Continuous f:=(show Continuous (fun t:unitInterval=>(1+(t:ℝ))/3) from by fun_prop).subtype_mk _
  let u:=A.lift.comp ⟨f,hf⟩
  refine ⟨u,fun t=>A.maps (f t),fun t=>(A.projects (f t)).trans (hMiddle t),
    (actual_attached_left_lift H L a A hLeft).2,(actual_attached_right_lift H L a A hRight).2⟩
end GeneralMultibrot.ActualPrimitiveAttachedMiddleLift
#print axioms GeneralMultibrot.ActualPrimitiveAttachedMiddleLift.actual_literal_middle_lift

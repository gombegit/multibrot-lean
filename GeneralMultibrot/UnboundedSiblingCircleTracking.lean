/- Canonical labeling and continuous tracking of every fixed point
of the actual q-fold angular lift. Cyclic order and fixed-mark bins
follow from the integer labels, not a separate collision premise. -/
module
public import GeneralMultibrot.UnboundedSiblingCircleTrackingUnique
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedSiblingCircleTracking
open UnboundedSiblingCircleLift UnboundedSiblingCircleExpansion
set_option maxHeartbeats 700000

theorem markLift_strictMono {d q:ℕ} (hd:2≤d) (hq:0<q) (θ:ℝ) (t:Ico (0:ℝ) 1):
    StrictMono (markLift hd hq θ t):=by
  intro l r hlr
  apply (displacement_strictMono hd θ t.2.1 t.2.2 hq).lt_iff_lt.1
  change displacement d q θ t (markLift hd hq θ t l)<displacement d q θ t (markLift hd hq θ t r)
  rw [markLift_eq,markLift_eq]
  exact_mod_cast hlr

theorem markLift_period {d q:ℕ} (hd:2≤d) (hq:0<q) (θ:ℝ) (t:Ico (0:ℝ) 1) (k l:ℤ):
    markLift hd hq θ t (k+((d:ℤ)^q-1)*l)=markLift hd hq θ t k+l:=by
  symm
  apply markLift_unique
  rw [displacement_turn,markLift_eq]
  push_cast
  ring

theorem markLift_forward {d q:ℕ} (hd:2≤d) (hq:0<q) (θ:ℝ) (t:Ico (0:ℝ) 1) (k:ℤ):
    liftReturn d θ t (markLift hd hq θ t k)=markLift hd hq θ t ((d:ℤ)*k):=by
  let L:=liftReturn d θ t
  let x:=markLift hd hq θ t k
  have hX:L^[q] x=x+k:=by
    have hh:=markLift_eq hd hq θ t k
    change L^[q] x-x=k at hh
    linarith
  apply markLift_unique
  change L^[q] (L x)-L x=_
  rw [←iterate_succ_apply,iterate_succ_apply',hX]
  change liftReturn d θ t (x+(k:ℝ))-liftReturn d θ t x=_
  rw [liftReturn_turn]
  push_cast
  ring

theorem markLift_continuous {d q:ℕ} (hd:2≤d) (hq:0<q) (θ:ℝ) (k:ℤ):
    Continuous (fun t:Ico (0:ℝ) 1=>markLift hd hq θ t k):=by
  apply continuous_iff_continuousAt.2
  intro t
  let x:=markLift hd hq θ t k
  have hx:=markLift_eq hd hq θ t k
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hMono:=displacement_strictMono hd θ t.2.1 t.2.2 hq
  have hLo:displacement d q θ t (x-ε)<k:=by
    rw [←hx]
    exact hMono (by linarith)
  have hHi:(k:ℝ)<displacement d q θ t (x+ε):=by
    rw [←hx]
    exact hMono (by linarith)
  have hC(y:ℝ):ContinuousAt (fun u:Ico (0:ℝ) 1=>displacement d q θ u y) t:=
    ContinuousAt.comp (g:=fun p:ℝ×ℝ=>displacement d q θ p.1 p.2)
      (f:=fun u:Ico (0:ℝ) 1=>((u:ℝ),y))
      (displacement_continuousAt (by omega) q θ t.2.1 t.2.2 y)
      (continuous_subtype_val.continuousAt.prodMk continuousAt_const)
  filter_upwards [(hC (x-ε)).tendsto.eventually_lt_const hLo,(hC (x+ε)).tendsto.eventually_const_lt hHi] with u hu hv
  have huMono:=displacement_strictMono hd θ u.2.1 u.2.2 hq
  have hU:=markLift_eq hd hq θ u k
  rw [←hU] at hu hv
  have h1:=huMono.lt_iff_lt.1 hu
  have h2:=huMono.lt_iff_lt.1 hv
  rw [Real.dist_eq,abs_lt]
  change -ε<markLift hd hq θ u k-x ∧ markLift hd hq θ u k-x<ε
  constructor <;> linarith

end GeneralMultibrot.UnboundedSiblingCircleTracking

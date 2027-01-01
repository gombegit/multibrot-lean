/- Canonical labeling and continuous tracking of every fixed point
of the actual q-fold angular lift. Cyclic order and fixed-mark bins
follow from the integer labels, not a separate collision premise. -/
module
public import GeneralMultibrot.UnboundedSiblingCircleTrackingCore
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedSiblingCircleTracking
open UnboundedSiblingCircleLift UnboundedSiblingCircleExpansion
set_option maxHeartbeats 700000

theorem unique_lift_mark {d q:ℕ} (hd:2≤d) (hq:0<q) (θ:ℝ) {t:ℝ}
    (ht:0≤t) (ht1:t<1) (k:ℤ):
    ∃! x:ℝ,displacement d q θ t x=k:=by
  let f:=displacement d q θ t
  have hF:Continuous f:=displacement_x_continuous (by omega) q θ ht ht1
  have hMono:StrictMono f:=displacement_strictMono hd θ ht ht1 hq
  let A:ℝ:=(d:ℝ)^q-1
  have hA:0<A:=sub_pos.2 (one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hq.ne')
  obtain ⟨l,hl⟩:=exists_int_lt (((k:ℝ)-f 0)/A)
  obtain ⟨r,hr⟩:=exists_int_gt (((k:ℝ)-f 0)/A)
  have hlF:f l<k:=by
    have he:=displacement_turn d q θ t 0 l
    have he':f l=f 0+A*l:=by
      simpa [f,A] using he
    rw [he']
    have hh: (l:ℝ)*A<(k:ℝ)-f 0:=(lt_div_iff₀ hA).1 hl
    nlinarith
  have hrF:(k:ℝ)<f r:=by
    have he:=displacement_turn d q θ t 0 r
    have he':f r=f 0+A*r:=by simpa [f,A] using he
    rw [he']
    have hh:(k:ℝ)-f 0<(r:ℝ)*A:=(div_lt_iff₀ hA).1 hr
    nlinarith
  have hLR:(l:ℝ)≤r:=(hMono.lt_iff_lt.1 (hlF.trans hrF)).le
  obtain ⟨x,hx,hxF⟩:=intermediate_value_Icc hLR hF.continuousOn (show (k:ℝ)∈Icc (f l) (f r) from ⟨hlF.le,hrF.le⟩)
  exact ⟨x,hxF,fun y hy=>hMono.injective (hy.trans hxF.symm)⟩

/-- The label is the unique solution of the literal lifting integer
equation. Every parameter in the half-open real radius interval is allowed. -/
def markLift {d q:ℕ} (hd:2≤d) (hq:0<q) (θ:ℝ) (t:Ico (0:ℝ) 1) (k:ℤ):ℝ:=
  Classical.choose (ExistsUnique.exists (unique_lift_mark hd hq θ t.2.1 t.2.2 k))

lemma markLift_eq {d q:ℕ} (hd:2≤d) (hq:0<q) (θ:ℝ) (t:Ico (0:ℝ) 1) (k:ℤ):
    displacement d q θ t (markLift hd hq θ t k)=k:=
  Classical.choose_spec (ExistsUnique.exists (unique_lift_mark hd hq θ t.2.1 t.2.2 k))

lemma markLift_unique {d q:ℕ} (hd:2≤d) (hq:0<q) (θ:ℝ) (t:Ico (0:ℝ) 1) (k:ℤ)
    {x:ℝ} (hx:displacement d q θ t x=k):x=markLift hd hq θ t k:=
  (displacement_strictMono hd θ t.2.1 t.2.2 hq).injective (hx.trans (markLift_eq hd hq θ t k).symm)


end GeneralMultibrot.UnboundedSiblingCircleTracking

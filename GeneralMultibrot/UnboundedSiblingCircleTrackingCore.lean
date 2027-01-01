/- Canonical labeling and continuous tracking of every fixed point
of the actual q-fold angular lift. Cyclic order and fixed-mark bins
follow from the integer labels, not a separate collision premise. -/
module
public import GeneralMultibrot.UnboundedSiblingCircleExpansion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedSiblingCircleTracking
open UnboundedSiblingCircleLift UnboundedSiblingCircleExpansion
set_option maxHeartbeats 700000

def displacement (d q:ℕ) (θ t x:ℝ):ℝ:=(liftReturn d θ t)^[q] x-x

lemma liftIter_turn (d q:ℕ) (θ t x:ℝ) (j:ℤ):
    (liftReturn d θ t)^[q] (x+j)=(liftReturn d θ t)^[q] x+((d:ℤ)^q*j:ℤ) := by
  induction q with
  | zero=>simp
  | succ q ih=>
    rw [iterate_succ_apply',iterate_succ_apply',ih,liftReturn_turn]
    push_cast
    simp only [pow_succ]
    ring

lemma displacement_turn (d q:ℕ) (θ t x:ℝ) (j:ℤ):
    displacement d q θ t (x+j)=displacement d q θ t x+(((d:ℤ)^q-1)*j:ℤ) := by
  unfold displacement
  rw [liftIter_turn]
  push_cast
  ring

lemma liftIter_continuousAt {d:ℕ} (hd:0<d) (q:ℕ) (θ:ℝ) {t:ℝ}
    (ht:0≤t) (ht1:t<1) (x:ℝ):
    ContinuousAt (fun p:ℝ×ℝ=>(liftReturn d θ p.1)^[q] p.2) (t,x):=by
  induction q with
  | zero=>simpa using continuous_snd.continuousAt (x:=(t,x))
  | succ q ih=>
    let J:ℝ×ℝ→ℝ×ℝ:=fun p=>(p.1,(liftReturn d θ p.1)^[q] p.2)
    let G:ℝ×ℝ→ℝ:=fun p=>liftReturn d θ p.1 p.2
    have hT:ContinuousAt J (t,x):=continuous_fst.continuousAt.prodMk ih
    have hL:ContinuousAt G (J (t,x)):=by
      change ContinuousAt G (t,(liftReturn d θ t)^[q] x)
      exact liftReturn_continuousAt hd θ ht ht1 ((liftReturn d θ t)^[q] x)
    have h:ContinuousAt (G ∘ J) (t,x):=hL.comp hT
    have he:(fun p:ℝ×ℝ=>(liftReturn d θ p.1)^[q+1] p.2)=G ∘ J:=by
      funext p
      rw [iterate_succ_apply']
      rfl
    rwa [he]

lemma displacement_continuousAt {d:ℕ} (hd:0<d) (q:ℕ) (θ:ℝ) {t:ℝ}
    (ht:0≤t) (ht1:t<1) (x:ℝ):
    ContinuousAt (fun p:ℝ×ℝ=>displacement d q θ p.1 p.2) (t,x):=
  (liftIter_continuousAt hd q θ ht ht1 x).sub continuous_snd.continuousAt

theorem displacement_x_continuous {d:ℕ} (hd:0<d) (q:ℕ)(θ:ℝ) {t:ℝ}
    (ht:0≤t) (ht1:t<1):Continuous (displacement d q θ t):=by
  apply continuous_iff_continuousAt.2
  intro x
  exact ContinuousAt.comp (g:=fun p:ℝ×ℝ=>displacement d q θ p.1 p.2)
    (f:=fun x:ℝ=>(t,x)) (displacement_continuousAt hd q θ ht ht1 x) (by fun_prop)


end GeneralMultibrot.UnboundedSiblingCircleTracking

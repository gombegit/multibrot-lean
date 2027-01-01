/- The true full middle of a genuine annular end system is
geodesically convex in the universal cover: every lift of every
open half-funnel is a literal hyperbolic half-plane. The middle is
their actual intersection of complementary sides. No arbitrary
geodesic-core hypothesis survives. -/
module
public import GeneralMultibrot.ActualLiftedEndStrip
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal
namespace GeneralMultibrot.ActualCircleEnergySeparation
set_option maxHeartbeats 2500000

def actualPhysicalMiddle {ι:Type}{Y:Set ℂ}(Q:ι→ ℂ→ ℂ)(h:ι→ ℝ):Set ℂ:=
  Y\⋃e,Q e '' S (h e/2)

theorem actual_global_geodesic_middle {ι:Type}{Y:Set ℂ}{P:ℂ→ ℂ}(hP:Univ Y P)
    {N:ι→ Filter ℂ}{Q:ι→ ℂ→ ℂ}{h:ι→ ℝ}(A:∀i,AF Y (N i) (Q i) (h i))
    {a b:ℂ}(ha:‖a‖<1)(hb:‖b‖<1)
    (hA:P a∈actualPhysicalMiddle (Y:=Y) Q h)
    (hB:P b∈actualPhysicalMiddle (Y:=Y) Q h):
    ∀t∈Icc (0:ℝ) 1,P (mob a ((t:ℂ)*mob (-a) b))∈actualPhysicalMiddle (Y:=Y) Q h:=by
  intro t ht
  let z:=mob a ((t:ℂ)*mob (-a) b)
  have hv:=mob_neg_lt ha hb
  have htV:‖(t:ℂ)*mob (-a) b‖<1:=by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hv
  have hz:‖z‖<1:=norm_mob_lt ha htV
  have hzB:z∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 hz
  refine ⟨hP.maps hzB,?_⟩
  intro H
  obtain ⟨i,s,hs,he⟩:=mem_iUnion.1 H
  have hsFull:s∈S (h i):=S_mono (by have:= (A i).h_pos;linarith) hs
  obtain ⟨T,hTz,hTs⟩:=actual_lifted_end_chart hP (A i) hzB hsFull he.symm
  have hA':T.T a∉S (h i/2):=by
    intro H
    apply hA.2
    exact mem_iUnion.2 ⟨i,T.T a,H,T.proj _ (mem_ball_zero_iff.2 ha)⟩
  have hB':T.T b∉S (h i/2):=by
    intro H
    apply hB.2
    exact mem_iUnion.2 ⟨i,T.T b,H,T.proj _ (mem_ball_zero_iff.2 hb)⟩
  exact (actual_lifted_end_upper_side_convex (A i).h_pos T ha hb hA' hB' t ht)
    (hTz.symm ▸ hs)

end GeneralMultibrot.ActualCircleEnergySeparation

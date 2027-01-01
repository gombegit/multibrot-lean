/- Choose the genuine original-domain low strip neighborhoods before
positive source refinement. Finite simultaneous contour selection can
then preserve every actual retained old end in its own low image,
independently of whether its positive top contour is a horizontal level
of that particular original global AF system. -/
module
public import GeneralMultibrot.PrimitiveActualLowSystem
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveActualLowCoverLift
namespace GeneralMultibrot.ActualPrimitiveOriginalLowPreselection
set_option maxHeartbeats 2500000
variable {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
variable (D:PhysicalHoles U K){P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)
variable (E:EndExhaustion (U:=U) (K:=K) P h)
structure LowPlan where
  low:LowSystem H
  small:∀e,low.k e<h e/50
  V:Fin p→Set ℂ
  openV:∀i,IsOpen (V i)
  core:∀i,K i⊆V i
  inside:∀i,V i∩physicalDomain U K⊆P (some i) '' S (low.k (some i))
include D E in
theorem actual_original_low_plan:Nonempty (LowPlan H):=by
  choose k hk hkhalf hkl using fun e=>exists_low_lift (H.af e) D.openDomain
  let b:Option (Fin p)→ℝ:=fun e=>h e/50
  have hb(e:Option (Fin p)):0<b e:=div_pos (H.pos e) (by norm_num)
  let k':Option (Fin p)→ℝ:=fun i=>min (k i) (b i)/2
  have hk' i:0<k' i:=half_pos (lt_min (hk i) (hb i))
  have hk'k i:k' i≤k i:=(half_lt_self (lt_min (hk i) (hb i))).le.trans (min_le_left _ _)
  have hk'h i:k' i≤h i/2:=(hk'k i).trans (hkhalf i)
  let L:LowSystem H:=⟨k',hk',hk'h,fun i=>(hkl i (k' i) (hk' i) (hk'k i)).1,
    fun i=>(hkl i (k' i) (hk' i) (hk'k i)).2,
    actual_compact_individual D H E k' hk' (fun e=>(hk'h e).trans (half_le_self (H.pos e).le))⟩
  have hL(i:Option (Fin p)):L.k i<h i/50:=(half_lt_self (lt_min (hk i) (hb i))).trans_le (min_le_right _ _)
  choose V hVo hKV hV using fun i=>E.inner i (L.k (some i)) (L.pos (some i))
  exact ⟨⟨L,hL,V,hVo,hKV,hV⟩⟩
variable (S₀:LowPlan H)
/-- Once the real positive old contours lie inside the preselected
open source neighborhoods, every actual attached tail staying in
that contour and outside all cores lies below the chosen true 1/50
low width scale. No global AF-level property of the contour. -/
theorem actual_contour_tail_low (W:Fin p→Set ℂ)(hW:∀i,closure (W i)⊆S₀.V i)
    (i:Fin p){z:ℂ}(hz:z∈closure (W i)∩physicalDomain U K):
    z∈P (some i) '' S (S₀.low.k (some i)):=S₀.inside i ⟨hW i hz.1,hz.2⟩
end GeneralMultibrot.ActualPrimitiveOriginalLowPreselection
#print axioms GeneralMultibrot.ActualPrimitiveOriginalLowPreselection.actual_original_low_plan
#print axioms GeneralMultibrot.ActualPrimitiveOriginalLowPreselection.actual_contour_tail_low

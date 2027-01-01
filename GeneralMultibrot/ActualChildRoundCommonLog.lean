/- One genuine logarithm on the child universal disk used for closing
rounds. Its omitted point is chosen from a real compact descendant
of uniformly positive normalized diameter; this gives the required
uniform oscillation bound without selecting a new arbitrary log
branch for each access. -/
module
public import GeneralMultibrot.ActualMarkedLogBound
public import GeneralMultibrot.ActualRingMarkedLog
public import GeneralMultibrot.UnboundedDelaySchottky
public import GeneralMultibrot.ActualNestedOuterLink
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.CanonicalWinding GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedCuspTheory
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2500000

theorem actual_child_round_common_log {q:ℕ}{K:Set ℂ}{Z:Fin q→Set ℂ}
    (A:RingCoordinates (ball (0:ℂ) 1) K)
    (hK:K⊆ball (0:ℂ) 1)(hZ:∀i,Z i⊆K)
    {p:ℂ→ℂ}(hp:Univ (physicalDomain (ball (0:ℂ) 1) Z) p)
    {δ:ℝ}(hδ:0<δ){j:Fin q}(hBig:δ≤Metric.diam (Z j))
    {C:ℝ}(hC:0≤C):
    ∃y∈Z j,∃N:ℂ→ℂ,DifferentiableOn ℂ N (ball 0 1)∧
      (∀u∈ball (0:ℂ) 1,exp (N u)=p u-y)∧
      (∀u,‖u‖<1→dd 0 u≤C→‖N u-N 0‖≤max 0 (2*(Real.log 2+1-Real.log (δ/4))*Real.exp C))∧
      ∀{h:ℝ}{ξ l:ℂ→ℂ}{κ:ℝ→ℂ},
      DifferentiableOn ℂ ξ (S h)→MapsTo ξ (S h) (S A.h)→
      (∀z∈S h,ξ (z+1)=ξ z+1)→OuterAccessLift p A.P A.h κ l→
      ∀z∈S h,N (l (ξ (z+1)))=N (l (ξ z))-2*π*I:=by
  have hρ:0<δ/4:=by positivity
  have hExists:∃y∈Z j,δ/4≤‖p 0-y‖:=by
    by_contra! h
    have hSmall:Metric.diam (Z j)≤δ/2:=Metric.diam_le_of_forall_dist_le (by positivity) (fun x hx y hy=>by
      have H:=dist_triangle x (p 0) y
      rw[dist_comm x (p 0),dist_eq_norm,dist_eq_norm,dist_eq_norm] at H
      rw[dist_eq_norm]
      linarith[h x hx,h y hy])
    linarith[hBig,hSmall,hδ]
  obtain ⟨y,hy,hSep⟩:=hExists
  have hyK:y∈K:=hZ j hy
  have hyD:‖y‖<1:=mem_ball_zero_iff.1 (hK hyK)
  have hNot:∀u∈ball (0:ℂ) 1,p u-y≠0:=by
    intro u hu
    apply sub_ne_zero.2
    intro h
    exact (hp.maps hu).2 (mem_iUnion.2 ⟨j,h.symm ▸ hy⟩)
  obtain ⟨N,hNd,hNe⟩:=UnboundedDelaySchottky.exists_log_ball (show (0:ℝ)<1 by norm_num)
    (hp.diff.sub_const y) hNot
  have hM:∀u,‖u‖<1→dd 0 u≤C→‖N u-N 0‖≤max 0 (2*(Real.log 2+1-Real.log (δ/4))*Real.exp C):=
    fun u hu hD=>(actual_marked_log_bound (hp.maps.mono_right sdiff_subset) hρ hSep hyD hNd hNe hu hD).trans
      (le_max_right _ _)
  obtain ⟨L,hLd,hLe,hLp⟩:=actual_ring_marked_log (show ball (0:ℂ) 1\K⊆Kᶜ from fun _ hz=>hz.2)
    A.exteriorPair A.chart hyK
  refine ⟨y,hy,N,hNd,hNe,hM,?_⟩
  intro h ξ l κ hξd hξm hξp B z hz
  have hz':ξ z+1∈S A.h:=by simpa only[Int.cast_one] using add_mem (hξm hz) (1:ℤ)
  have hNexp:∀w∈S A.h,exp (N (l w))=exp (L w):=by
    intro w hw
    rw[hNe _ (B.maps hw),B.proj _ hw,hLe _ hw]
  have hE:=log_unique (convex_S _).isPreconnected
    (hNd.continuousOn.comp B.holo.continuousOn B.maps) hLd.continuousOn hNexp (hξm hz) hz'
  change N (l (ξ z+1))-N (l (ξ z))=L (ξ z+1)-L (ξ z) at hE
  rw[hLp _ (hξm hz)] at hE
  rw[hξp z hz]
  linear_combination hE

end GeneralMultibrot.ActualNormalizedFilledEnd

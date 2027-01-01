/- The genuine nonrecurrent Yoccoz model: after a depth at which
zero's forward orbit never returns, every arbitrarily deep critical
VALUE puzzle branch is univalent. All component images are literal
physical puzzle components. No degree loss or new n-dependent constants. -/
module
public import GeneralMultibrot.ActualPrimitiveNestCutAvoidance
public import GeneralMultibrot.ActualPrimitiveTableauCensus
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualRelativeFirstKingdom GeneralMultibrot.ActualCommonFirstKingdomItinerary
open GeneralMultibrot.ActualCommonYoccozItinerary GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPrimitiveSmallCap GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualPrimitiveNestCutAvoidance
namespace GeneralMultibrot.ActualNonreturnValueBranches
set_option maxHeartbeats 1600000

def orbitPiece {d:ℕ}(hd:2≤d)(c b:ℂ)(R:ℝ)(n j:ℕ):Set ℂ:=
  connectedComponentIn (puzzleRegion hd c (pulledPhases d n (actualLandedPhases d hd c b)) (R/(d:ℝ)^n))
    (criticalOrbit d c j)

lemma orbitPiece_mem {d:ℕ}(hd:2≤d){c b:ℂ}(hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1)
    {R:ℝ}(hR:0 < R)(n j:ℕ):criticalOrbit d c j∈orbitPiece hd c b R n j:=
  mem_connectedComponentIn (actual_criticalOrbit_avoids_fixed_depth_cut hd hc hb.periodic.2 hR j n)

lemma orbitPiece_open {d:ℕ}(hd:2≤d){c b:ℂ}(hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1)
    {R:ℝ}(hR:0 < R)(n j:ℕ):IsOpen (orbitPiece hd c b R n j):=by
  let Ξ:=pulledPhases d n (actualLandedPhases d hd c b)
  have hF:Ξ.Finite:=pulledPhases_finite hd (actual_fixed_full_portrait_finite hd hc hb)
  have hL:∀u∈Ξ,∃z:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 z):=
    fun u hu=>pulled_initial_portrait_lands hd hc.1 hu
  exact (actual_puzzle_region_open_bounded hd hc.1 hF (fun _ hu=>hu.1) hL (R/(d:ℝ)^n)).1.connectedComponentIn

/-- No positive orbit piece of at least the no-return depth contains
zero. This is an entire actual component exclusion, not just its mark. -/
theorem nonreturn_orbitPiece_excludes_zero {d N:ℕ}(hd:2≤d){c b:ℂ}
    (hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1){R:ℝ}(hR:0 < R)
    (hNo:∀i:ℕ,0 < i → criticalOrbit d c i∉centralPiece hd c b R N)
    {n j:ℕ}(hn:N ≤ n)(hj:0 < j):0∉orbitPiece hd c b R n j:=by
  intro hz
  have hEq:orbitPiece hd c b R n j=centralPiece hd c b R n:=connectedComponentIn_eq hz
  have hIn:criticalOrbit d c j∈centralPiece hd c b R n:=hEq ▸ orbitPiece_mem hd hc hb hR n j
  exact hNo j hj (actual_fixed_central_piece_antitone hd hc.1 hb hR hn hIn)

lemma orbitPiece_step {d:ℕ}(hd:2≤d){c b:ℂ}(hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1)
    {R:ℝ}(hR:0 < R)(n j:ℕ):
    criticalIter d c '' orbitPiece hd c b R (n+1) j=orbitPiece hd c b R n (j+1)∧
    (0∉orbitPiece hd c b R (n+1) j→BijOn (criticalIter d c) (orbitPiece hd c b R (n+1) j)
      (orbitPiece hd c b R n (j+1))):=by
  have hA:=actual_fixed_full_portrait_finite hd hc hb
  have hL:∀u∈actualLandedPhases d hd c b,∃z:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 z):=
    fun u hu=>⟨b,hu.2⟩
  have hx:=actual_criticalOrbit_avoids_fixed_depth_cut hd hc hb.periodic.2 hR j (n+1)
  obtain ⟨hImage,hBij,_⟩:=actual_puzzle_depth_component_step hd hc.1 hA hL hR n hx
  have he:criticalIter d c (criticalOrbit d c j)=criticalOrbit d c (j+1):=(criticalOrbit_succ d c j).symm
  exact ⟨by simpa only [orbitPiece,he] using hImage,by simpa only [orbitPiece,he] using hBij⟩

/-- Every depth-(N+k) critical-value or positive-orbit branch has
exactly one sheet over its actual depth-N target, for any k. -/
theorem actual_nonreturn_value_branch_bijective {d N:ℕ}(hd:2≤d){c b:ℂ}
    (hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1){R:ℝ}(hR:0 < R)
    (hNo:∀i:ℕ,0 < i → criticalOrbit d c i∉centralPiece hd c b R N)(k:ℕ):
    ∀j:ℕ,0 < j → BijOn ((criticalIter d c)^[k]) (orbitPiece hd c b R (N+k) j)
      (orbitPiece hd c b R N (j+k)):=by
  induction k with
  | zero=>intro j hj;simpa only [iterate_zero,Nat.add_zero] using bijOn_id (orbitPiece hd c b R N j)
  | succ k ih=>
    intro j hj
    have hNo0:=nonreturn_orbitPiece_excludes_zero hd hc hb hR hNo (show N ≤ N+k+1 by omega) hj
    have hStep:BijOn (criticalIter d c) (orbitPiece hd c b R (N+k+1) j) (orbitPiece hd c b R (N+k) (j+1)):=
      (orbitPiece_step hd hc hb hR (N+k) j).2 hNo0
    have hNext:=ih (j+1) (by omega)
    have hComp:=hNext.comp hStep
    simpa only [iterate_succ,show N+k.succ=N+k+1 by omega,show j+k.succ=j+1+k by omega] using hComp

/-- Genuine holomorphic inverse branch, without a hypothetical
normalized chart, at every such nonreturn critical-value time. -/
theorem actual_nonreturn_value_branch_inverse {d N:ℕ}(hd:2≤d){c b:ℂ}
    (hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1){R:ℝ}(hR:0 < R)
    (hNo:∀i:ℕ,0 < i → criticalOrbit d c i∉centralPiece hd c b R N)(k:ℕ){j:ℕ}(hj:0 < j):
    ∃G:ℂ→ℂ,DifferentiableOn ℂ G (orbitPiece hd c b R N (j+k))∧
      BijOn G (orbitPiece hd c b R N (j+k)) (orbitPiece hd c b R (N+k) j)∧
      Set.InvOn G ((criticalIter d c)^[k]) (orbitPiece hd c b R (N+k) j) (orbitPiece hd c b R N (j+k)):=by
  classical
  let U:=orbitPiece hd c b R (N+k) j
  let V:=orbitPiece hd c b R N (j+k)
  let F:ℂ→ℂ:=(criticalIter d c)^[k]
  have hB:BijOn F U V:=actual_nonreturn_value_branch_bijective hd hc hb hR hNo k j hj
  let G:=invFunOn F U
  have hU:IsOpen U:=orbitPiece_open hd hc hb hR (N+k) j
  have hFd:DifferentiableOn ℂ F U:=(iterate_holo d c k).differentiableOn
  have hG:DifferentiableOn ℂ G V:=by
    have h:=DifferentiableOn.invFunOn hFd hU hB.injOn
    rwa [hB.image_eq] at h
  exact ⟨G,hG,hB.symm hB.invOn_invFunOn.symm,hB.invOn_invFunOn⟩

end GeneralMultibrot.ActualNonreturnValueBranches

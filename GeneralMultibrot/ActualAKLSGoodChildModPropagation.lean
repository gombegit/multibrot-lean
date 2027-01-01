/- Uniform lower propagation of first-child modulus along every
actual good favorite child. One degree-d comparison suffices,
using the true no-early-self-image result and exact puzzle pullback
of the first child contained in the marked critical image. -/
module
public import GeneralMultibrot.ActualAKLSChildReturnModulus

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualKLBaseLandingExtension GeneralMultibrot.ActualKLRingModuli
open GeneralMultibrot.ActualPhysicalPullbackModulus GeneralMultibrot.ActualKLFiberTelescope
open GeneralMultibrot.ActualAKLSChildReturnModulus GeneralMultibrot.ActualShieldedChildBranch
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.ActualPrimitiveNestCutAvoidance
namespace GeneralMultibrot.ActualAKLSGoodChildModPropagation
set_option maxHeartbeats 5000000

theorem actual_good_child_mod_propagates_with_L {L:ℝ}(hL:0<L)
    (hψ:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L)
    {d n r t s:ℕ}(hd:2≤d)(hr:0 < r)(hrt:r < t)(hs:0 < s)
    {c b:ℂ}(hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1)
    (hDiv:∃u∈actualLandedPhases d hd c b,∃v∈actualLandedPhases d hd c b,u≠v)
    {R:ℝ}(hR:0<R)
    (hShield:Disjoint (closure (centralPiece hd c b R (n+1)))
      (completeRaySet hd c (pulledPhases d n (actualLandedPhases d hd c b))))
    (hRet0:criticalOrbit d c r∈centralPiece hd c b R (n+1))
    (hFirst0:∀i:ℕ,0 < i → i < r → criticalOrbit d c i∉centralPiece hd c b R (n+1))
    (hGood:criticalOrbit d c t∈centralPiece hd c b R (n+1+r))
    (hDiag:∀i:ℕ,0 < i → i < t → criticalOrbit d c i∉centralPiece hd c b R (n+1+t-i))
    (hRet:criticalOrbit d c s∈centralPiece hd c b R (n+1+t))
    (hFirst:∀i:ℕ,0 < i → i < s → criticalOrbit d c i∉centralPiece hd c b R (n+1+t)):
    let Y:=centralPiece hd c b R
    physicalMod (Y (n+1)) (Y (n+1+r))≤
      (16*L^2*(d:ℝ))*physicalMod (Y (n+1+t)) (Y (n+1+t+s)):=by
  let f:=criticalIter d c
  let Y:=centralPiece hd c b R
  let Q:=Y (n+1)
  let P:=Y (n+1+r)
  let Q':=Y (n+1+t)
  let P':=Y (n+1+t+s)
  have anti:=actual_fixed_central_piece_antitone hd hc.1 hb hR
  have ht:0<t:=by omega
  have hHit:criticalOrbit d c t∈Q:=anti (by omega) hGood
  obtain ⟨L0,h0V,h0U,_,_,_,_,_,_⟩:=actual_primitive_central_first_return_branch hd hr hc hb hR hShield hRet0 hFirst0
  have h0U':L0.U=P:=h0U
  have h0V':L0.V=Q:=h0V
  have hPclQ:closure P⊆Q:=by rw [←h0U',←h0V'];exact L0.closureIn
  obtain ⟨LQ,hQV,hQU,_,_,_,_,_,hShield',hQImg,hQProp,hDeg⟩:=
    actual_shielded_central_child_branch hd ht hc hb hR hShield hHit hDiag
  obtain ⟨LP,hPV,hPU,_,_,_,_,_,_⟩:=actual_primitive_central_first_return_branch hd hs hc hb hR
    (n:=n+t) (by simpa [hQU,Nat.add_assoc,Nat.add_comm t 1] using hShield')
    (by simpa [Nat.add_assoc,Nat.add_comm t 1] using hRet)
    (by simpa [Nat.add_assoc,Nat.add_comm t 1] using hFirst)
  have hPV':LP.V=Q':=by simpa [Q',Y,Nat.add_assoc,Nat.add_comm t 1] using hPV
  have hPU':LP.U=P':=by simpa [P',Y,Nat.add_assoc,Nat.add_comm t 1] using hPU
  have hP'clQ':closure P'⊆Q':=by rw [←hPU',←hPV'];exact LP.closureIn
  have hts:t≤s:=by
    by_contra! h
    exact disjoint_left.1 (actual_child_no_early_self_image hd hc hb hR hHit hDiag s hs h)
      (mem_image_of_mem _ (actual_central_piece_base_properties (l:=n+1+t) hd hc hb hR).2.2.2.2) hRet
  have hPre:Y (n+1+r+t)=connectedComponentIn (f^[t]⁻¹'P) 0:=
    (actual_inverse_central_piece_at_depth hd hc hb 0 hGood).symm
  have hP's:P'⊆Y (n+1+r+t):=anti (by omega)
  have hMap:MapsTo (f^[t]) P' P:=by
    intro z hz
    have hz':z∈connectedComponentIn (f^[t]⁻¹'P) 0:=hPre ▸ hP's hz
    exact (connectedComponentIn_subset _ _ : connectedComponentIn (f^[t]⁻¹'P) 0⊆f^[t]⁻¹'P) hz'
  have hMapcl:MapsTo (f^[t]) (closure P') (closure P):=
    (hMap.mono_right subset_closure).closure_left (return_continuous d c t) isClosed_closure
  have hQU':LQ.U=Q':=hQU
  have hQV':LQ.V=Q:=hQV
  have hQF:f^[t] '' Q'=Q:=by rwa [hQU',hQV'] at hQImg
  have hProp(K:Set ℂ)(hK:IsCompact K)(hKQ:K⊆Q):IsCompact (Q'∩f^[t]⁻¹'K):=by
    rw [←hQU'];exact hQProp K hK (hQV'.symm ▸ hKQ)
  have hFib:FiberBound (f^[t]) Q' Q d:=
    (actual_shielded_child_all_fiber_bound hd ht hc hb hR hShield hHit hDiag).2
  have hJ(j:ℕ):TauCeti.IsJordanDomain (Y j):=actual_central_piece_jordan hd hc hb hDiv hR j
  exact actual_physical_pullback_mod_ge_with_L hL hψ (hJ _) (hJ _) (hJ _) (hJ _)
    hP'clQ' hPclQ (iterate_holo d c t) hQF hProp hFib hMapcl

end GeneralMultibrot.ActualAKLSGoodChildModPropagation

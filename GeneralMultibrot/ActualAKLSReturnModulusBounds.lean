/- Genuine all-return modulus control on actual central puzzle
states and any deeper physical cell that contains a marked returning
point and is below its first return component. -/
module
public import GeneralMultibrot.ActualAKLSChildReturnModulus

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualGenericPuzzleJordan
open GeneralMultibrot.ActualAKLSLandingModulus GeneralMultibrot.ActualAKLSChildReturnModulus
open GeneralMultibrot.ActualPhysicalPullbackModulus GeneralMultibrot.ActualKLRingModuli
open GeneralMultibrot.ActualShieldedGPLBranches GeneralMultibrot.ActualKLBaseLandingExtension
namespace GeneralMultibrot.ActualAKLSReturnModulusBounds
set_option maxHeartbeats 5000000

/-- Uniform modulus bound for ALL true first return components to
the given physical central puzzle piece. -/
def AllReturnModGE {d:ℕ}(hd:2≤d)(c b:ℂ)(R:ℝ)(v:ℕ)(δ:ℝ):Prop:=
  ∀(a:ℂ)(s:ℕ),0 < s → a∈centralPiece hd c b R v →
    (criticalIter d c)^[s] a∈centralPiece hd c b R v →
    (∀i:ℕ,0 < i → i < s → (criticalIter d c)^[i] a∉centralPiece hd c b R v) →
    δ≤physicalMod (centralPiece hd c b R v)
      (connectedComponentIn (((criticalIter d c)^[s])⁻¹' centralPiece hd c b R v) a)

theorem actual_all_return_mod_from_parent_with_L {L:ℝ}(hL:0<L)
    (hψ:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L)
    {d n r t:ℕ}(hd:2≤d)(hr:0 < r)(ht:0 < t)
    {c b:ℂ}(hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1)
    (hDiv:∃u∈actualLandedPhases d hd c b,∃v∈actualLandedPhases d hd c b,u≠v)
    {R:ℝ}(hR:0<R)
    (hShield:Disjoint (closure (centralPiece hd c b R (n+1)))
      (completeRaySet hd c (pulledPhases d n (actualLandedPhases d hd c b))))
    (hRet0:criticalOrbit d c r∈centralPiece hd c b R (n+1))
    (hFirst:∀i:ℕ,0 < i → i < r → criticalOrbit d c i∉centralPiece hd c b R (n+1))
    (hRet:criticalOrbit d c t∈centralPiece hd c b R (n+1))
    (hDiag:∀i:ℕ,0 < i → i < t → criticalOrbit d c i∉centralPiece hd c b R (n+1+t-i))
    {δ:ℝ}(hδ:δ≤physicalMod (centralPiece hd c b R (n+1)) (centralPiece hd c b R (n+1+r))):
    AllReturnModGE hd c b R (n+1+t) (δ/((16*L^2)^3*(d:ℝ))):=by
  intro a s hs ha hHit hBefore
  have H:=(actual_akls_child_return_modulus_with_L hL hψ hd hr ht hs hc hb hDiv hR hShield
    hRet0 hFirst hRet hDiag ha hHit hBefore).2.2
  apply (div_le_iff₀ (by positivity)).2
  simpa only [mul_comm] using hδ.trans H

/-- Lower bound on any sufficiently deep actual physical cell
through a returning point. This is the direct inner monotonicity
comparison with that point's true first return component. -/
theorem actual_deeper_return_cell_mod_with_L {L:ℝ}(hL:0<L)
    (hψ:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L)
    {d n m j:ℕ}(hd:2≤d)(hj:0<j)
    {c b a:ℂ}(hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1)
    (hDiv:∃u∈actualLandedPhases d hd c b,∃v∈actualLandedPhases d hd c b,u≠v)
    {R:ℝ}(hR:0<R)
    (hShield:Disjoint (closure (centralPiece hd c b R (n+1)))
      (completeRaySet hd c (pulledPhases d n (actualLandedPhases d hd c b))))
    (ha:a∈centralPiece hd c b R (n+1))
    (hRet:(criticalIter d c)^[j] a∈centralPiece hd c b R (n+1))
    (hm:n+1+j≤m)(hmA:a∈fixedDepthCell hd c b R m a)
    {δ:ℝ}(hδ:AllReturnModGE hd c b R (n+1) δ):
    let V:=centralPiece hd c b R (n+1)
    let D:=fixedDepthCell hd c b R m a
    TauCeti.IsJordanDomain D∧closure D⊆V∧δ≤(16*L^2)*physicalMod V D:=by
  classical
  let f:=criticalIter d c
  let V:=centralPiece hd c b R (n+1)
  let D:=fixedDepthCell hd c b R m a
  have ex:∃s:ℕ,0 < s∧f^[s] a∈V:=⟨j,hj,hRet⟩
  let s:=Nat.find ex
  have hs:0 < s:=(Nat.find_spec ex).1
  have hHit:f^[s] a∈V:=(Nat.find_spec ex).2
  have hsj:s≤j:=Nat.find_min' ex ⟨hj,hRet⟩
  have hBefore(i:ℕ)(hi:0 < i)(his:i<s):f^[i] a∉V:=fun e=>(not_le_of_gt his) (Nat.find_min' ex ⟨hi,e⟩)
  let P:=connectedComponentIn (f^[s] ⁻¹' V) a
  obtain ⟨hVJ,hPJ,hPN,_,_,_,_,_,_,_⟩:=actual_shielded_first_return_branch hd hs hc hb hDiv hR hShield ha hHit hBefore
  have hPE:P=fixedDepthCell hd c b R (n+1+s) a:=actual_inverse_central_piece_at_depth hd hc hb a hHit
  have hDsub:D⊆P:=by rw [hPE];exact fixed_depth_cell_anti hd hc.1 hb hR a (by omega)
  have hDcl:closure D⊆closure P:=closure_mono hDsub
  have hDN:closure D⊆V:=hDcl.trans hPN
  have hDJ:TauCeti.IsJordanDomain D:=actual_puzzle_components_jordan hd hc hb hDiv (by positivity)
    (connectedComponentIn_subset _ _ hmA)
  have H:=actual_physical_inner_mono_relaxed hL hψ hVJ hDJ hPJ hDN hPN hDcl
  exact ⟨hDJ,hDN,(hδ a s hs ha hHit hBefore).trans H⟩

end GeneralMultibrot.ActualAKLSReturnModulusBounds

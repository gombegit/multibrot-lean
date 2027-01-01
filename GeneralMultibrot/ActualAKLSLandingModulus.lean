/- Actual AKLS landing-buffer estimate: the verified univalent
extension of the first landing to the first child provides the
buffer directly. All domains below are true finite puzzle cells.
The modulus constants are the uniform-factor version furnished by
our actual pullback energy proof, not a Covering-law premise. -/
module
public import GeneralMultibrot.ActualPhysicalPullbackModulus
public import GeneralMultibrot.ActualKLBaseLandingExtension

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualPrimitiveSmallCap GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualGenericPuzzleJordan
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualKLBaseLandingExtension GeneralMultibrot.ActualKLRingModuli
open GeneralMultibrot.ActualPhysicalPullbackModulus GeneralMultibrot.ActualKLFiberTelescope
open GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.ActualAKLSLandingModulus
set_option maxHeartbeats 5000000

/-- A physical puzzle cell with the actual fixed full portrait and
actual equipotential, centered at any point that lies in its region. -/
abbrev fixedDepthCell {d:ℕ}(hd:2≤d)(c b:ℂ)(R:ℝ)(l:ℕ)(a:ℂ):Set ℂ:=
  connectedComponentIn (puzzleRegion hd c (pulledPhases d l (actualLandedPhases d hd c b)) (R/(d:ℝ)^l)) a

theorem fixed_depth_cell_anti {d:ℕ}(hd:2≤d){c b:ℂ}(hc:c∈multibrotSet d)
    (hb:ExactPeriodicPoint d c b 1){R:ℝ}(hR:0<R)(a:ℂ):
    Antitone (fun l:ℕ=>fixedDepthCell hd c b R l a):=by
  let B(l:ℕ):=puzzleRegion hd c (pulledPhases d l (actualLandedPhases d hd c b)) (R/(d:ℝ)^l)
  have hFwd:=actual_fixed_portrait_forward hd hc hb.periodic.2
  have hAnti:Antitone B:=antitone_nat_of_succ_le (actual_depth_puzzle_region_nested hd c hFwd hR)
  exact fun _ _ h=>connectedComponentIn_mono a (hAnti h)

theorem actual_inverse_central_cell_jordan {d l m:ℕ}(hd:2≤d)
    {c b a:ℂ}(hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1)
    (hDiv:∃u∈actualLandedPhases d hd c b,∃v∈actualLandedPhases d hd c b,u≠v)
    {R:ℝ}(hR:0<R)(hRet:(criticalIter d c)^[m] a∈centralPiece hd c b R l):
    TauCeti.IsJordanDomain (fixedDepthCell hd c b R (l+m) a)∧
      a∈fixedDepthCell hd c b R (l+m) a:=by
  have hEq:=actual_inverse_central_piece_at_depth hd hc hb a hRet
  have ha: a∈fixedDepthCell hd c b R (l+m) a:=by
    change a∈connectedComponentIn (puzzleRegion hd c
      (pulledPhases d (l+m) (actualLandedPhases d hd c b)) (R/(d:ℝ)^(l+m))) a
    rw [←hEq]
    exact mem_connectedComponentIn hRet
  exact ⟨actual_puzzle_components_jordan hd hc hb hDiv (by positivity)
    (connectedComponentIn_subset _ _ ha),ha⟩

/-- Quantitative genuine landing buffer, allowing the chosen host
to be any shallower physical cell centered at the landing point.
For host depth v+s, require no W-hit at times below s. -/
theorem actual_landing_buffer_mod_lower_with_L {L:ℝ}(hL:0<L)
    (hψ:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L)
    {d v r l m s:ℕ}(hd:2≤d)(hr:0<r)
    {c b a:ℂ}(hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1)
    (hDiv:∃u∈actualLandedPhases d hd c b,∃v∈actualLandedPhases d hd c b,u≠v)
    {R:ℝ}(hR:0<R)
    (hFirst:∀i:ℕ,0 < i → i < r → criticalOrbit d c i∉centralPiece hd c b R v)
    (hNest:closure (centralPiece hd c b R (v+r))⊆centralPiece hd c b R v)
    (hl:v+r≤l)(ha:a∈centralPiece hd c b R v)
    (hHit:(criticalIter d c)^[m] a∈centralPiece hd c b R l)
    (hNo:∀i<s,(criticalIter d c)^[i] a∉centralPiece hd c b R (v+r)):
    let E:=fixedDepthCell hd c b R (v+s) a
    let D':=fixedDepthCell hd c b R (l+m) a
    TauCeti.IsJordanDomain E∧TauCeti.IsJordanDomain D'∧closure D'⊆E∧
      physicalMod (centralPiece hd c b R v) (centralPiece hd c b R (v+r))≤
        (16*L^2)^2*physicalMod E D':=by
  classical
  let f:=criticalIter d c
  let Y:=centralPiece hd c b R
  let V:=Y v
  let W:=Y (v+r)
  let E:=fixedDepthCell hd c b R (v+s) a
  let D':=fixedDepthCell hd c b R (l+m) a
  have anti:=actual_fixed_central_piece_antitone hd hc.1 hb hR
  have hAnti:=fixed_depth_cell_anti hd hc.1 hb hR a
  have ex:∃j:ℕ,f^[j] a∈W:=⟨m,anti hl hHit⟩
  let j:=Nat.find ex
  have hj:f^[j] a∈W:=Nat.find_spec ex
  have hjm:j≤m:=Nat.find_min' ex (anti hl hHit)
  have hsj:s≤j:=by by_contra! h;exact hNo j h hj
  have hjBefore(i:ℕ)(hi:i<j):f^[i] a∉W:=fun h=>(not_le_of_gt hi) (Nat.find_min' ex h)
  let P:=fixedDepthCell hd c b R (v+j) a
  let Q:=fixedDepthCell hd c b R (v+r+j) a
  have hjV:f^[j] a∈V:=anti (by omega) hj
  have hPE:P=connectedComponentIn (f^[j] ⁻¹' V) a:=
    (actual_inverse_central_piece_at_depth hd hc hb a hjV).symm
  have hQE:Q=connectedComponentIn (f^[j] ⁻¹' W) a:=
    (actual_inverse_central_piece_at_depth hd hc hb a hj).symm
  have hPS:=actual_inverse_central_cell_jordan hd hc hb hDiv hR hjV
  have hQS:=actual_inverse_central_cell_jordan hd hc hb hDiv hR hj
  have hDS:=actual_inverse_central_cell_jordan hd hc hb hDiv hR hHit
  have hPJ:TauCeti.IsJordanDomain P:=hPS.1
  have hQJ:TauCeti.IsJordanDomain Q:=hQS.1
  have hDJ:TauCeti.IsJordanDomain D':=hDS.1
  have hPsub:P⊆E:=hAnti (by omega)
  have hDsub:D'⊆Q:=hAnti (by omega)
  have hEJ:TauCeti.IsJordanDomain E:=actual_puzzle_components_jordan hd hc hb hDiv (by positivity)
    (connectedComponentIn_subset _ _ (hPsub hPS.2))
  have hVJ:TauCeti.IsJordanDomain V:=actual_central_piece_jordan hd hc hb hDiv hR v
  have hWJ:TauCeti.IsJordanDomain W:=actual_central_piece_jordan hd hc hb hDiv hR (v+r)
  have hLand:=actual_first_landing_to_child_extends_univalently hd hr hc hb hR hFirst hj hjBefore
  have hBij:BijOn (f^[j]) P V:=hPE.symm ▸ hLand.1
  have hFib:FiberBound (f^[j]) P V 1:=hPE.symm ▸ hLand.2.1
  have hProp(K:Set ℂ)(hK:IsCompact K)(hKV:K⊆V):IsCompact (P∩(f^[j])⁻¹'K):=by
    rw [hPE];exact hLand.2.2 K hK hKV
  have hF:Continuous (f^[j]):=(iterate_holo d c j).continuous
  have hQMap:MapsTo (f^[j]) Q W:=by rw [hQE];exact connectedComponentIn_subset _ _
  have hQclMap:MapsTo (f^[j]) (closure Q) (closure W):=
    (hQMap.mono_right subset_closure).closure_left hF isClosed_closure
  have hQSub:Q⊆P:=by rw [hQE,hPE];exact connectedComponentIn_mono a (preimage_mono (subset_closure.trans hNest))
  have hK:IsCompact (P∩(f^[j])⁻¹'closure W):=hProp _ hWJ.isCompact_closure hNest
  have hQclP:closure Q⊆P:=
    (closure_minimal (subset_inter hQSub (hQMap.mono_right subset_closure)) hK.isClosed).trans inter_subset_left
  have hDcl:closure D'⊆closure Q:=closure_mono hDsub
  have hDclP:closure D'⊆P:=hDcl.trans hQclP
  have hDclE:closure D'⊆E:=hDclP.trans hPsub
  have hCov:=actual_physical_pullback_mod_ge_with_L hL hψ hPJ hQJ hVJ hWJ hQclP hNest
    (iterate_holo d c j) hBij.image_eq hProp hFib hQclMap
  have hIn:=actual_physical_inner_mono_relaxed hL hψ hPJ hDJ hQJ hDclP hQclP hDcl
  have hOut:=physicalMod_outer_mono hPJ hEJ hDJ hDclP hPsub
  refine ⟨hEJ,hDJ,hDclE,?_⟩
  change physicalMod V W≤(16*L^2)^2*physicalMod E D'
  calc
    _≤(16*L^2)*physicalMod P Q:=by simpa using hCov
    _≤(16*L^2)*((16*L^2)*physicalMod P D'):=mul_le_mul_of_nonneg_left hIn (by positivity)
    _=(16*L^2)^2*physicalMod P D':=by ring
    _≤_:=mul_le_mul_of_nonneg_left hOut (sq_nonneg _)

end GeneralMultibrot.ActualAKLSLandingModulus

/- Actual critical-orbit normalization marks for a finite segment
of the genuine favorite nest (AKLS Theorem 3.1). The return
of each next first child is contained in the present first
child by true puzzle pullback and the degree-d child diagonal. -/
module
public import GeneralMultibrot.ActualAKLSPhysicalNestData
public import GeneralMultibrot.ActualAKLSChildReturnModulus
public import GeneralMultibrot.ActualPrimitiveInnerCollarTransport

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualPrimitiveSmallCap GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualAKLSLandingModulus GeneralMultibrot.ActualAKLSChildReturnModulus
open GeneralMultibrot.ActualAKLSPhysicalNestData GeneralMultibrot.ActualKLRingModuli
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualPrimitiveInnerCollarTransport
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualKLBaseLandingExtension
namespace GeneralMultibrot.ActualAKLSFavoriteDiskMarks
set_option maxHeartbeats 4000000

theorem actual_good_child_maps_next_first
    {d n r t s:ℕ}(hd:2 ≤ d)(hr:0 < r)(hrt:r < t)(hs:0 < s)
    {c b:ℂ}(hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1){R:ℝ}(hR:0 < R)
    (hGood:criticalOrbit d c t∈centralPiece hd c b R (n+1+r))
    (hDiag:∀i:ℕ,0 < i→i < t→criticalOrbit d c i∉centralPiece hd c b R (n+1+t-i))
    (hRet:criticalOrbit d c s∈centralPiece hd c b R (n+1+t)):
    MapsTo ((criticalIter d c)^[t]) (centralPiece hd c b R (n+1+t+s))
      (centralPiece hd c b R (n+1+r)):=by
  let Y:=centralPiece hd c b R
  let f:=criticalIter d c
  have anti:=actual_fixed_central_piece_antitone hd hc.1 hb hR
  have hHit:criticalOrbit d c t∈Y (n+1):=anti (by omega) hGood
  have hts:t ≤ s:=by
    by_contra! h
    exact disjoint_left.1 (actual_child_no_early_self_image hd hc hb hR hHit hDiag s hs h)
      (mem_image_of_mem _ (actual_central_piece_base_properties (l:=n+1+t) hd hc hb hR).2.2.2.2) hRet
  have hPre:Y (n+1+r+t)=connectedComponentIn (f^[t]⁻¹'Y (n+1+r)) 0:=
    (actual_inverse_central_piece_at_depth hd hc hb 0 hGood).symm
  intro x hx
  have hDeeper:x∈Y (n+1+r+t):=anti (by omega) hx
  rw [hPre] at hDeeper
  exact connectedComponentIn_subset (f^[t]⁻¹'Y (n+1+r)) 0 hDeeper

/-- Real normalized finite marks, produced backwards from the actual
critical point at the last level. Each mark lies in its own true
first child and maps to the preceding mark by the genuine favorite
return. -/
theorem actual_favorite_finite_mark_chain
    {d:ℕ}(hd:2 ≤ d){c b:ℂ}(hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1)
    {R:ℝ}(hR:0 < R)(F:PhysicalFavoriteNest hd c b R)(N:ℕ):
    let Y:=centralPiece hd c b R
    ∃v:ℕ→ℂ,v N=0 ∧
      (∀i ≤ N,v i∈Y (F.depth i+1+(F.step i).r))∧
      (∀i < N,(criticalIter d c)^[(F.step i).t] (v (i+1))=v i):=by
  let Y:=centralPiece hd c b R
  let f:=criticalIter d c
  let P(i:ℕ):=Y (F.depth i+1+(F.step i).r)
  have hMap(i:ℕ):MapsTo (f^[(F.step i).t]) (P (i+1)) (P i):=by
    let S:=F.step i
    let T:=F.step (i+1)
    have hh:=actual_good_child_maps_next_first hd S.hr S.hrt T.hr hc hb hR
      S.good S.diagonal
      (by simpa only [S.depth,Nat.add_assoc,Nat.add_comm 1 S.t] using T.first)
    have hDep:F.depth (i+1)+1=F.depth i+1+S.t:=by have h:=S.depth;omega
    change MapsTo (f^[S.t]) (Y (F.depth (i+1)+1+T.r)) (Y (F.depth i+1+S.r))
    rw [hDep]
    exact hh
  let w:ℕ→ℂ:=Nat.rec (0:ℂ) (fun k z=>f^[(F.step (N-(k+1))).t] z)
  have hw(k:ℕ)(hk:k ≤ N):w k∈P (N-k):=by
    induction k with
    | zero =>
      simpa [w,P] using (actual_central_piece_base_properties
        (l:=F.depth N+1+(F.step N).r) hd hc hb hR).2.2.2.2
    | succ k ih =>
      have hEq:N-(k+1)+1=N-k:=by omega
      change f^[(F.step (N-(k+1))).t] (w k)∈P (N-(k+1))
      exact hMap _ (hEq.symm ▸ ih (by omega))
  let v:ℕ→ℂ:=fun i=>w (N-i)
  refine ⟨v,by simp [v,w],fun i hi=>?_,fun i hi=>?_⟩
  · have hEq:N-(N-i)=i:=by omega
    simpa only [v,hEq] using hw (N-i) (by omega)
  · have hEq:N-i=N-(i+1)+1:=by omega
    have hEq':N-(N-(i+1)+1)=i:=by omega
    change f^[(F.step i).t] (w (N-(i+1)))=w (N-i)
    rw [hEq]
    change f^[(F.step i).t] (w (N-(i+1)))=
      f^[(F.step (N-(N-(i+1)+1))).t] (w (N-(i+1)))
    rw [hEq']

/-- The true annular lower bound around a marked inner disk forces
a single strict disk-radius cutoff in the actual normalized Riemann
coordinates. No Teichmüller estimate hypothesis is introduced. -/
theorem actual_favorite_disk_coordinate_cutoff {U V:Set ℂ}
    (hU:TauCeti.IsJordanDomain U)(hV:TauCeti.IsJordanDomain V)(hNest:closure V⊆U)
    {a:ℂ}(ha:a∈V)(D:DiskCoordinates U a){δ:ℝ}(hδ:0 < δ)
    (hMod:δ ≤ physicalMod U V):
    ∀z∈closure V,‖D.ψ z‖ ≤ 1-Real.exp (-(2*Real.pi*(δ⁻¹+1)+1)):=by
  let C:=Classical.choice (actual_jordan_ring_coordinates_exists hU hV hNest)
  have hHeight:δ ≤ C.h:=by
    rw [physicalMod_eq hU hV hNest] at hMod
    exact hMod
  exact actual_disk_target_cutoff_from_ring_height hU.isOpen hU.isBounded hV.isCompact_closure
    hV.isConnected.isPreconnected.closure hNest (subset_closure ha) C D hδ hHeight

end GeneralMultibrot.ActualAKLSFavoriteDiskMarks

/-
Actual physical source/target domains and all-fiber restriction
for the forthcoming KL three-domain packing. Every set is the
real critical puzzle piece or exact polynomial inverse image
component. The compact buffer inclusion is from the complete
preceding-cut shield, not assumed local connectivity.
-/
module
public import GeneralMultibrot.ActualKLSelectedReturnDegree
public import GeneralMultibrot.ActualKLStrictBufferPacking

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualKLBaseLandingExtension
open GeneralMultibrot.ActualKLSelectedReturnDegree GeneralMultibrot.ActualKLFiberTelescope
open GeneralMultibrot.ActualPrimitiveSmallCap GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualCommonYoccozItinerary GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualPrimitiveNestCutAvoidance GeneralMultibrot.ActualGenericPuzzleJordan
open GeneralMultibrot.ActualRelativeFirstKingdom GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualKLPackingDomains
set_option maxHeartbeats 6000000

theorem FiberBound.weaken_degree {F:ℂ→ℂ} {U V:Set ℂ} {D E:ℕ}
    (h:FiberBound F U V D) (he:D ≤ E):FiberBound F U V E:=by
  intro w hw
  obtain ⟨e⟩:=h w hw
  let cast:Fin D ↪ Fin E:=⟨fun z=>⟨z.1,z.2.trans_le he⟩,fun x y hh=>Fin.ext (congrArg (fun a:Fin E=>a.1) hh)⟩
  exact ⟨e.trans cast⟩

theorem FiberBound.prefix_of_comp {F G:ℂ→ℂ} {U V:Set ℂ} {D:ℕ}
    (h:FiberBound (G∘F) U V D) (hm:MapsTo (G∘F) U V):
    FiberBound F U (F '' U) D:=by
  intro y hy
  obtain ⟨x,hx,hxy⟩:=hy
  have hw:G y∈V:=by rw [←hxy];exact hm hx
  obtain ⟨e⟩:=h (G y) hw
  let ee:{z:ℂ//z∈U∧F z=y} ↪ {z:ℂ//z∈U∧(G∘F) z=G y}:=
    ⟨fun z=>⟨z.1,z.2.1,congrArg G z.2.2⟩,
      fun a b he=>Subtype.ext (congrArg (fun x:{z:ℂ//z∈U∧(G∘F) z=G y}=>x.1) he)⟩
  exact ⟨ee.trans e⟩

/-- A true shielded arbitrary deeper puzzle component whose
marked anchor belongs to an older central component is
compactly inside that older component. -/
theorem actual_shielded_component_compact_older {d n l:ℕ} (hd:2 ≤ d)
    {c b x:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {R:ℝ} (hR:0 < R) (hl:l ≤ n)
    (hx:x∈centralPiece hd c b R l)
    (hAvoid:Disjoint (closure (connectedComponentIn
      (puzzleRegion hd c (pulledPhases d (n+1) (actualLandedPhases d hd c b)) (R/(d:ℝ)^(n+1))) x))
      (completeRaySet hd c (pulledPhases d n (actualLandedPhases d hd c b)))):
    closure (connectedComponentIn (puzzleRegion hd c (pulledPhases d (n+1)
      (actualLandedPhases d hd c b)) (R/(d:ℝ)^(n+1))) x)⊆centralPiece hd c b R l:=by
  let Θ:=actualLandedPhases d hd c b
  let B(i:ℕ):=puzzleRegion hd c (pulledPhases d i Θ) (R/(d:ℝ)^i)
  let Q:=connectedComponentIn (B (n+1)) x
  let V:=centralPiece hd c b R l
  have hFwd:=actual_fixed_portrait_forward hd hc.1 hb.periodic.2
  have hAnti:Antitone B:=antitone_nat_of_succ_le (actual_depth_puzzle_region_nested hd c hFwd hR)
  have hNest:Q⊆V:=(connectedComponentIn_mono _ (hAnti (by omega:l ≤ n+1))).trans (connectedComponentIn_eq hx).symm.subset
  have hFin:=actual_fixed_full_portrait_finite hd hc hb
  have hLand(u:ℂ)(hu:u∈pulledPhases d l Θ):∃z:ℂ,Tendsto (rayPt (fun w=>globalChi d hd w.1 w.2) c u) (𝓝[>] 0) (𝓝 z):=
    pulled_initial_portrait_lands hd hc.1 hu
  have hBo:IsOpen (B l):=(actual_puzzle_region_open_bounded hd hc.1 (pulledPhases_finite hd hFin)
    (fun _ hu=>hu.1) hLand _).1
  have hCl:closure V⊆V∪(B l)ᶜ:=by simpa only [V,centralPiece,B,compl_compl] using
    (CutTopology.closure_comp hBo.isClosed_compl (0:ℂ))
  have hBelow:closure Q⊆{z:ℂ|greenPotential d c z ≤ R/(d:ℝ)^(n+1)}:=by
    apply closure_minimal
    · intro z hz
      exact (show greenPotential d c z < R/(d:ℝ)^(n+1) from (connectedComponentIn_subset _ _ hz).1).le
    · exact isClosed_le ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const
  have hCap:R/(d:ℝ)^(n+1) < R/(d:ℝ)^l:=
    div_lt_div_of_pos_left hR (by positivity) (pow_lt_pow_right₀ (by exact_mod_cast (show 1 < d by omega)) (by omega))
  have hSub:completeRaySet hd c (pulledPhases d l Θ)⊆completeRaySet hd c (pulledPhases d n Θ):=by
    rintro z ⟨u,hu,hz⟩
    exact ⟨u,pulledPhases_mono_depth d hFwd hl hu,hz⟩
  intro z hz
  rcases hCl (closure_mono hNest hz) with h|h
  · exact h
  · exfalso
    have hRay:z∈completeRaySet hd c (pulledPhases d l Θ):=by
      by_contra! hn
      exact h ⟨(hBelow hz).trans_lt hCap,hn⟩
    exact disjoint_left.1 hAvoid hz (hSub hRay)

/-- A real central puzzle pullback of a real shielded target has
all intermediate physical images Jordan, with actual preceding
cut shield at precisely the residual depth. -/
theorem actual_kl_central_buffer_image_geometry {d e T i:ℕ} (hd:2 ≤ d)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    (hDiv:∃u∈actualLandedPhases d hd c b,∃v∈actualLandedPhases d hd c b,u≠v)
    {R:ℝ} (hR:0 < R) (hi:i ≤ T)
    (hShield:Disjoint (closure (centralPiece hd c b R (e+1)))
      (completeRaySet hd c (pulledPhases d e (actualLandedPhases d hd c b))))
    (hRet:criticalOrbit d c T∈centralPiece hd c b R (e+1)):
    let Q:=(criticalIter d c)^[i] '' centralPiece hd c b R (e+1+T)
    TauCeti.IsJordanDomain Q∧
    Q=connectedComponentIn (puzzleRegion hd c (pulledPhases d (e+(T-i)+1)
      (actualLandedPhases d hd c b)) (R/(d:ℝ)^(e+(T-i)+1))) (criticalOrbit d c i)∧
    Disjoint (closure Q) (completeRaySet hd c (pulledPhases d (e+(T-i)) (actualLandedPhases d hd c b))):=by
  let f:=criticalIter d c
  let Y:=centralPiece hd c b R
  let Q:=f^[i] '' Y (e+1+T)
  have hPhase:Q=connectedComponentIn (f^[T-i] ⁻¹' Y (e+1)) (criticalOrbit d c i):=
    actual_central_prefix_phase_image hd hc hb hR hi hRet
  have hHit:f^[T-i] (criticalOrbit d c i)∈Y (e+1):=by
    change f^[T-i] (f^[i] 0)∈Y (e+1)
    rw [←iterate_add_apply,Nat.sub_add_cancel hi]
    exact hRet
  have hDepth:=actual_inverse_central_piece_at_depth hd hc hb _ hHit
  have hEq:Q=connectedComponentIn (puzzleRegion hd c (pulledPhases d (e+(T-i)+1)
    (actualLandedPhases d hd c b)) (R/(d:ℝ)^(e+(T-i)+1))) (criticalOrbit d c i):=by
    rw [hPhase,hDepth,show e+1+(T-i)=e+(T-i)+1 by omega]
  have hJ:TauCeti.IsJordanDomain Q:=hEq.symm ▸ actual_puzzle_components_jordan hd hc hb hDiv
    (by positivity) (actual_criticalOrbit_avoids_fixed_depth_cut hd hc hb.periodic.2 hR i (e+(T-i)+1))
  have hAvoid:Disjoint (closure Q) (completeRaySet hd c (pulledPhases d (e+(T-i)) (actualLandedPhases d hd c b))):=by
    rw [hPhase]
    exact actual_pullback_closure_avoids_old_cut hd hc.1 _ e (T-i) hShield (criticalOrbit d c i)
  exact ⟨hJ,hEq,hAvoid⟩

end GeneralMultibrot.ActualKLPackingDomains

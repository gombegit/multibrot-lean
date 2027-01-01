/- Actual chosen original annular charts of a compact inverse
component. A single genuine regular marked compact fiber of
cardinality d^s fixes the degree on the entire collar complement.
Actual physical inverse saturation also supplies the local
near-hole complement mapping needed for two-slot wave calibration. -/
module
public import GeneralMultibrot.ActualDLInverseCollars
public import GeneralMultibrot.ActualDLGlobalReturnRingCover
public import GeneralMultibrot.ActualDLReducedFiberExact
public import GeneralMultibrot.ActualFilledCapDegree
@[expose] public section
noncomputable section
open Set Topology Metric Function Complex
open GeneralMultibrot.ActualDLInverseCollars GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualFilledFineCover
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualDLReducedFiberExact GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualDLExactRelativeRingCover
set_option maxHeartbeats 2000000

/-- Exact collar exterior degree from an actual regular compact
fiber. The whole punctured target domain is path connected, and
properness gives literal cardinality invariance. -/
theorem actual_inverse_collar_regular_degree {d t e:ℕ}(hd:2≤d){c:ℂ}
    {K L X Y:Set ℂ}(A:InverseCollar d t c K L X Y)
    {w:ℂ}(hw:w∈L)(hwReg:w∉criticalValueSet d c t)
    (hCard:{z:ℂ|z∈K∧(criticalIter d c)^[t] z=w}.ncard=e):
    ∀v∈A.V\L,{z:ℂ|z∈A.U\K∧(criticalIter d c)^[t] z=v}.ncard=e:=by
  let F:ℂ→ℂ:=(criticalIter d c)^[t]
  let CV:=criticalValueSet d c t
  have hFin:CV.Finite:=(finite_Icc 1 t).image _
  have hVcon:IsPreconnected A.V:=A.simplyV.isPathConnected.isConnected.isPreconnected
  have hPc:IsPreconnected (A.V\CV):=TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank (E:=ℂ)
    (by simp[Complex.rank_real_complex]) A.openV hVcon hFin.isClosed hFin.isDiscrete
  have hwV:w∈A.V\CV:=⟨A.containsL hw,hwReg⟩
  have hPath:IsPathConnected (A.V\CV):=(A.openV.sdiff hFin.isClosed).isConnected_iff_isPathConnected.1 ⟨⟨w,hwV⟩,hPc⟩
  have heq:{z:ℂ|z∈A.U∧F z=w}={z:ℂ|z∈K∧F z=w}:=by
    ext z;constructor
    · rintro ⟨hz,hF⟩
      exact ⟨A.exactK.symm ▸ (show z∈A.U∩F⁻¹'L from ⟨hz,by change F z∈L;rw[hF];exact hw⟩),hF⟩
    · rintro ⟨hz,hF⟩;exact ⟨A.containsK hz,hF⟩
  have hSeed:{z:ℂ|z∈A.U∧F z=w}.ncard=e:=heq.symm ▸ hCard
  have hCounts:=actual_filled_fine_cover_degree hd c (Q:=id) (Q':=id) (G:=F)
    A.openU A.openV hFin.isClosed differentiableOn_id differentiableOn_id (iterate_holo d c t).differentiableOn
    A.maps A.proper (fun _ _=>by simp) (fun _ _=>rfl) (fun _ h=>h.2) hPath hwV hSeed
  intro v hv
  have hV':v∈A.V\CV:=⟨hv.1,A.regularV hv⟩
  have he:{z:ℂ|z∈A.U\K∧F z=v}={z:ℂ|z∈A.U∧F z=v}:=by
    ext z;constructor
    · rintro ⟨hz,hF⟩;exact ⟨hz.1,hF⟩
    · rintro ⟨hz,hF⟩;refine ⟨⟨hz,?_⟩,hF⟩
      intro hn
      have h:(F z)∈L:=(A.exactK ▸ hn).2
      exact hv.2 (hF ▸ h)
  rw[he];exact (hCounts.2.2.2.2 _ hV').2

/-- Exact true full selected ring covering from the chosen inverse
collars and true reduced regular compact fiber. -/
theorem actual_inverse_collar_wave_return {d t e:ℕ}(hd:2≤d){c:ℂ}{K L X Y:Set ℂ}
    (I:InverseCollar d t c K L X Y)(hK:IsCompact K)(hL:IsCompact L)
    (A:RingCoordinates I.U K)(B:RingCoordinates I.V L)(he:0<e)
    {w:ℂ}(hw:w∈L)(hwReg:w∉criticalValueSet d c t)
    (hCard:{z:ℂ|z∈K∧(criticalIter d c)^[t] z=w}.ncard=e):
    Nonempty (ActualWaveReturnCover A B ((criticalIter d c)^[t]) e):=by
  let F:ℂ→ℂ:=(criticalIter d c)^[t]
  have hKT:MapsTo F K L:=fun z hz=>(I.exactK ▸ hz).2
  obtain ⟨M,_,hCov⟩:=I.actual_complement_cover hd hL
  have hReg:∀z∈I.U\K,deriv F z≠0:=by
    intro z hz
    exact iterate_deriv_ne_zero hd c t (I.regularV (M hz))
  exact actual_global_return_ring_cover I.openU hK I.containsK A B
    (return_continuous d c t).continuousOn hKT (iterate_holo d c t).differentiableOn hReg M hCov he
    (actual_inverse_collar_regular_degree hd I hw hwReg hCard)

/-- Entire near-hole obstacle maps into the target tree complement
if it is contained in the true inverse of that target tree.
No global fake degree: this is precisely the local inverse
saturation supplied by the genuine selected collar. -/
theorem actual_inverse_collar_tree_complement {d t:ℕ}{c:ℂ}{K Q U V W E:Set ℂ}
    (I:InverseCollar d t c K Q U V)
    (hWE:W⊆((criticalIter d c)^[t])⁻¹'E):
    ∀z∈W\K,z∈I.U\K→(criticalIter d c)^[t] z∈E\Q:=by
  intro z hz hU
  exact ⟨hWE hz.1,fun hp=>hz.2 (I.exactK.symm ▸ (show z∈I.U∩((criticalIter d c)^[t])⁻¹'Q from ⟨hU.1,hp⟩))⟩

end GeneralMultibrot.ActualDLExactRelativeRingCover

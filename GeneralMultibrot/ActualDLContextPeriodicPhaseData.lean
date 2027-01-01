/-
The chosen positive-residue normalized Context has exact full
physical periodic-phase component geometry at every later
relative return. This furnishes the actual global component and
continuous injection facts for the thin-obstacle transfer
without any assumed local model component lifting.
-/
module
public import GeneralMultibrot.ActualDLContextFiniteConjugacy
public import GeneralMultibrot.ActualDLAllInversePetals
public import GeneralMultibrot.ActualDLPhysicalFatComponents
public import GeneralMultibrot.ActualDLPhysicalFatWindowContacts
public import GeneralMultibrot.ActualLittlePhaseHomeomorph
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLPhysicalFatComponents
open GeneralMultibrot.ActualDLContextFiniteConjugacy GeneralMultibrot.ActualDLAllInversePetals
open GeneralMultibrot.ActualDLPhysicalFatWindowContacts GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualLittlePhaseHomeomorph
namespace GeneralMultibrot.ActualDLContextPeriodicPhaseData
set_option maxHeartbeats 1800000

theorem actual_context_periodic_phase_data {d p q:ℕ}{hd:2≤d}{c a:ℂ}
    (C:Context d p q hd c a):
    IsCompact C.K∧C.K⊆filledJuliaSet d c∧
      MapsTo ((criticalIter d c)^[p]) C.K C.K∧
      (∀z∈C.K,C.H ((criticalIter d c)^[p] z)=criticalIter d a (C.H z))∧
      ∀s:ℕ,∀z∈C.K,C.K=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'C.K) z:=by
  let f:=criticalIter d c
  let F:=f^[p]
  obtain ⟨hKc,hKG⟩:=C.Kgeom
  have hInv:MapsTo F C.K C.K:=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=hz
    refine ⟨F w,littleFill_return_invariant C.P.L hw,?_⟩
    change f^[C.i.val+1] (f^[p] w)=f^[p] (f^[C.i.val+1] w)
    rw[←iterate_add_apply,←iterate_add_apply,Nat.add_comm]
  obtain ⟨W,_,hKW,hCon⟩:=actual_context_finite_conjugacy C 1
  have hConj:∀z∈C.K,C.H (F z)=criticalIter d a (C.H z):=by
    intro z hz
    simpa only[iterate_one] using hCon z (hKW hz) 1 le_rfl
  obtain ⟨_,hPp,_,_⟩:=actual_little_fill_geometry hd C.hp C.P.L C.P.component C.P.bounded C.P.full C.P.skip C.P.zero
  have hRet:=actual_return_image_little_fill hd C.P.L C.P.component C.P.connected C.P.bounded C.P.zero
  refine ⟨hKc,hKG,hInv,hConj,?_⟩
  intro s z hz
  have hEq:f^[C.i.val+1+p*s] ''littleFill C.P.L=C.K:=by
    change f^[C.i.val+1+p*s] ''littleFill C.P.L=f^[C.i.val+1] ''littleFill C.P.L
    rw[iterate_add,image_comp,actual_return_cycle_image C.P.L hRet]
  have hPhase:=actual_periodic_little_phase_iterated_component hd C.hp C.P.L hPp hRet (p*s) (C.i.val+1) z hz
  change C.K=connectedComponentIn ((f^[p*s])⁻¹'C.K) z
  change C.K=connectedComponentIn ((f^[p*s])⁻¹'(f^[C.i.val+1+p*s] ''littleFill C.P.L)) z at hPhase
  rwa[hEq] at hPhase

/-- Pullbacks of true connected compact model material through the
chosen actual full plane homeomorphism are compact and connected,
on exactly the actual old phase. -/
theorem actual_context_pullback_compact_connected {d p q:ℕ}{hd:2≤d}{c a:ℂ}
    (C:Context d p q hd c a){R:Set ℂ}(hRG:R⊆filledJuliaSet d a)(hRc:IsCompact R)(hRp:IsConnected R):
    IsCompact (C.K∩C.H⁻¹'R)∧IsConnected (C.K∩C.H⁻¹'R):=by
  rw[←actual_context_model_subset C hRG]
  exact ⟨hRc.image C.H.symm.continuous,C.H.symm.isConnected_image.mpr hRp⟩

end GeneralMultibrot.ActualDLContextPeriodicPhaseData

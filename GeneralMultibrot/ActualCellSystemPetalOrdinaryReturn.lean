/- Every literal CellSystem petal has a genuine degree-d local
annular return. This nonbreaking adapter retains the already
chosen larger physical reservoir's ordinary coordinates. -/
module
public import GeneralMultibrot.ActualPhaseANestedRefinement
public import GeneralMultibrot.ActualALPeriodicPetalMaps
public import GeneralMultibrot.ActualRelativeChildAllPhasesNoncut
public import GeneralMultibrot.ActualDLGlobalOrdinaryReturn
public import GeneralMultibrot.ActualDLExactRelativeRingCover
public import GeneralMultibrot.ActualDLAllInversePetals
public import GeneralMultibrot.ActualDLSameHoleAmbientTransport
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualALPeriodicPetalMaps GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualDLInverseCollars GeneralMultibrot.ActualDLExactRelativeRingCover
open GeneralMultibrot.ActualDLAllInversePetals GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.ActualRelativeChildAllPhasesNoncut GeneralMultibrot.ActualShortestPortraitSector
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2100000

theorem actual_cellsystem_petal_return_collar {d n:ℕ}(hd:2≤d)(hn:0<n)
    {c:ℂ}(hc:c∈RepellingInfinite d){X W V:Set ℂ}{H:ℝ}
    (L:LittleReturn d c n)(R:ReturnGeom L)(N:CellSystem hd c H L X)
    (i:Fin n)(hW:IsOpen W)(hV:IsOpen V)
    (hWQ:((criticalIter d c)^[i.val+1] '' littleFill L)⊆W)
    (hVQ:((criticalIter d c)^[i.val+1] '' littleFill L)⊆V):
    let Q:=((criticalIter d c)^[i.val+1] '' littleFill L)
    let a:=(criticalIter d c)^[i.val] N.y
    ∃I:InverseCollar d n c Q Q W V,
      IsCompact Q∧IsPreconnected Q∧IsPreconnected Qᶜ∧Q.Nontrivial∧
      a∈Q∧a∉criticalValueSet d c n∧
      {z:ℂ|z∈Q∧(criticalIter d c)^[n] z=a}.ncard=d:=by
  intro Q a
  let f:=criticalIter d c
  have hRet:=actual_return_image_little_fill hd L R.Ueq R.Vconn R.Vbounded R.zero
  obtain ⟨hKc,hKp,hKf,_⟩:=actual_little_fill_geometry hd hn L R.Ueq R.Vbounded R.Vfull R.skip R.zero
  have hMod:Q=f^[(i.val+1)%n] '' littleFill L:=actual_little_phase_image_mod hd L R.Ueq R.Vconn R.Vbounded R.zero _
  obtain ⟨hQc,hQp,hQf,hQn⟩:=hMod ▸ actual_little_petal_all_geometry hd hn (Nat.mod_lt (i.val+1) hn) L R
  have haQ:a∈Q:=by
    have e:(N.marks i).x (N.reserved i)∈range (N.marks i).x:=mem_range_self _
    rw[N.fullFiber i,N.reserve i] at e
    exact e.1
  have hFix:f^[n] a=a:=by
    dsimp[a]
    rw[←iterate_add_apply,Nat.add_comm n,iterate_add_apply,N.returnFix]
  have hPa:=exact_periodic_shift N.per i.val
  have hNo:=critical_orbit_cannot_meet_preperiodic hc (m:=0) hPa.1
    (by simpa [orbitPoint] using hPa.periodic.2)
  have hReg:a∉criticalValueSet d c n:=not_mem_criticalValueSet_iff.2 fun k _ _=>(hNo k).symm
  have hComp:=actual_periodic_little_phase_iterated_component hd hn L hKp hRet n (i.val+1) a haQ
  have hEq:f^[i.val+1+n] ''littleFill L=Q:=by
    rw[iterate_add,image_comp,hRet]
  rw[hEq] at hComp
  obtain ⟨I⟩:=actual_inverse_collar_exists hd c hQc hQp hQf hQn
    (show f^[n] a∈Q from hFix.symm ▸ haQ) hW hV (hComp ▸ hWQ) hVQ
  have hCard:{z:ℂ|z∈Q∧f^[n] z=a}.ncard=d:=by
    rw[←N.fullFiber i,Set.ncard_range_of_injective (N.marks i).injective_x,Nat.card_fin]
  let J:InverseCollar d n c Q Q W V:=Eq.mpr
    (congrArg (fun Z=>InverseCollar d n c Z Q W V) hComp) I
  exact ⟨J,hQc,hQp,hQf,hQn,haQ,hReg,hCard⟩

/-- The return germ on one fixed larger annular coordinate of the
actual petal. It is an honest increasing degree-d lift, not a
postulated boundary power model. -/
theorem actual_cellsystem_petal_ordinary_return {d n:ℕ}(hd:2≤d)(hn:0<n)
    {c:ℂ}(hc:c∈RepellingInfinite d){X W:Set ℂ}{H:ℝ}
    (L:LittleReturn d c n)(R:ReturnGeom L)(N:CellSystem hd c H L X)
    (i:Fin n)(hW:IsOpen W)
    (hWQ:((criticalIter d c)^[i.val+1] '' littleFill L)⊆W)
    (A:RingCoordinates W ((criticalIter d c)^[i.val+1] '' littleFill L)):
    let f:=(criticalIter d c)^[n]
    ∃g:ℝ→ℝ,Continuous g∧StrictMono g∧Surjective g∧
      (∀x,g (x+1)=g x+(d:ℝ))∧
      ∃T:ℂ→ℂ,∀x:ℝ,
        Tendsto T (𝓝[S A.h] (x:ℂ)) (𝓝[S A.h] (g x:ℂ))∧
        (∀ᶠ z in 𝓝[S A.h] (x:ℂ),A.P (T z)=f (A.P z)):=by
  intro f
  obtain ⟨I,hQc,hQp,hQf,hQn,ha,hReg,hCard⟩:=
    actual_cellsystem_petal_return_collar hd hn hc L R N i hW hW hWQ hWQ
  obtain ⟨A₀⟩:=actual_ring_coordinates_exists I.openU I.simplyU I.boundedU hQc hQp hQf hQn I.containsK
  obtain ⟨B₀⟩:=actual_ring_coordinates_exists I.openV I.simplyV I.boundedV hQc hQp hQf hQn I.containsL
  obtain ⟨Ret⟩:=actual_inverse_collar_wave_return hd I hQc hQc A₀ B₀ (by omega:0<d) ha hReg hCard
  obtain ⟨Es⟩:=actual_same_hole_ambient_transport A₀ A I.subU
  obtain ⟨Et⟩:=actual_same_hole_ambient_transport B₀ A I.subV
  obtain ⟨g,hgc,hgm,hgs,hgp,_,T,hG⟩:=actual_global_ordinary_return I.openU I.containsK A₀ A B₀ A Es Et
    Ret.Fm Ret.Fe (by omega:0<d) Ret.νc Ret.νm Ret.νp Ret.νL
  exact ⟨g,hgc,hgm,hgs,hgp,T,hG⟩

end GeneralMultibrot.ActualNormalizedFilledEnd

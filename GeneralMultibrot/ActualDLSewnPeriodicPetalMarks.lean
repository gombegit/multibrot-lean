/- The true periodic petal ordinary return transported into the
actual sewn source cap. The homeomorphic cap chart is conformal
near the petal and generally not identical to the physical
projection away from that compact. Exact fixed-anchor fibre and
all target-tree contacts are retained in the chosen sewn ring. -/
module
public import GeneralMultibrot.ActualDLPeriodicPetalLocalReturn
public import GeneralMultibrot.ActualDLEmbeddedLowGlobalGerm
public import GeneralMultibrot.ActualDLCommonCapMarkFibre
public import GeneralMultibrot.ActualFilledEndDataCore
@[expose] public section
noncomputable section
open Set Topology Filter Function Complex Bornology
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDLPhysicalFatComponents GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualDLInverseCollars GeneralMultibrot.ActualDLExactRelativeRingCover
open GeneralMultibrot.ActualDLPeriodicPetalLocalReturn GeneralMultibrot.ActualDLCommonCapMarkFibre
open GeneralMultibrot.ActualDLEmbeddedEndTransport GeneralMultibrot.ActualDLEmbeddedLowGlobalGerm
open GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
namespace GeneralMultibrot.ActualDLSewnPeriodicPetalMarks
set_option maxHeartbeats 2200000

/-- Actual degree-d low return and complete marked fibre in the
already chosen sewn cap ring around one true periodic petal. -/
theorem actual_sewn_periodic_petal_mark_return {d n:ℕ}{hd:2≤d}{c y:ℂ}{a b:ℝ}
    (hc:c∈multibrotSet d)(P:MarkedReturnData d n c)
    (G:Level (n:=n) hd c y a b (criticalIter d c ''littleFill P.L))
    (hY:(criticalIter d c)^[n] y=y)(hAP:(phaseAngle a)^(d^n)=phaseAngle a)(i:Fin n)
    {Y K T Q:Set ℂ}(hQ:Q=(criticalIter d c)^[i.val+1] ''littleFill P.L)
    (A:FilledEnd Y K)(hT:IsCompact T)(hQT:Q⊆T)(hTK:T⊆K)
    (hN:Q.Nontrivial)(hQG:Q⊆filledJuliaSet d c)(hTG:T⊆filledJuliaSet d c)
    (hTW:T∩G.W i⊆(criticalIter d c)^[i.val] ''(criticalIter d c ''littleFill P.L))
    (C:RingCoordinates A.D (A.H ''Q))(RC:ReflectedOrdinaryEnd C.theta C.P C.h):
    let Fcap:=A.H∘((criticalIter d c)^[n])∘A.H.symm
    ∃g:ℝ→ℝ,∃L:ℂ→ℂ,∃a₀:ℝ,∃l:ℤ,∃p:Fin d→ℂ,
      Continuous g∧StrictMono g∧Surjective g∧(∀x,g (x+1)=g x+(d:ℝ))∧g a₀=a₀+l∧
      (∀x:ℝ,Tendsto L (𝓝[S C.h] (x:ℂ)) (𝓝[S C.h] (g x:ℂ)))∧
      (∀x:ℝ,∀ᶠ z in 𝓝[S C.h] (x:ℂ),C.P (L z)=Fcap (C.P z))∧
      Injective p∧(∀j,‖p j‖=1)∧
      (∀u∈closure (C.theta ''((A.H ''T)\(A.H ''Q))),‖u‖=1→u∈range p)∧
      ∀x:ℝ,RC.axisPhase x∈range p↔∃j:ℤ,g x=a₀+j:=by
  subst Q
  let Q:=(criticalIter d c)^[i.val+1] ''littleFill P.L
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let Fcap:ℂ→ℂ:=A.H∘F∘A.H.symm
  have hQV:Q⊆A.V:=hQT.trans (hTK.trans A.KV)
  obtain ⟨_,hQC,hQcon,hQfull,_,_,_⟩:=actual_periodic_petal_degree_collar P G hY i
    A.Vjordan.isOpen A.Vjordan.isOpen hN hQV hQV
  obtain ⟨P₀⟩:=actual_ring_coordinates_exists A.Vjordan.isOpen A.Vjordan.isSimplyConnected A.Vjordan.isBounded
    hQC hQcon.isPreconnected hQfull hN hQV
  obtain ⟨R₀⟩:=actual_ordinary_reflected_log P₀.exteriorPair (show A.V\Q⊆Qᶜ from fun _ hz=>hz.2) P₀.chart
  obtain ⟨μ,L,a₀,l,p,hμc,hμm,hμs,hμp,hμa,hL,hComm,hpi,hpn,hPC,hFibre⟩:=
    actual_periodic_petal_global_mark_return hc P G hY hAP i A.Vjordan.isOpen hN hQV hQG hTG hTW P₀ R₀
  obtain ⟨J⟩:=actual_embedded_local_end_transport A.Vjordan.isOpen hQV P₀ C A.Hdiff A.H.injective.injOn rfl A.HV
  have hConj:∀z∈A.V\Q,A.H (F z)=Fcap (A.H z):=by intro z _;simp[Fcap]
  obtain ⟨g,hgc,hgm,hgs,hgp,hJ,L',hG⟩:=actual_embedded_low_global_germ hQV P₀ C P₀ C J J A.H.injective.injOn rfl
    (A.H.isOpenMap _ A.Vjordan.isOpen) hConj (by omega:0<d) hμc hμm hμp hL hComm
  obtain ⟨r,hri,hrn,hrF,hRC⟩:=actual_common_cap_complete_mark_fibre P₀ C R₀ RC J hT hQT (hTK.trans A.KV)
    A.H.continuous.continuousOn A.H.injective.injOn rfl rfl p hpn hpi hPC
  have hJp(x:ℝ)(j:ℤ):J.k (x+j)=J.k x+j:=by simpa using actual_real_return_integer_period (D:=1) (by simpa using J.kp) x j
  have hA:g (J.k a₀)=J.k a₀+l:=by rw[hJ,hμa,hJp]
  refine ⟨g,L',J.k a₀,l,r,hgc,hgm,hgs,hgp,hA,fun x=>(hG x).1,fun x=>(hG x).2,hri,hrn,hRC,?_⟩
  intro x
  obtain ⟨u,rfl⟩:=J.ks x
  rw[hrF,hFibre,hJ]
  constructor
  · rintro ⟨j,hj⟩;exact ⟨j,by rw[hj,hJp]⟩
  · rintro ⟨j,hj⟩;exact ⟨j,J.km.injective (hj.trans (hJp a₀ j).symm)⟩

end GeneralMultibrot.ActualDLSewnPeriodicPetalMarks

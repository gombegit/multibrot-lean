/- Genuine sewn standard obstacle registry from an original
physical full inverse petal and the already fixed actual target
wave list, plus endpoint witnesses for the original physical
distinct-sector geometry. No assumed local mark count, return
calibration or endpoint ordinary phase separation. -/
module
public import GeneralMultibrot.ActualDLSewnInverseComponentGerm
public import GeneralMultibrot.ActualDLPrunedSewnRings
public import GeneralMultibrot.ActualDLSewnAttachmentPhase
public import GeneralMultibrot.ActualDLSewnPeriodicTargetWaves
public import GeneralMultibrot.ActualDLSewnFixedTargetObstacle
@[expose] public section
noncomputable section
open Set Function Topology Filter Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLStageGeometry
open GeneralMultibrot.ActualDLPrunedSewnRings GeneralMultibrot.ActualDLSewnInverseComponentGerm
open GeneralMultibrot.ActualDLSewnAttachmentPhase GeneralMultibrot.ActualDLSewnPeriodicTargetWaves
open GeneralMultibrot.ActualDLEmbeddedEndTransport GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualDLSewnObstacleFromPhysical
set_option maxHeartbeats 2300000

/-- A shared genuine target wave list is used by the actual
selected inverse petal. Source local degree is its true physical
regular fibre. All source mark and interval calibration data are
constructed in the arbitrary actual sewn source coordinates. -/
theorem actual_sewn_obstacle_from_physical_inverse {d t:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {Y Y' K L Q Q' W T:Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' L)
    {e Dmax m:ℕ}(he:0<e)(heM:e≤Dmax)(heDy:(e:ℝ)≤2^m)
    (R:MarkedReturn A B ((criticalIter d c)^[t]) e)
    (hQ:IsCompact Q)(hQc:IsConnected Q)(hQf:IsPreconnected Qᶜ)(hQn:Q.Nontrivial)
    (hQ':IsCompact Q')(hQ'c:IsConnected Q')(hQ'f:IsPreconnected Q'ᶜ)(hQ'n:Q'.Nontrivial)
    (hQW:Q⊆W)(hWK:W⊆K)(hQ'T:Q'⊆T)(hTL:T⊆L)
    (hW:IsCompact W)(hWc:IsPreconnected W)(hWG:W⊆filledJuliaSet d c)
    (hT:IsCompact T)(hAtt:Attached hd c Q)
    {x:ℂ}(hx:(criticalIter d c)^[t] x∈Q')(hComp:Q=connectedComponentIn (((criticalIter d c)^[t])⁻¹'Q') x)
    {w:ℂ}(hw:w∈Q')(hwReg:w∉criticalValueSet d c t)
    (hWT:W⊆((criticalIter d c)^[t])⁻¹'T)
    (C:RingCoordinates A.D (A.H ''W))(D₀:RingCoordinates B.D (B.H ''Q'))(D:RingCoordinates B.D (B.H ''T))
    (RC:ReflectedOrdinaryEnd C.theta C.P C.h)(RD₀:ReflectedOrdinaryEnd D₀.theta D₀.P D₀.h)
    (Ret:ActualWaveReturnCover C D R.G e)
    {Ct:Set ℂ}(hCt:Ct.Finite)(hCtn:Ct.Nonempty)(hCtN:∀q∈Ct,‖q‖=1)
    (hTgt:∀q∈closure (D₀.theta ''((B.H ''T)\(B.H ''Q'))),‖q‖=1→q∈Ct){M:ℝ}
    {Jt:ℂ→ℂ}(Jtd:DifferentiableOn ℂ Jt (S D.h))(Jtm:MapsTo Jt (S D.h) (S D₀.h))
    (Jti:InjOn Jt (S D.h))(Jte:∀z∈S D.h,D₀.P (Jt z)=D.P z)
    (Jtp:∀z∈S D.h,Jt (z+1)=Jt z+1)(JtIm:Jt '' S D.h=S D₀.h∩(D₀.P ⁻¹'(B.H ''T))ᶜ)
    {n:ℕ}(s:ℕ→ℝ)(hs:∀i<n,s i<s (i+1))(hsp:s n=s 0+1)
    (hCtCover:∀x:ℝ,RD₀.axisPhase x∈Ct↔∃i:Fin n,∃l:ℤ,x=s i+l)
    (Zt:TargetFreeSideList D₀ D Jt (n:=n) s)
    (hwaves:∀i:Fin n,TargetSideWave D.h (Zt.u i) (Zt.v i) M Dmax m):
    let localDeg:ℕ:={z:ℂ|z∈Q∧(criticalIter d c)^[t] z=w}.ncard
    ∃Z:SewnStandardObstacleData A.D M Dmax m,
      Z.K=A.H ''Q∧Z.T=A.H ''W∧Z.sourceN≤Ct.ncard*localDeg∧Z.D=e∧
      ∃hn:Z.targetN=n,∀i:Fin n,Z.u (Fin.cast hn.symm i)=Zt.u i∧Z.v (Fin.cast hn.symm i)=Zt.v i:=by
  obtain ⟨C₀,⟨R₀⟩⟩:=actual_sewn_ring_coordinates A hQ hQc hQf hQn (hQW.trans hWK)
  obtain ⟨he',X,hX,hKX,hMap,μ,hμc,hμm,hμs,hμp,L',hL⟩:=actual_sewn_inverse_component_global_germ hd A B R
    hQ hQc hQf hQn hQ' hQ'c hQ'f hQ'n (hQW.trans hWK) (hQ'T.trans hTL) hx hComp C₀ D₀ hw hwReg hWT
  have hWCap:A.H ''W⊆A.D:=(image_mono (hWK.trans A.KV)).trans A.HV
  have hTCap:B.H ''T⊆B.D:=(image_mono (hTL.trans B.KV)).trans B.HV
  have hRegions:=actual_sewn_attachment_regions hc A hW hWc hWG hWK hQ hQW hAtt
  exact actual_sewn_obstacle_on_fixed_target_list A.Dopen (hQ.image A.H.continuous) (hQn.nonempty.image _)
    (hW.image A.H.continuous) hWCap (image_mono hQW) B.Dopen (hQ'n.nonempty.image _)
    (hT.image B.H.continuous) hTCap (image_mono hQ'T) C₀ C D₀ D R₀ RC RD₀ hRegions
    he heM heDy Ret hX hKX he' hμc hμm hμs hμp (fun x=>(hL x).1) (fun x=>(hL x).2) hMap
    hCt hCtn hCtN hTgt Jtd Jtm Jti Jte Jtp JtIm s hs hsp hCtCover Zt hwaves

/-- Exact dependent-set transport for arbitrary sewn registry
coordinates. Only the specified compact sets are identified. -/
theorem actual_sewn_distinct_marks_eq_sets {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {Y K Q W Qcap Wcap:Set ℂ}(A:FilledEnd Y K)
    (hQ:IsCompact Q)(hQK:Q⊆K)(hQW:Q⊆W)(hWK:W⊆K)(hWG:W⊆filledJuliaSet d c)
    (hQcap:Qcap=A.H ''Q)(hWcap:Wcap=A.H ''W)
    (C₀:RingCoordinates A.V Q)(C:RingCoordinates A.D Qcap)
    (R₀:ReflectedOrdinaryEnd C₀.theta C₀.P C₀.h)(RC:ReflectedOrdinaryEnd C.theta C.P C.h)
    (J:EndTransport C₀.P C.P A.H C₀.h C.h)
    (D E:LiftedAttachment Wcap Qcap (A.D\Qcap) C.theta C.P C.h RC)
    (R S:RaySector hd c)(hx:R.x∈Q)(hy:S.x∈Q)(hne:R.x≠S.x)
    (hDis:Disjoint Q R.reg)(hClose:closure R.reg∩Q={R.x})
    (hDis':Disjoint Q S.reg)(hClose':closure S.reg∩Q={S.x})
    {z w:ℂ}(hz:z∈W\Q)(hzR:z∈R.reg)(hzD:A.H z∈D.sector.B)
    (hw:w∈W\Q)(hwS:w∈S.reg)(hwE:A.H w∈E.sector.B):
    RC.axisPhase D.mark≠RC.axisPhase E.mark:=by
  subst Qcap
  subst Wcap
  exact actual_distinct_sewn_attachment_phases hc A hQ hQK hQW hWK hWG C₀ C R₀ RC J
    D E R S hx hy hne hDis hClose hDis' hClose' hz hzR hzD hw hwS hwE

/-- Endpoint certificates in ANY sewn registry whose two compact
sets are the actual cap images of the original physical sets.
Distinct actual sector vertices imply the required universal
distinct ordinary phase condition, without identifying the
original and sewn exterior angular coordinates. -/
theorem actual_sewn_obstacle_endpoints_from_physical {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {Y K Q W:Set ℂ}(A:FilledEnd Y K)
    (hQ:IsCompact Q)(hQc:IsConnected Q)(hQf:IsPreconnected Qᶜ)(hQn:Q.Nontrivial)
    (hQW:Q⊆W)(hWK:W⊆K)(hWG:W⊆filledJuliaSet d c)
    {M:ℝ}{Dmax m:ℕ}(Z:SewnStandardObstacleData A.D M Dmax m)
    (hZK:Z.K=A.H ''Q)(hZT:Z.T=A.H ''W)
    (R S:RaySector hd c)(hx:R.x∈Q)(hy:S.x∈Q)(hne:R.x≠S.x)
    (hDis:Disjoint Q R.reg)(hClose:closure R.reg∩Q={R.x})
    (hDis':Disjoint Q S.reg)(hClose':closure S.reg∩Q={S.x})
    {z w:ℂ}(hz:z∈W\Q)(hzR:z∈R.reg)(hw:w∈W\Q)(hwS:w∈S.reg):
    Nonempty (Z.Endpoints (A.H z) (A.H w)):=by
  have hQK:Q⊆K:=hQW.trans hWK
  have hQV:Q⊆A.V:=hQK.trans A.KV
  obtain ⟨C₀⟩:=actual_ring_coordinates_exists A.Vjordan.isOpen A.Vjordan.isSimplyConnected A.Vjordan.isBounded
    hQ hQc.isPreconnected hQf hQn hQV
  obtain ⟨R₀⟩:=actual_ordinary_reflected_log C₀.exteriorPair (show A.V\Q⊆Qᶜ from fun _ hz=>hz.2) C₀.chart
  have hC:Nonempty (EndTransport C₀.P Z.A.P A.H C₀.h Z.A.h):=actual_embedded_local_end_transport A.Vjordan.isOpen
    hQV C₀ Z.A A.Hdiff A.H.injective.injOn hZK.symm A.HV
  obtain ⟨J⟩:=hC
  have hMem(v:ℂ)(hv:v∈W\Q):A.H v∈Z.T\Z.K:=by
    rw[hZT,hZK,←Set.image_sdiff A.H.injective]
    exact mem_image_of_mem _ hv
  refine ⟨⟨hMem z hz,hMem w hw,?_⟩⟩
  intro D E hzD hwE
  exact actual_sewn_distinct_marks_eq_sets hc A hQ hQK hQW hWK hWG hZK hZT C₀ Z.A R₀ Z.RA J
    D E R S hx hy hne hDis hClose hDis' hClose' hz hzR hzD hw hwS hwE

end GeneralMultibrot.ActualDLSewnObstacleFromPhysical

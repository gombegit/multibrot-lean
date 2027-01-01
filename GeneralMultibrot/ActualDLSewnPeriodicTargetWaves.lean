/- The genuine sewn source/target periodic petal wave theorem.
No identification of the filled global projection with a univalent
original-plane map. All local marks, same-side degree, cap inclusion,
physical attachment sectors and twice-return low calibration are
derived from the actual physical petal and actual marked returns. -/
module
public import GeneralMultibrot.ActualDLSewnPeriodicPetalMarks
public import GeneralMultibrot.ActualDLFilledLowReturnComparison
public import GeneralMultibrot.ActualDLHomeomorphicAttachment
public import GeneralMultibrot.ActualDLAttachmentSectorMarks
public import GeneralMultibrot.ActualDLNestedImmersionEnd
public import GeneralMultibrot.ActualDLCompleteFibreWaveLowGerm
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
open GeneralMultibrot.ActualDLSewnPeriodicPetalMarks GeneralMultibrot.ActualDLHomeomorphicAttachment
open GeneralMultibrot.ActualDLFilledLowReturnComparison GeneralMultibrot.ActualDLAttachmentSectorMarks
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualDLInverseFiniteSideMarks
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
namespace GeneralMultibrot.ActualDLSewnPeriodicTargetWaves
set_option maxHeartbeats 3000000

/-- Actual attachment regions in the sewn cap from the physical
ones clipped to the embedded physical Jordan neighborhood. -/
theorem actual_sewn_attachment_regions {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {Y K W T:Set ℂ}(A:FilledEnd Y K)
    (hW:IsCompact W)(hWc:IsPreconnected W)(hWG:W⊆filledJuliaSet d c)(hWK:W⊆K)
    (hT:IsCompact T)(hTW:T⊆W)(hAtt:Attached hd c T):
    ∀z∈(A.H ''W)\(A.H ''T),∃D:PhysicalAttachment (A.H ''W) (A.H ''T) (A.D\(A.H ''T)),z∈D.B:=by
  have hVfull:IsPreconnected A.Vᶜ:=TauCeti.isPreconnected_compl_of_isPreconnected_frontier
    A.Vjordan.isOpen A.Vjordan.isJordanCurve_frontier.isConnected.isPreconnected
  have hWV:W⊆A.V:=hWK.trans A.KV
  have hReg:=actual_all_attachment_regions hc hW hWc hWG hT hTW A.Vjordan.isOpen A.Vjordan.isBounded hVfull hWV hAtt
  intro z hz
  obtain ⟨w,hw,rfl⟩:=hz.1
  have hwT:w∉T:=fun h=>hz.2 (mem_image_of_mem _ h)
  obtain ⟨P,hWP⟩:=hReg w ⟨hw,hwT⟩
  obtain ⟨B,hBP,_⟩:=actual_homeomorphic_attachment P A.H
  have hY:A.H ''(A.V\T)⊆A.D\(A.H ''T):=by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨A.HV (mem_image_of_mem _ hv.1),by rintro ⟨u,hu,he⟩;exact hv.2 (A.H.injective he ▸ hu)⟩
  exact ⟨⟨B.B,B.p,B.openB,B.simplyB,B.boundedB,B.m.trans hY,B.contact,B.approach,B.unique,B.preconnectedApproach,B.components⟩,
    hBP ▸ mem_image_of_mem _ hWP⟩

/-- Every true target side of an old sewn periodic petal has the
actual calibrated width bound, with a single target chart/list.
Whole marked return and pruned cover are actual supplied geometric
maps; they need not agree with local factorization away from petal. -/
theorem actual_sewn_periodic_petal_target_waves {d n:ℕ}{hd:2≤d}{c y:ℂ}{a b:ℝ}
    (hc:c∈multibrotSet d)(P:MarkedReturnData d n c)
    (G:Level (n:=n) hd c y a b (criticalIter d c ''littleFill P.L))
    (hY:(criticalIter d c)^[n] y=y)(hAP:(phaseAngle a)^(d^n)=phaseAngle a)(i:Fin n)
    {Y Y' K L Q T W:Set ℂ}(hQ:Q=(criticalIter d c)^[i.val+1] ''littleFill P.L)
    (A:FilledEnd Y K)(B:FilledEnd Y' L)(I:NestedInclusion A B)
    (hT:IsCompact T)(hW:IsCompact W)(hWc:IsPreconnected W)
    (hQT:Q⊆T)(hTW:T⊆W)(hWK:W⊆K)(hTL:T⊆L)(hTA:Attached hd c T)
    (hN:Q.Nontrivial)(hWG:W⊆filledJuliaSet d c)
    (hStrip:T∩G.W i⊆(criticalIter d c)^[i.val] ''(criticalIter d c ''littleFill P.L))
    (hFW:MapsTo (((criticalIter d c)^[n])^[2]) W T)
    (A₀:RingCoordinates A.D (A.H ''Q))(B₀:RingCoordinates A.D (A.H ''T))(C:RingCoordinates A.D (A.H ''W))
    (D₀:RingCoordinates B.D (B.H ''Q))(D:RingCoordinates B.D (B.H ''T))
    (RA:ReflectedOrdinaryEnd A₀.theta A₀.P A₀.h)(RB:ReflectedOrdinaryEnd B₀.theta B₀.P B₀.h)
    (RC:ReflectedOrdinaryEnd C.theta C.P C.h)(RD₀:ReflectedOrdinaryEnd D₀.theta D₀.P D₀.h)
    {e Dmax m:ℕ}(he:0<e)(hDm:(e:ℝ)≤2^m)(hDmax:e≤Dmax)
    (R:MarkedReturn A B (((criticalIter d c)^[n])^[2]) e)
    (Ret:ActualWaveReturnCover C D R.G e)
    {M:ℝ}(hM:0≤M)(hC:D.h⁻¹≤M):
    ∃r:Fin d→ℂ,Injective r∧(∀j,‖r j‖=1)∧
      (∀q∈closure (D₀.theta ''((B.H ''T)\(B.H ''Q))),‖q‖=1→q∈range r)∧
      ∃(Jt:ℂ→ℂ),DifferentiableOn ℂ Jt (S D.h)∧MapsTo Jt (S D.h) (S D₀.h)∧InjOn Jt (S D.h)∧
      (∀z∈S D.h,D₀.P (Jt z)=D.P z)∧(∀z∈S D.h,Jt (z+1)=Jt z+1)∧
      Jt '' S D.h=S D₀.h∩(D₀.P ⁻¹'(B.H ''T))ᶜ∧
      ∃s:ℕ→ℝ,∃Z:TargetFreeSideList D₀ D Jt (n:=d) s,
        (∀i<d,s i<s (i+1))∧s d=s 0+1∧
        (∀x:ℝ,RD₀.axisPhase x∈range r↔∃i:Fin d,∃l:ℤ,x=s i+l)∧
        ∀i:Fin d,TargetSideWave D.h (Z.u i) (Z.v i) M Dmax m:=by
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let Fcap:ℂ→ℂ:=A.H∘F∘A.H.symm
  let XQ:=A.H ''Q
  let XT:=A.H ''T
  let XW:=A.H ''W
  let ZQ:=B.H ''Q
  let ZT:=B.H ''T
  have hTK:T⊆K:=hTW.trans hWK
  have hQK:Q⊆K:=hQT.trans hTK
  have hQL:Q⊆L:=hQT.trans hTL
  have hQG:Q⊆filledJuliaSet d c:=hQT.trans (hTW.trans hWG)
  have hTG:T⊆filledJuliaSet d c:=hTW.trans hWG
  have hXWU:XW⊆A.D:=(image_mono (hWK.trans A.KV)).trans A.HV
  have hXTU:XT⊆A.D:=(image_mono hTW).trans hXWU
  have hZTV:ZT⊆B.D:=(image_mono (hTL.trans B.KV)).trans B.HV
  have hXQT:XQ⊆XT:=image_mono hQT
  have hXTW:XT⊆XW:=image_mono hTW
  have hZQT:ZQ⊆ZT:=image_mono hQT
  have hXTC:IsCompact XT:=hT.image A.H.continuous
  have hXWC:IsCompact XW:=hW.image A.H.continuous
  have hZTC:IsCompact ZT:=hT.image B.H.continuous
  obtain ⟨μ,L',a₀,l,p,hμc,hμm,hμs,hμp,hμa,hLL,hComm,hpi,hpn,hPC,hFibre⟩:=
    actual_sewn_periodic_petal_mark_return hc P G hY hAP i hQ A hT hQT hTK hN hQG hTG hStrip A₀ RA
  obtain ⟨Ep⟩:=actual_nested_immersion_wave_transport A B I hQL A₀ D₀
  obtain ⟨Et⟩:=actual_nested_immersion_wave_transport A B I hTL B₀ D
  let O:=A.H '' I.O
  have hO:IsOpen O:=A.H.isOpenMap _ I.openO
  have hTO:XT⊆O:=image_mono (hTL.trans I.KO)
  have hIO:InjOn I.G O:=by
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ heq
    rw[I.phys _ hz,I.phys _ hw] at heq
    exact congrArg A.H (B.H.injective heq)
  have hIE:I.G ''XT=ZT:=by
    ext z;constructor
    · rintro ⟨v,⟨w,hw,rfl⟩,rfl⟩
      rw[I.phys _ (I.KO (hTL hw))];exact mem_image_of_mem _ hw
    · rintro ⟨w,hw,rfl⟩;exact ⟨A.H w,mem_image_of_mem _ hw,I.phys _ (I.KO (hTL hw))⟩
  have hIK:I.G ''XQ=ZQ:=by
    ext z;constructor
    · rintro ⟨v,⟨w,hw,rfl⟩,rfl⟩
      rw[I.phys _ (I.KO (hQL hw))];exact mem_image_of_mem _ hw
    · rintro ⟨w,hw,rfl⟩;exact ⟨A.H w,mem_image_of_mem _ hw,I.phys _ (I.KO (hQL hw))⟩
  have hInv:A.D∩I.G⁻¹'ZT⊆XT:=(I.earlier T hTL).le
  have hCap:∀z∈XT\XQ,I.G z∈ZT\ZQ:=by
    intro z hz
    exact ⟨hIE ▸ mem_image_of_mem _ hz.1,(I.earlierMaps Q hQL ⟨hXTU hz.1,hz.2⟩).2⟩
  obtain ⟨r,hri,hrn,hrF,hRC⟩:=actual_common_cap_complete_mark_fibre A₀ D₀ RA RD₀ Ep hXTC hXQT hXTU
    (I.diff.continuousOn.mono hXTU) (hIO.mono hTO) hIE hIK p hpn hpi hPC
  have hFi:∀x:ℝ,RD₀.axisPhase (Ep.k x)∈range r↔∃j:ℤ,μ x=a₀+j:=fun x=>(hrF x).trans (hFibre x)
  have hQV:Q⊆A.V:=hQK.trans A.KV
  obtain ⟨I₀,_,_,_,_,_,_⟩:=actual_periodic_petal_degree_collar P G hY i A.Vjordan.isOpen A.Vjordan.isOpen
    (hQ ▸ hN) (hQ ▸ hQV) (hQ ▸ hQV)
  have hEx:Q=I₀.U∩F⁻¹'Q:=by rw[hQ];exact I₀.exactK
  have hQmap:MapsTo F Q Q:=fun z hz=>(hEx ▸ hz).2
  have hQin:Q⊆I₀.U:=by rw[hQ];exact I₀.containsK
  obtain ⟨X₁,hX₁,hQX₁,_,hX1G,_⟩:=actual_filled_two_return_local_comparison A B I (return_continuous d c n) R hQK hQL hQmap
  let Xphys:=X₁∩(I₀.U∩F⁻¹'I₀.U)
  let X:=A.H ''Xphys
  have hXp:IsOpen Xphys:=hX₁.inter (I₀.openU.inter (I₀.openU.preimage (return_continuous d c n)))
  have hX:IsOpen X:=A.H.isOpenMap _ hXp
  have hQXp:Q⊆Xphys:=fun z hz=>⟨hQX₁ hz,hQin hz,hQin (hQmap hz)⟩
  have hQX:XQ⊆X:=image_mono hQXp
  have hMap:∀z∈XW\XQ,z∈X\XQ→R.G z∈ZT\ZQ:=by
    intro z hz hzX
    obtain ⟨w,hw,rfl⟩:=hz.1
    obtain ⟨v,hv,hve⟩:=hzX.1
    have hwX:w∈Xphys:=A.H.injective hve ▸ hv
    have hwQ:w∉Q:=fun h=>hz.2 (mem_image_of_mem _ h)
    have hOut:F w∉Q:=fun h=>hwQ (hEx.symm ▸ (show w∈I₀.U∩F⁻¹'Q from ⟨hwX.2.1,h⟩))
    have hOut':F (F w)∉Q:=fun h=>hOut (hEx.symm ▸ (show F w∈I₀.U∩F⁻¹'Q from ⟨hwX.2.2,h⟩))
    rw[hX1G _ hwX.1]
    refine ⟨mem_image_of_mem _ (hFW hw),?_⟩
    rintro ⟨u,hu,heq⟩
    apply hOut'
    have hh:u=(F^[2]) w:=B.H.injective heq
    rw[hh] at hu
    simpa only[iterate_succ_apply,iterate_one,iterate_zero,id_eq,Nat.reduceAdd] using hu
  have hLow:=actual_filled_two_return_low_comparison A B I (return_continuous d c n) R hQK hQL hQmap A₀
  have hRegions:=actual_sewn_attachment_regions hc A hW hWc hWG hWK hT hTW hTA
  have hXQn:XQ.Nonempty:=hN.nonempty.image _
  have hZQn:ZQ.Nonempty:=hN.nonempty.image _
  obtain ⟨Jt,Jtd,Jtm,Jti,Jte,Jtp,JtIm⟩:=actual_nested_ring_inclusion_lift hZQT hZQn D₀ D
  have hRfinite:(range r).Finite:=finite_range _
  have hRn:(range r).Nonempty:=⟨r ⟨0,by omega⟩,mem_range_self _⟩
  obtain ⟨N,hNcard,hNp,s,hs,hsp,hCtCover⟩:=actual_sort_axis_mark_cover RD₀ hRfinite hRn
    (fun z hz=>by obtain ⟨j,hj⟩:=hz;rw[←hj];exact hrn j)
  have hNCard:(range r).ncard=d:=by rw[Set.ncard_range_of_injective hri,Nat.card_fin]
  rw[hNCard] at hNcard
  subst N
  obtain ⟨Z⟩:=actual_target_free_side_list B.Dopen hZTC hZTV hZQT D₀ D RD₀ Jtd Jti Jte Jtp JtIm s hs hsp hCtCover hRC
  have hBounds:=actual_target_wave_family_from_complete_fibre_low_germ A.Dopen A.Dbounded.isCompact_closure
    hXQn hXTC hXWC hXWU hXQT hXTW B.Dopen hZTC hZTV hZQT A₀ B₀ C D₀ D RA RB RC RD₀ Ep Et
    hCap I.diff I.regular hO I.AO hIO hTO hIE hInv hRegions Jtd Jtm Jti Jte Jtp JtIm hd he hDm hDmax Ret
    hX hQX hμc hμm hμs hμp hμa hLL hComm hLow hMap hs hsp hCtCover hRC hFi Z hM hC
  exact ⟨r,hri,hrn,hRC,Jt,Jtd,Jtm,Jti,Jte,Jtp,JtIm,s,Z,hs,hsp,hCtCover,hBounds⟩

end GeneralMultibrot.ActualDLSewnPeriodicTargetWaves

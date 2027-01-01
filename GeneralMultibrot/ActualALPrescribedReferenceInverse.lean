/- Prescribed actual gate transfer: use one literal physical
reference inverse in its specified periodic host. Pull the
avoiding geometric vertical back through the SAME actual
analytic marked sheet of that reference. The same fine
side and true occupied-ray fan lemma force its new endpoint
into the same periodic coarse hole. Both physical cap
endpoints and the true fine→coarse reference are retained.
Recovered source pending fresh kernel validation. -/
module
public import GeneralMultibrot.ActualALPrescribedPairInverseCompletion
public import GeneralMultibrot.ActualALStagePairedCoarse
public import GeneralMultibrot.ActualALPeriodicEndpointSlide

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualALStageFineSetup GeneralMultibrot.ActualALStageRegistry
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualALPeriodicEndCase
open GeneralMultibrot.ActualALPeriodicEndpointSlide
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualConsecutivePaddedMarks
open GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
open GeneralMultibrot.CanonicalActualALCoverPinning (MarkedCoverIso)
open GeneralMultibrot.CanonicalActualPaddedSideMarks (paddedHi paddedLo)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4600000

theorem actual_AL_prescribed_reference_inverse
    {d p q:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d){H:ℝ}(hH:0<H)
    {L:LittleReturn d c (p*q)}{a:ℂ}{i₀:Fin p}(St:StageStep hd c H L a i₀)
    (A:MarkedSystem {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St))
    (B:MarkedSystem {z|greenPotential d c z<H} (actualFlower L))
    (G:StagePhysicalRegistry St A B)(hPhase:G.phaseMap=finePhase St)
    (hNum:∀i,0<G.num i)(hTwo:∀i,2≤G.targetNum i)
    (OA:OuterGreenMark hd c (H/(d:ℝ)) (A.P none) (A.h none))
    (OB:OuterGreenMark hd c H (B.P none) (B.h none))
    {r:Fin p}(α β:ProperIdealPath (B.h (some r)) 0 (B.h (some r)) univ univ)
    (k:Fin (G.targetNum r))(n:ℤ)
    (hA:(α.path 0).re∈Ioo (G.targetR r k+n) (G.targetR r (k.val+1)+n))
    (hB:(β.path 0).re∈Ioo (G.targetR r k+n) (G.targetR r (k.val+1)+n))
    (hUpper:α.path 1=β.path 1)
    {p₀ p₁ w:ℂ}(rank:Path p₀ w)(geom:Path p₁ w)
    (hRank:∀t∈Ioo (0:I) 1,rank t=B.P (some r) (α.path t))
    (hGeom:∀t∈Ioo (0:I) 1,geom t=B.P (some r) (β.path t))
    (hp₀:p₀∈actualFlower L r)(hp₁:p₁∉stageCoarseCusps St)
    (hSimple:Injective geom)
    (i:Fin p){x z v:ℂ}(ref:Path x z)(ρ:Path z v)
    (hx:x∈actualFlower L i)(hxNo:x∉stageFineCusps St)(hxNoC:x∉stageCoarseCusps St)
    (hz:greenPotential d c z=H/(d:ℝ))(hv:greenPotential d c v=H)
    (hMap:∀t:I,criticalIter d c (ref t)=rank t)
    (hSmall:∀t∈Ioo (0:I) 1,ref t∈stageZ St)
    (hLarge:∀t∈Ioo (0:I) 1,(ref.trans ρ) t∈stageY L H)
    {η:ℝ→ℂ}(V:StageAvoidanceGeometry St A B η):
    ∃y∈actualFlower L i, y∉stageFineCusps St∧
      ∃g:Path y z,Injective g∧(∀t:I,criticalIter d c (g t)=geom t)∧
      ∃α' β':ProperIdealPath (A.h (some (actualPeriodicHostIndex St i))) 0
        (A.h (some (actualPeriodicHostIndex St i))) univ univ,
      α'.path 1=β'.path 1∧
      (∀t∈Ioo (0:I) 1,ref t=A.P (some (actualPeriodicHostIndex St i)) (α'.path t))∧
      (∀t∈Ioo (0:I) 1,g t=A.P (some (actualPeriodicHostIndex St i)) (β'.path t))∧
      ∃γ τ:ProperIdealPath (B.h (some i)) 0 (B.h (some i)) univ univ,
      ∃k':Fin (G.targetNum i),∃n':ℤ,
      (γ.path 0).re∈Ioo (G.targetR i k'+n') (G.targetR i (k'.val+1)+n')∧
      (τ.path 0).re∈Ioo (G.targetR i k'+n') (G.targetR i (k'.val+1)+n')∧
      γ.path 1=τ.path 1∧
      (∀t∈Ioo (0:I) 1,(ref.trans ρ) t=B.P (some i) (γ.path t))∧
      ∀t∈Ioo (0:I) 1,(g.trans ρ) t=B.P (some i) (τ.path t):=by
  let u:=actualPeriodicHostIndex St i
  have hxF:x∈fineIslands St u:=actual_AL_coarse_in_periodic_host St i hx
  have hfx:criticalIter d c x=p₀:=by simpa using hMap 0
  have hTar:p₀∈actualFlower L (G.phaseMap u):=by
    rw [←hfx,hPhase]
    exact St.phaseMaps u hxF
  have hE:G.phaseMap u=r:=by
    by_contra he
    exact disjoint_left.1 (St.oldHoles.disj _ _ he) hTar hp₀
  let M:MarkedCoverIso (A.P (some u)) (B.P (some r)) (criticalIter d c) (A.h (some u)) (B.h (some r)):=
    hE ▸ G.cover u
  have hMark:∀t:ℝ,t∈actualRealRayMarks hd c (fineMarkSet St u) (A.refl u)↔
      M.b t∈actualRealRayMarks hd c (coarseMarkSet St r) (B.refl r):=by
    intro t
    subst r
    simpa [M] using G.marks u t
  have hPer:∀t:ℝ,∀m:ℤ,t∈actualRealRayMarks hd c (coarseMarkSet St r) (B.refl r)↔
      t+m∈actualRealRayMarks hd c (coarseMarkSet St r) (B.refl r):=
    actual_padded_mark_set_periodic G.targetNum G.targetR (fun j=>actualRealRayMarks hd c (coarseMarkSet St j) (B.refl j)) G.allTargetMarks r
  have hZF:stageZ St⊆(fineIslands St u)ᶜ:=fun t ht he=>ht.2 (mem_iUnion.2 ⟨u,he⟩)
  have hYC:stageY L H⊆(actualFlower L i)ᶜ:=fun t ht he=>ht.2 (mem_iUnion.2 ⟨i,he⟩)
  have hZo:IsOpen (stageZ St):=St.fineHoles.openDomain
  have hYH:stageY L H⊆{z:ℂ|greenPotential d c z<H}:=diff_subset
  have hZH:stageZ St⊆{z:ℂ|greenPotential d c z<H/(d:ℝ)}:=diff_subset
  have hHd:0<H/(d:ℝ):=div_pos hH (by exact_mod_cast (show 0<d by omega))
  obtain ⟨T,T',D,s,t,α',hα0,hαP,hFar,hPhys⟩:=actual_AL_completed_physical_vertical hd hc hHd hZo hZF hZH
    (St.fineCompact u) A.S (by simp:some u≠none) (A.ext u) (A.refl u) OA ref hxF hz hSmall
  obtain ⟨l,m,hS,hSS,_⟩:=actual_AL_proper_vertical_mark_interval hd hc (A.ext u)
    (A.S.af (some u)) (A.refl u) (St.fineCompact u) (St.fineGlobal u) inter_subset_left hZF α' ref hxF
    (fun h=>hxNo (mem_iUnion.2 ⟨u,h⟩)) hαP (hNum u) (G.r u) (G.lt u) (G.per u) (G.allMarks u)
  have hCC:=actual_padded_interval_consecutive (b:=G.targetNum r) (fun _:Unit=>G.targetNum r)
    (fun _=>G.targetR r) (fun _=>G.targetLt r) (fun _=>G.targetPer r)
    (M:=fun _=>actualRealRayMarks hd c (coarseMarkSet St r) (B.refl r))
    (fun _=>G.allTargetMarks r) (e:=()) (u:=k) (n:=n) (x:=(α.path 0).re)
    (by simpa [paddedLo,paddedHi,k.isLt] using hA)
  obtain ⟨b',hb',β',g,hβSide,hSame,hgP,hgM,hgI,hCap⟩:=
    actual_AL_prescribed_pair_inverse_completion hd hc hHd hZo hZH (St.fineCompact u) A.S
      (by simp:some u≠none) rfl OA (B.S.af (some r)) M hMark hPer hSS.1 hSS.2.1
      (by simpa [paddedLo,paddedHi,k.isLt] using hCC.1)
      (by simpa [paddedLo,paddedHi,k.isLt] using hCC.2.1)
      hSS.2.2.symm (by simpa [paddedLo,paddedHi,k.isLt] using hCC.2.2)
      α β α' hA hB hS hUpper ref geom (fun t ht=>(hαP t ht).symm)
      (fun t ht=>(hGeom t ht).symm) (fun t ht=>by rw [hMap,hRank t ht]) hz hSimple
  have hbNo:b'∉stageFineCusps St:=by
    intro he
    obtain ⟨j,hj⟩:=mem_iUnion.mp he
    have hh:=hj.2
    change criticalIter d c b'∈coarseMarkSet St (finePhase St j) at hh
    rw [←g.source,hgM 0,geom.source] at hh
    exact hp₁ (mem_iUnion.2 ⟨_,hh⟩)
  obtain ⟨T₀,T₀',D₀,s₀,t₀,γ,hγ0,hγP,hγFar,hγPhys⟩:=
    actual_AL_completed_physical_vertical hd hc hH V.openY hYC hYH (St.oldCompact i)
      B.S (by simp:some i≠none) (B.ext i) (B.refl i) OB (ref.trans ρ) hx hv hLarge
  obtain ⟨k₀,n₀,hK,hKK,hShort⟩:=actual_AL_proper_vertical_mark_interval hd hc (B.ext i)
    (B.S.af (some i)) (B.refl i) (St.oldCompact i) (St.oldGlobal i)
    (singleton_subset_iff.2 (St.oldMark i)) hYC γ (ref.trans ρ) hx
    (fun h=>hxNoC (mem_iUnion.2 ⟨i,h⟩)) hγP (by have :=hTwo i;omega)
    (G.targetR i) (G.targetLt i) (G.targetPer i) (G.allTargetMarks i)
  obtain ⟨J,hKJ,hMJ,hθ,hRC,hL,hU⟩:=V.host i _ _ hKK.1 hKK.2.1 hKK.2.2 (lt_trans hK.1 hK.2) (hShort (hTwo i))
  have hbK:b'∈actualFlower L i:=by
    have hxJ:x∈J.E.K:=hKJ.symm ▸ hx
    have hxNo':x∉fineMarkSet St u:=fun he=>hxNo (mem_iUnion.2 ⟨u,he⟩)
    have hbJ:=actual_periodic_replacement_endpoint J.E.EF J.E.F.af J.E.ZA α' β' ref g (fun t ht=>(hαP t ht).symm)
      hgP hxJ hb' (J.E.periodicCase x hxJ hxNo') (by rw[J.eqRF];exact hSS.2.2) hS hβSide
    exact hKJ ▸ hbJ
  have hbN:b'∉J.E.M:=fun he=>hbNo (mem_iUnion.2 ⟨u,J.E.MM he⟩)
  have hMarkEq:actualRealRayMarks hd c J.E.M J.E.RC=actualRealRayMarks hd c (coarseMarkSet St i) (B.refl i):=
    actual_real_ray_marks_eq_of_heq hd hMJ hθ hRC
  have hKK':G.targetR i k₀+n₀∈actualRealRayMarks hd c J.E.M J.E.RC∧
      G.targetR i (k₀.val+1)+n₀∈actualRealRayMarks hd c J.E.M J.E.RC∧
      Disjoint (actualRealRayMarks hd c J.E.M J.E.RC) (Ioo (G.targetR i k₀+n₀) (G.targetR i (k₀.val+1)+n₀)):=by
    rw [hMarkEq];exact hKK
  have hzY:z∈stageY L H:=by
    refine ⟨by change greenPotential d c z < H; rw [hz];exact div_lt_self hH (by exact_mod_cast (show 1<d by omega)),?_⟩
    intro he
    obtain ⟨j,hj⟩:=mem_iUnion.mp he
    exact hHd.ne' (hz.symm.trans (greenPotential_zero_of_mem_filled hd (St.oldGlobal j hj)))
  obtain ⟨τ,hτ,hTop,hτP⟩:=actual_AL_paired_coarse_continuation hd hc J.E V.openY α' β' hSame.symm ref g ρ
    (hKJ.symm ▸ hbK) hbN hzY (fun t ht=>(hαP t ht).symm) hgP hCap (by rw[J.eqRF];exact hSS) hKK' hS hβSide
    (lt_trans hK.1 hK.2) (hShort (hTwo i)) γ hK hγP
  exact ⟨b',hbK,hbNo,g,hgI,hgM,α',β',hSame.symm,fun t ht=>(hαP t ht).symm,hgP,γ,τ,k₀,n₀,hK,hτ,
    hTop.symm,fun t ht=>(hγP t ht).symm,fun t ht=>(hτP t ht).symm⟩

end GeneralMultibrot.ActualALMeasuredSelection

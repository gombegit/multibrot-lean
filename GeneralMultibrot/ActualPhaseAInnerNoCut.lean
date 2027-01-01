/-
Private general-degree Multibrot. AL3.5(b): no genuine preimage old-star
vertex can cut the actual little filled phase adjacent to its inner
marked beta. This uses actual global critical-orbit regularity, exact
periodic marker transfer, and the model beta-preimage noncut theorem.
-/
module
public import GeneralMultibrot.ActualPhaseAGatesFromNextReturn
public import GeneralMultibrot.ActualBetaPreimageNoncut
public import GeneralMultibrot.ActualHybridPeriodicAccess
public import GeneralMultibrot.ActualHybridRepellingInfiniteTransfer

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualAllResidueParentChart GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualPositivePhaseAttachment
open GeneralMultibrot.ActualHybridRepellingInfiniteTransfer GeneralMultibrot.ActualHybridPeriodicAccess
open GeneralMultibrot.ActualBetaPreimageNoncut GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.PolynomialCovering
noncomputable section
namespace GeneralMultibrot.ActualPhaseAInnerNoCut
set_option maxHeartbeats 2000000

theorem noncut_transfer_compact_image {K L:Set ℂ} {J:ℂ→ℂ} (hK:IsCompact K)
    (hJ:ContinuousOn J K) (hInj:InjOn J K) (hImg:J '' K=L) {z:ℂ} (hz:z∈K)
    (hNoncut:IsPreconnected (L\{J z})) :IsPreconnected (K\{z}) := by
  let g:K→L:=fun z=>⟨J z,by rw [←hImg];exact mem_image_of_mem J z.2⟩
  have hgc:Continuous g:=(continuousOn_iff_continuous_domRestrict.mp hJ).subtype_mk _
  have hgi:Injective g:=fun u v he=>Subtype.ext (hInj u.2 v.2 (congrArg Subtype.val he))
  have hgs:Surjective g:=by
    intro w
    obtain ⟨u,hu,he⟩:w.val∈J '' K:=hImg.symm ▸ w.2
    exact ⟨⟨u,hu⟩,Subtype.ext he⟩
  haveI : CompactSpace K:=isCompact_iff_compactSpace.mp hK
  let χ:K≃ₜL:=(Equiv.ofBijective g ⟨hgi,hgs⟩).toHomeomorphOfContinuousClosed hgc hgc.isClosedMap
  exact marked_noncut_transfer_homeomorph χ ⟨z,hz⟩ hNoncut

/-- All actual preimages of the old inner mark under the old return
are noncut in that same true phase. No unramifiedness of an arbitrary
physical iterated fiber is presumed. -/
theorem actual_state_beta_return_preimage_noncut {d p:ℕ} (hd:2≤d) {c a:ℂ}
    (hc:c∈RepellingInfinite d) {H:ℝ} {X:Set ℂ}
    (L:LittleReturn d c p) (O:ReturnGeom L) (S:CellSystem hd c H L X)
    {J:ℂ→ℂ} {V0:Set ℂ} (T:HybridGeom (a:=a) L J V0) (i:Fin p)
    {z:ℂ} (hz:z∈(criticalIter d c)^[i.val+1] '' littleFill L) {s:ℕ}
    (hZ:((criticalIter d c)^[p])^[s] z=(criticalIter d c)^[i.val] S.y) :
    IsPreconnected (((criticalIter d c)^[i.val+1] '' littleFill L)\{z}) := by
  let f:=criticalIter d c
  let F:=f^[p]
  let G:=f^[p-i.val-1]
  let K:=f^[i.val+1] '' littleFill L
  let β:=f^[i.val] S.y
  let βstar:=f^[p-1] S.y
  let J':=J∘G
  let g:=criticalIter d a
  have hp:0<p:=by have he:=i.isLt;omega
  have hβK:β∈K:=by
    have e:(S.marks i).x (S.reserved i)∈range (S.marks i).x:=mem_range_self _
    rw [S.fullFiber i,S.reserve i] at e;exact e.1
  have hβF:F β=β:=by
    change f^[p] (f^[i.val] S.y)=f^[i.val] S.y
    rw [←iterate_add_apply,Nat.add_comm,iterate_add_apply,S.returnFix]
  obtain ⟨V,V',hGK,hKcomp,hKG,hV,hV',hKV',hVsub,hJ'c,hJ'i,hJ'o,hJ'img,hConj',hBack⟩:=
    actual_parent_chart_every_residue hd hp i.isLt L O.Ueq O.Vconn O.Vbounded O.Vfull O.skip O.zero
      T.cont T.inj T.openMap T.V0open T.Ksub T.V0sub T.conj T.image
  have hKsub:K⊆V:=hKV'.trans hVsub
  have hGb:G β=βstar:=by
    change f^[p-i.val-1] (f^[i.val] S.y)=f^[p-1] S.y
    rw [←iterate_add_apply,show p-i.val-1+i.val=p-1 by have he:=i.isLt;omega]
  have hβStar:βstar∈littleFill L:=by
    rw [←hGK,←hGb];exact mem_image_of_mem _ hβK
  have hJβ:J' β=J βstar:=congrArg J hGb
  have hβModel:g (J' β)=J' β:=by
    have e:=hConj' β (hKV' hβK)
    change J' (F β)=g (J' β) at e
    rw [hβF] at e
    exact e.symm
  let α:ℝ:=(d:ℝ)^(p-1)*S.A
  have hα:α∈landingAngles d hd c βstar:=actual_shifted_angle_lands hd hc.1 S.gap.1
  have hSRep:=hc.2.1 _ _ S.per.periodic
  have hαP:(phaseAngle α)^(d^p)=phaseAngle α:=
    (actual_orbit_angle_exact_period hd hc.1 S.per
      (norm_ne_zero_iff.1 ((zero_lt_one.trans hSRep).ne')) hp S.gap.1 S.phaseFixed S.phaseMinimal (p-1) hα).1
  obtain ⟨v,hv,hvP,hvL,hvRay⟩:=hybrid_periodic_ray_transfer (m:=1) hd hp one_pos hc.1 T.ha L
    T.cont T.inj T.V0open T.Ksub T.V0sub T.conj T.image hβStar (norm_phaseAngle α)
    (by rw [Nat.mul_one];exact hαP) hα
  obtain ⟨A,hA⟩:=exists_real_angle hv
  have hAfix:(phaseAngle A)^d=phaseAngle A:=by rw [hA];simpa only [pow_one] using hvP
  have hARay:A∈landingAngles d hd a (J' β):=by rw [hJβ];change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle A)) _ _;rw [hA];exact hvRay
  have hModel:=actual_straightened_parameter_repellingInfinite hd hp hc T.ha L O.zero T.zero
    T.cont T.inj T.V0open T.Ksub T.V0sub T.conj T.image T.openMap
  have hβNe:J' β≠0:=by
    intro he
    rw [he] at hβModel
    have e:criticalOrbit d a 1=criticalOrbit d a 0:=hβModel
    exact Nat.one_ne_zero (hModel.2.2 e)
  have hβReg:J' β∉criticalValueSet d a s:=not_mem_criticalValueSet_iff.2
    (fun n hn hns=>(critical_orbit_cannot_meet_preperiodic hModel (m:=0) (n:=1) one_pos
      (by simpa only [orbitPoint,iterate_zero,id_eq,iterate_one] using hβModel) n).symm)
  have hFInv:MapsTo F K K:=by
    rintro _ ⟨w,hw,rfl⟩
    refine ⟨F w,littleFill_return_invariant L hw,?_⟩
    change f^[i.val+1] (f^[p] w)=f^[p] (f^[i.val+1] w)
    rw [←iterate_add_apply,←iterate_add_apply,Nat.add_comm]
  have hConjI(j:ℕ):J' (F^[j] z)=g^[j] (J' z):=by
    induction j with
    | zero=>rfl
    | succ j ih=>
      rw [iterate_succ_apply' F j z,iterate_succ_apply' g j (J' z)]
      have e:J' (F (F^[j] z))=g (J' (F^[j] z)):=hConj' _ (hKV' ((hFInv.iterate j) hz))
      rw [e,ih]
  have hPre:g^[s] (J' z)=J' β:=by rw [←hConjI s,hZ]
  have hzModel:J' z∈filledJuliaSet d a:=hJ'img ▸ mem_image_of_mem J' hz
  have hModelNC:=beta_preimage_noncut hd T.ha hβNe hβModel hARay hAfix hzModel hPre hβReg
  exact noncut_transfer_compact_image hKcomp (hJ'c.mono hKsub) (hJ'i.mono hKsub) hJ'img hz hModelNC

/-- All preimages of the true old-star set are noncut for the actual
little phase next to its inner old beta. Indeed if the vertex is in
the phase, a sufficiently long return multiple sends it to the sole
old center in that phase, by the actual state contact equality. -/
theorem actual_state_inner_preimages_noncut {d p:ℕ} (hd:2≤d) {c a:ℂ}
    (hc:c∈RepellingInfinite d) {H:ℝ} {X:Set ℂ}
    (L:LittleReturn d c p) (O:ReturnGeom L) (S:CellSystem hd c H L X)
    {J:ℂ→ℂ} {V0:Set ℂ} (T:HybridGeom (a:=a) L J V0) (i:Fin p) :
    ∀t:ℕ,∀z:ℂ,(criticalIter d c)^[t] z∈X→
      IsPreconnected (((criticalIter d c)^[i.val+1] '' littleFill L)\{z}) := by
  let f:=criticalIter d c
  let F:=f^[p]
  let K:=f^[i.val+1] '' littleFill L
  let β:=f^[i.val] S.y
  have hp:0<p:=by have he:=i.isLt;omega
  have hInv:MapsTo F K K:=by
    rintro _ ⟨w,hw,rfl⟩
    refine ⟨F w,littleFill_return_invariant L hw,?_⟩
    change f^[i.val+1] (f^[p] w)=f^[p] (f^[i.val+1] w)
    rw [←iterate_add_apply,←iterate_add_apply,Nat.add_comm]
  intro t z hz
  change IsPreconnected (K\{z})
  by_cases h:z∈K
  · let s:=t+1
    have ht:t≤p*s:=by
      calc
        t≤s:=Nat.le_succ _
        _=1*s:=by simp
        _≤p*s:=Nat.mul_le_mul_right _ hp
    have hx:f^[p*s] z∈X:=by
      rw [←Nat.sub_add_cancel ht,iterate_add_apply]
      exact ((S.oldMap.iterate (p*s-t)) hz)
    have e:F^[s] z∈X∩K:=⟨by rwa [←iterate_mul],(hInv.iterate s) h⟩
    have hβ:F^[s] z=β:=by have e':F^[s] z∈({β}:Set ℂ):=S.contact i ▸ e;exact e'
    exact actual_state_beta_return_preimage_noncut hd hc L O S T i h hβ
  · have he:K\{z}=K:=by
      ext w
      constructor
      · exact fun e=>e.1
      · intro hw;exact ⟨hw,fun e=>h (e ▸ hw)⟩
    rw [he]
    exact (actual_littleFill_connected hd hp L O.Ueq O.Vbounded O.Vfull O.skip O.zero).isPreconnected.image _
      (return_continuous d c (i.val+1)).continuousOn

end GeneralMultibrot.ActualPhaseAInnerNoCut

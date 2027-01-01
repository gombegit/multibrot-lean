/-
Literal ordinary peripheral degree of an actual unicritical little
return. Both source/target charts concern the SAME compact K and
the degree is d by the actual finite critical-return fiber theorem,
not d^n of the absolute polynomial or an abstract deck number.
-/
module
public import GeneralMultibrot.CanonicalActualAnnularChart
public import GeneralMultibrot.CanonicalReflectedPeripheralCover
public import GeneralMultibrot.CanonicalActualMarkRayCoverTransport
public import GeneralMultibrot.ActualAnnularHeightDegree
public import GeneralMultibrot.ActualReturnDegree
public import GeneralMultibrot.CanonicalFanComponent
public import GeneralMultibrot.LittleCycleFullness
@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function Bornology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.BoundedUniversalCoverCore
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
open GeneralMultibrot.BoundedLocalBranches
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualReturnDegree GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPreimageFullness GeneralMultibrot.LittleCycleFullness
open GeneralMultibrot.ActualAnnularHeightDegree
namespace GeneralMultibrot.ActualDLCriticalOrdinaryCover
set_option maxHeartbeats 2500000

/-- One whole annulus and an explicitly chosen ordinary exterior
coordinate furnish the complete lower-marked universal cover. -/
theorem actual_complete_one_hole_end {U K:Set ℂ}{φ θ:ℂ→ℂ}
    (E:ExteriorPair K φ θ)(hU:IsOpen U)(hUs:IsSimplyConnected U)(hUb:IsBounded U)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)(hKU:K⊆U):
    ∃ P h,∃ A:UniversalEnd (U\K) (𝓝ˢ K) θ P h,
      ∀z∈S h,∀w∈S h,P z=P w→∃j:ℤ,w=z+j:=by
  let Y:=U\K
  have hY:IsOpen Y:=hU.sdiff hK.isClosed
  have hYb:Bornology.IsBounded Y:=hUb.subset sdiff_subset
  have hYc:=E.conn_sdiff hK.isClosed hU hUs.isPathConnected.isConnected.isPreconnected hKU
  obtain ⟨ρ,C⟩:=physical_inner_collar (Y:=Y) E (fun _ hz=>hz.2) hYb ⟨U,hU,hKU,subset_rfl⟩
  obtain ⟨p,B,_,ps⟩:=bounded_cover hY hYb hYc (C.maps (vertical_middle C.rho_pos))
  obtain ⟨P,h,W⟩:=exists_universal_end hY B ps C
  exact ⟨P,h,W,single_hole_fibers hU hUs hUb hK hKU hKn.nonempty E W⟩

/-- Actual proper local return on the complementary annuli of a
true little filled set, with no hidden extra critical value. -/
theorem actual_little_fill_complement_cover {d n:ℕ}{c:ℂ}
    (L:LittleReturn d c n)(h0:(0:ℂ)∈littleFill L):
    ∃M:MapsTo ((criticalIter d c)^[n]) (L.U\littleFill L) (L.V\littleFill L),
      IsCoveringMap M.restrict:=by
  let F:=(criticalIter d c)^[n]
  let K:=littleFill L
  let U:=L.U\K
  let V:=L.V\K
  have hK:=littleFill_isCompact L
  have hKV:K⊆L.V:=(littleFill_subset_U L).trans (subset_closure.trans L.closureIn)
  have hPre(z:ℂ)(hz:z∈L.U)(hf:F z∈K):z∈K:=by
    intro j
    cases j with
    | zero=>exact hz
    | succ j=>rw[iterate_succ_apply];exact hf j
  have hM:MapsTo F U V:=fun z hz=>⟨L.maps hz.1,fun e=>hz.2 (hPre z hz.1 e)⟩
  let f:=hM.restrict
  have hU:IsOpen U:=L.Uopen.sdiff hK.isClosed
  have hV:IsOpen V:=L.Vopen.sdiff hK.isClosed
  have hF:=iterate_holo d c n
  have hfc:Continuous f:=Continuous.subtype_mk (hF.continuous.comp continuous_subtype_val) _
  have hproper:IsProperMap f:=by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hfc,?_⟩
    intro C hC
    let D:Set ℂ:=((↑):V→ℂ) ''C
    have hD:=hC.image continuous_subtype_val
    have hDV:D⊆L.V:=by rintro _ ⟨v,hv,rfl⟩;exact v.2.1
    have hComp:=return_preimage_compact L hD hDV
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    have he:((↑):U→ℂ) ''(f⁻¹'C)=L.U∩F⁻¹'D:=by
      ext z;constructor
      · rintro ⟨w,hw,rfl⟩;exact ⟨w.2.1,f w,hw,rfl⟩
      · rintro ⟨hz,w,hw,he⟩
        have hz':z∈U:=⟨hz,fun hk=>w.2.2 (he ▸ littleFill_return_invariant L hk)⟩
        refine ⟨⟨z,hz'⟩,?_,rfl⟩
        change f ⟨z,hz'⟩∈C
        rw[show f ⟨z,hz'⟩=w from Subtype.ext he.symm]
        exact hw
    rwa[he]
  have hloc:IsLocalHomeomorph f:=by
    refine IsLocalHomeomorph.of_comp (g:=((↑):V→ℂ)) ?_ hV.isOpenEmbedding_subtypeVal.isLocalHomeomorph hfc
    rw[isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
    refine IsLocalHomeomorphOn.comp (g:=F) (t:=U) (f:=((↑):U→ℂ)) ?_
      (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph) (fun z _=>z.2)
    refine IsLocalHomeomorphOn.mk _ _ (fun z hz=>?_)
    have hne:z≠0:=fun he=>hz.2 (he.symm ▸ h0)
    have hs:=(hF.analyticAt z).hasStrictDerivAt.hasStrictFDerivAt_equiv (L.noncritical z hz.1 hne)
    exact ⟨hs.toOpenPartialHomeomorph _,hs.mem_toOpenPartialHomeomorph_source,fun _ _=>rfl⟩
  have hfib:∀y∈(univ:Set V),(f⁻¹'{y}).Finite:=by
    intro y _
    have hcomp:=hproper.isCompact_preimage (isCompact_singleton (x:=y))
    refine hcomp.finite (IsDiscrete.of_openPartialHomeomorph f subset_rfl (fun e he=>?_))
    obtain ⟨φ,hφ,h⟩:=hloc e
    exact ⟨φ,hφ,h.symm⟩
  refine ⟨hM,?_⟩
  rw[isCoveringMap_iff_isCoveringMapOn_univ]
  exact hproper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn hfib
    ((isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hloc).mono (subset_univ _))

/-- Actual critical little return yields coherent source/target
ordinary charts and a true positive-degree d reflected real
peripheral map. Full physical fibers are checked by the actual
critical-return counting theorem. -/
theorem actual_critical_little_return_ordinary_degree {d n:ℕ}(hd:2≤d)(hn:0<n)
    {c:ℂ}(L:LittleReturn d c n)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n])⁻¹'L.V) 0)
    (hVc:IsPreconnected L.V)(hVb:IsBounded L.V)(hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀i:ℕ,0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (h0:(0:ℂ)∈littleFill L)(hKc:IsPreconnected (littleFill L))(hKn:(littleFill L).Nontrivial):
    ∃φ θ P Q T R:ℂ→ℂ,∃h k:ℝ,
      ExteriorPair (littleFill L) φ θ ∧
      ∃ A:UniversalEnd (L.U\littleFill L) (𝓝ˢ (littleFill L)) θ P h,
      ∃ B:UniversalEnd (L.V\littleFill L) (𝓝ˢ (littleFill L)) θ Q k,
      ∃ A₀:ReflectedOrdinaryEnd θ P h,∃ B₀:ReflectedOrdinaryEnd θ Q k,
      ∃b:ℝ→ℝ,Continuous b∧StrictMono b∧(∀x,b (x+1)=b x+(d:ℝ))∧
      (∀z∈S h,T (z+1)=T z+(d:ℂ))∧MapsTo T (S h) (S k)∧MapsTo R (S k) (S h)∧
      (∀z∈S h,Q (T z)=((criticalIter d c)^[n]) (P z))∧
      (∀z∈S k,((criticalIter d c)^[n]) (P (R z))=Q z)∧
      (∀z∈S h,R (T z)=z)∧(∀z∈S k,T (R z)=z)∧
      (∀x:ℝ,Tendsto T (𝓝[S h] (x:ℂ)) (𝓝 (b x:ℂ))):=by
  let F:=(criticalIter d c)^[n]
  let K:=littleFill L
  let U:=L.U\K
  let V:=L.V\K
  have hKU:K⊆L.U:=littleFill_subset_U L
  have hKV:K⊆L.V:=hKU.trans (subset_closure.trans L.closureIn)
  have hK:=littleFill_isCompact L
  have h0U:(0:ℂ)∈L.U:=hKU h0
  have h0V:F 0∈L.V:=L.maps h0U
  have hUb:IsBounded L.U:=L.compactClosure.isBounded.subset subset_closure
  have hUc:IsPreconnected L.U:=hU.symm ▸ isPreconnected_connectedComponentIn
  have hUf:IsPreconnected L.Uᶜ:=hU.symm ▸ actual_return_source_full hd L.Vopen hVb hVf
  have hUs:IsSimplyConnected L.U:=by
    have h:=simply_connected_component_full_complement L.Uopen hUb hUf h0U
    rwa[hUc.connectedComponentIn h0U] at h
  have hVs:IsSimplyConnected L.V:=by
    have h:=simply_connected_component_full_complement L.Vopen hVb hVf h0V
    rwa[hVc.connectedComponentIn h0V] at h
  have hKf:IsPreconnected Kᶜ:=littleFill_full_of_source_full hd L hUf
  obtain ⟨φ,θ,E⟩:=exterior_pair_exists hK hKc hKf hKn
  obtain ⟨P,h,A,hPF⟩:=actual_complete_one_hole_end E L.Uopen hUs hUb hK hKc hKf hKn hKU
  obtain ⟨Q,k,B,hQF⟩:=actual_complete_one_hole_end E L.Vopen hVs hVb hK hKc hKf hKn hKV
  obtain ⟨M,hCov⟩:=actual_little_fill_complement_cover L h0
  have hUo:IsOpen U:=L.Uopen.sdiff hK.isClosed
  have hFd:DifferentiableOn ℂ F U:=(iterate_holo d c n).differentiableOn
  have hFder:∀z∈U,deriv F z≠0:=fun z hz=>L.noncritical z hz.1 (fun he=>hz.2 (he.symm ▸ h0))
  have hFK:MapsTo F K K:=fun z hz=>littleFill_return_invariant L hz
  have hEnd:=actual_physical_cover_end_approach A.af (return_continuous d c n) hFK
  obtain ⟨T,R,e,he,Td,Rd,Tm,Rm,Te,Re,RT,TR,Tp,Tlow⟩:=actual_cover_low_peripheral_equiv A.af B hUo hFd hFder M hCov hEnd
  let w:ℂ:=(k/2:ℝ)*I
  have hw:w∈S k:=by simp[w,S,B.af.h_pos]
  have hwV:Q w∈V:=B.af.maps hw
  have hw0:Q w≠F 0:=fun e=>hwV.2 (e.symm ▸ hFK h0)
  have hDeg:=critical_return_fiber_natCard hd c hn L.Vopen hVc hVb hVf h0V
    (by simpa only[←hU] using hSkip) hwV.1 hw0
  have hFiber:{z:ℂ|z∈U∧F z=Q w}={z:ℂ|z∈L.U∧F z=Q w}:=by
    ext z;constructor
    · rintro ⟨hz,hzF⟩;exact ⟨hz.1,hzF⟩
    · rintro ⟨hz,hzF⟩
      exact ⟨⟨hz,fun he=>hwV.2 (hzF ▸ hFK he)⟩,hzF⟩
  have hE:=actual_full_peripheral_deck_eq_physical_fiber he A.af B.af hPF hQF Tm Rm RT TR Te Re Tp hw
  rw[hFiber] at hE
  have hN:{z:ℂ|z∈L.U∧F z=Q w}.ncard=d:=by
    change Nat.card {z:ℂ//z∈L.U∧F z=Q w}=d
    rw[hU]
    exact hDeg
  rw[hN] at hE
  have hEq:e=(d:ℤ):=by omega
  obtain ⟨A₀⟩:=actual_ordinary_reflected_log E (show U⊆Kᶜ from fun _ hz=>hz.2) A
  obtain ⟨B₀⟩:=actual_ordinary_reflected_log E (show V⊆Kᶜ from fun _ hz=>hz.2) B
  obtain ⟨Z,b,_,_,_,_,_,bc,bm,bp,_,bLim⟩:=actual_reflected_peripheral_boundary A.af.h_pos he Td Tm
    (fun z hz w hw h=>by have hh:=congrArg R h;simpa only[RT _ hz,RT _ hw] using hh) Tp Tlow
  refine ⟨φ,θ,P,Q,T,R,h,k,E,A,B,A₀,B₀,b,bc,bm,?_,?_,Tm,Rm,Te,Re,RT,TR,bLim⟩
  · intro x;simpa only[hEq,Int.cast_natCast] using bp x
  · intro z hz;simpa only[hEq,Int.cast_natCast] using Tp z hz

end GeneralMultibrot.ActualDLCriticalOrdinaryCover

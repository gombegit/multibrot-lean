/- Actual AL6.3 complete CONTACT-PRESENT invariant replacement.
Every first/internal/last fine gap is obtained from the original
physical compact extra contact times; one exact registry choice
determines its actual replacement, with the same true inverse
representative. The original coarse near/far marks are retained.
No finite-excursion premise is made. -/
module
public import GeneralMultibrot.ActualALPeriodicContactAllCases
public import GeneralMultibrot.ActualALInternalSelectedGap
public import GeneralMultibrot.ActualALOriginalPrefix
public import GeneralMultibrot.CanonicalActualReversePrefixSuffix

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualALPeriodicEndpointSlide GeneralMultibrot.ActualALPeriodicContactAllCases
open GeneralMultibrot.ActualALInvariantInternalAllCases GeneralMultibrot.ActualALInternalSelectedGap
open GeneralMultibrot.ActualALReverseGapChoice GeneralMultibrot.ActualALOriginalPrefix
open GeneralMultibrot.ActualALGapRegistrySelection GeneralMultibrot.ActualALContactGapTiming
open GeneralMultibrot.ActualALReverseSelectedGap GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.CanonicalActualPaddedSideMarks
noncomputable section
namespace GeneralMultibrot.ActualALAllContactSplice
set_option maxHeartbeats 4400000

/-- A chosen actual periodic endpoint and its full certified
near inverse-island geometry, with the same ordinary real mark. -/
structure Host {d:ℕ}(hd:2≤d)(c:ℂ)
    {ι:Type*}(Y Z Periodic Davo:Set ℂ)(A M W:ι→Set ℂ)(ψ ξ P:ι→ℂ→ℂ)(h:ι→ℝ)
    (RF:∀i,ReflectedOrdinaryEnd (ξ i) (P i) (h i))
    (i:ι)(Q:ℂ→ℂ)(k:ℝ) where
  E:Endpoint hd c Y Z (A i) (M i) (P i) Q (h i) k (ξ i)
  eqRF:E.RF=RF i
  eqW:E.W=W i
  eqψ:E.ψ=ψ i
  fan:CertifiedFanCase hd E
  periodic:E.K⊆Periodic
  avoiding:(E.O\E.K)\(E.η '' Icc 0 1)⊆Davo
  lo:ℝ
  hi:ℝ
  consecutive:lo∈actualRealRayMarks hd c E.M E.RC∧hi∈actualRealRayMarks hd c E.M E.RC∧
    Disjoint (actualRealRayMarks hd c E.M E.RC) (Ioo lo hi)
  ordered:lo<hi
  short:hi<lo+1

theorem actual_AL_all_contact_splice {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {ι:Type*}{Y Z Periodic G Obst Davo Bad Cusp Cusp':Set ℂ}{A M W:ι→Set ℂ}
    {ψ ξ P:ι→ℂ→ℂ}{h:ι→ℝ}{η:ι→ℝ→ℂ}
    (HS:Sys Z (fun i=>𝓝ˢ (A i)) P h)
    (F:∀i,UniversalEnd Z (𝓝ˢ (A i)) (ξ i) (P i) (h i))
    (RF:∀i,ReflectedOrdinaryEnd (ξ i) (P i) (h i))
    (EF:∀i,ExteriorPair (A i) (ψ i) (ξ i))
    (hA:∀i,IsCompact (A i))(hDis:Pairwise (Disjoint on A))
    (hAF:∀i,A i⊆filledJuliaSet d c)(hZA:∀i,Z⊆(A i)ᶜ)
    {bs:ℕ}(num:ι→ℕ)(r:ι→ℕ→ℝ)
    (hr:∀(i:ι)(j:ℕ),j<num i → r i j<r i (j+1))(hp:∀i,r i (num i)=r i 0+1)
    (hMarks:∀i x,x∈actualRealRayMarks hd c (M i) (RF i)↔∃j:Fin (num i),∃n:ℤ,x=r i j+n)
    (hDo:IsOpen Davo)(hY:IsOpen Y)
    (hGeo:∀i,¬A i⊆Periodic→ActualIslandContactGeometry hd c (A i) (M i) (W i) Davo Periodic (η i) (φ:=ψ i) (RF i))
    (hMsub:∀i,M i⊆Cusp)(hMtar:∀i,MapsTo (criticalIter d c) (M i) Cusp')
    (hSafe:MapsTo (criticalIter d c) (Z\Davo) Bad)
    {Q Q' T U:ℂ→ℂ}{k l e f:ℝ}{i j:ι}
    (E₀:Host hd c Y Z Periodic Davo A M W ψ ξ P h RF i Q k)
    (E₁:Host hd c Y Z Periodic Davo A M W ψ ξ P h RF j Q' l)
    (L:Lift Q Q' k l T U)
    {J K J' K':Set ℝ}(hJ:Convex ℝ J)(hK:Convex ℝ K)
    (α:ProperIdealPath k 0 e J K)(β:ProperIdealPath l 0 f J' K')
    (hβ:∀s∈Ioo (0:I) 1,T (α.path s)=β.path (unitInterval.symm s))
    (h₀:(α.path 0).re∈Ioo E₀.lo E₀.hi)(h₁:(β.path 0).re∈Ioo E₁.lo E₁.hi)
    (hNearSet:Ioo E₀.lo E₀.hi⊆J)
    (hFarSet:∀y∈Ioo E₁.lo E₁.hi,∃z:ℂ,z.re∈K∧z.im=e∧Tendsto U (𝓝[S l] (y:ℂ)) (𝓝 z))
    {p q:ℂ}(γ:Path p q)(hPhys:∀t∈Ioo (0:I) 1,Q (α.path t)=γ t)
    (hpK:p∈E₀.E.K)(hqK:q∈E₁.E.K)
    (hOut:∀t∈Ioo (0:I) 1,γ t∉Periodic)(hNo:∀t:I,γ t∉Cusp)
    (hObst:Obst=Periodic∪G)(hCG:Periodic∩G⊆Cusp)
    (hG:IsClosed G)(hGD:G∩Y⊆Davo)(hContact:∃v:I,γ v∈G)
    (hChoice:∀st∈actualContactGaps (γ.toContinuousMap ⁻¹'Obst),
      ActualAvoidingChoice (P:=P) (h:=h) (b:=bs) (paddedLo num r) (paddedHi num r)
        (fun i=>actualRealRayMarks hd c (M i) (RF i)) (criticalIter d c) (literalGap γ.toContinuousMap st) Bad Cusp'):
    ∃δ:ProperIdealPath k 0 e J K,(∀t∈Ioo (0:I) 1,Q (δ.path t)∈Davo)∧
      ∃H:C(I×I,ℂ),(∀t,H (0,t)=α.path t)∧(∀t,H (1,t)=δ.path t)∧
        (∀s,∀t∈Ioo (0:I) 1,H (s,t)∈S k)∧(∀s,(H (s,0)).re∈J∧(H (s,0)).im=0)∧
        ∀s,(H (s,1)).re∈K∧(H (s,1)).im=e:=by
  have hpC:p∈Periodic:=E₀.periodic hpK
  have hqC:q∈Periodic:=E₁.periodic hqK
  have hpNo:p∉M i:=fun hz=>hNo 0 (γ.source.symm ▸ hMsub i hz)
  have hqNo:q∉M j:=fun hz=>hNo 1 (γ.target.symm ▸ hMsub j hz)
  have hpG:p∉G:=fun hz=>hNo 0 (γ.source.symm ▸ hCG ⟨hpC,hz⟩)
  have hqG:q∉G:=fun hz=>hNo 1 (γ.target.symm ▸ hCG ⟨hqC,hz⟩)
  have hTimes:=actual_AL_augmented_contact_gaps hObst hCG γ.toContinuousMap
    (by change γ 0∈Periodic;rw[γ.source];exact hpC)
    (by change γ 1∈Periodic;rw[γ.target];exact hqC) hOut hNo
  have hs(t:I)(ht:t∈Ioo (0:I) 1):unitInterval.symm t∈Ioo (0:I) 1:=by
    change 0<1-(t:ℝ)∧1-(t:ℝ)<1
    exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have hPhysRev(t:I)(ht:t∈Ioo (0:I) 1):Q' (β.path t)=γ.symm t:=by
    have he:=hβ (unitInterval.symm t) (hs t ht)
    rw[unitInterval.symm_symm] at he
    rw[←he,L.c _ (α.interior _ (hs t ht))]
    exact hPhys _ (hs t ht)
  obtain ⟨δ,_,_,hAvoid,hHom⟩:=actual_AL_first_last_splice_preserves_endpoint_predicates hY E₀.E.C.af hJ hK α γ hPhys hG hDo hGD hpG hqG hContact
    (fun _=>True) (fun _=>True)
    (fun s hsi hsG hNone=>by
      obtain ⟨old,coarse,hOld,hCoarse,hOldPhys⟩:=actual_original_affine_prefix α γ hPhys hsi (hPhys s hsi)
      have ch:=hChoice (0,s) (hTimes.1 s hsi hsG hNone)
      rw[←hOld] at ch
      obtain ⟨y,hy,ζ,hζ⟩:=actual_AL_periodic_contact_gap_all_cases hd hc HS F RF EF hA hDis hAF hZA num r hr hp hMarks
        i E₀.E E₀.eqRF E₀.eqW E₀.eqψ E₀.fan E₀.periodic E₀.avoiding hDo hGeo hMtar hSafe
        E₀.consecutive E₀.ordered E₀.short h₀ old coarse hpK hpNo (by change Q (α.path s)∉Periodic;rw[hPhys s hsi];exact hOut s hsi)
        hCoarse hOldPhys ch
      exact ⟨(y:ℂ),by simpa using hNearSet hy,by simp,trivial,ζ,hζ⟩)
    (fun t hti htG hNone=>by
      have htR:=hs t hti
      have hRevAt:β.path (unitInterval.symm t)=T (α.path t):=(hβ t hti).symm
      obtain ⟨old,coarse,hOld,hCoarse,hOldPhys⟩:=actual_original_affine_prefix β γ.symm hPhysRev htR (hPhysRev _ htR)
      have ch:=hChoice (t,1) (hTimes.2.1 t hti htG hNone)
      have chRev:=actual_AL_reverse_gap_choice HS (paddedLo num r) (paddedHi num r)
        (fun i=>actualRealRayMarks hd c (M i) (RF i)) (criticalIter d c) _ ch
      rw[actual_reverse_suffix_affine_map] at chRev
      have hMap:reversePhysical γ.toContinuousMap=γ.symm.toContinuousMap:=rfl
      rw[hMap,←hOld] at chRev
      obtain ⟨y,hy,ζ,hζ⟩:=actual_AL_periodic_contact_gap_all_cases hd hc HS F RF EF hA hDis hAF hZA num r hr hp hMarks
        j E₁.E E₁.eqRF E₁.eqW E₁.eqψ E₁.fan E₁.periodic E₁.avoiding hDo hGeo hMtar hSafe
        E₁.consecutive E₁.ordered E₁.short h₁ old coarse hqK hqNo
        (by change Q' (β.path (unitInterval.symm t))∉Periodic;rw[hRevAt,L.c _ (α.interior _ hti),hPhys t hti];exact hOut t hti)
        hCoarse hOldPhys chRev
      obtain ⟨z,hz,hze,hLim⟩:=hFarSet y hy
      let b:S k:=⟨α.path t,α.interior t hti⟩
      let ζ':Path (y:ℂ) (T b):=ζ.cast rfl hRevAt.symm
      have hζ':∀v:I,0<v→ζ' v∈S l∧Q' (ζ' v)∈Davo:=fun v hv=>by simpa[ζ'] using hζ v hv
      obtain ⟨τ,hτ⟩:=actual_reverse_prefix_avoiding_suffix L b ζ' hζ' hLim
      exact ⟨z,hz,hze,trivial,τ,hτ⟩)
    (fun s t hsi hti hst hsG htG hNone=>by
      let g:=literalGap γ.toContinuousMap (s,t)
      let γ₀:=actual_strip_subpath α.path hst.le (fun v hv=>α.interior v ⟨hsi.1.trans_le hv.1,hv.2.trans_lt hti.2⟩)
      have hg(v:I):g v=Q (γ₀ v):=by
        change γ (Icc.convexComb s t v)=Q (α.path (Icc.convexComb s t v))
        exact (hPhys _ ⟨hsi.1.trans_le (Icc.le_convexComb hst.le v),(Icc.convexComb_le hst.le v).trans_lt hti.2⟩).symm
      exact actual_AL_internal_selected_gap hd HS RF EF hA hAF hZA num r hr hp hMarks hY E₀.E.ZY hDo hGeo hSafe E₀.E.C.af
        γ₀ g hg (by change Q (α.path s)∉Periodic;rw[hPhys s hsi];exact hOut _ hsi)
        (by change Q (α.path t)∉Periodic;rw[hPhys t hti];exact hOut _ hti)
        (hChoice (s,t) (hTimes.2.2.1 s t hsi hti hst hsG htG hNone)))
  exact ⟨δ,hAvoid,hHom⟩

end GeneralMultibrot.ActualALAllContactSplice

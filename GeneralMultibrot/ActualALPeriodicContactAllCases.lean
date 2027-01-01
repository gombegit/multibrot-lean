/- AL6.3 all actual FIRST-contact gap cases. A literal source
side-trivial/hop from periodic material to nonperiodic contact
is forced into the genuine attached fan and exact physical
boundary hop. Otherwise the invariant registry has already
selected the same aligned proper essential inverse. The actual
fine near island index is forced by the original physical
periodic point, not separately selected in either case. -/
module
public import GeneralMultibrot.ActualALGapRegistrySelection
public import GeneralMultibrot.ActualALPeriodicEndpointSlide
public import GeneralMultibrot.ActualALCertifiedFanHopPrefix
public import GeneralMultibrot.ActualALSelectedGapPrefix

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualALPeriodicEndCase
open GeneralMultibrot.ActualALPeriodicEndpointSlide GeneralMultibrot.ActualALGapRegistrySelection
open GeneralMultibrot.ActualALRelativeFanCertifiedMark GeneralMultibrot.ActualALCertifiedFanHopPrefix
open GeneralMultibrot.ActualALSelectedEssentialGap GeneralMultibrot.ActualALSelectedGapPrefix
open GeneralMultibrot.ActualALInvariantInternalAllCases
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.CanonicalActualConsecutivePaddedMarks
open GeneralMultibrot.CanonicalActualIntrinsicEndIndices
noncomputable section
namespace GeneralMultibrot.ActualALPeriodicContactAllCases
set_option maxHeartbeats 2900000

/-- The actual near inverse island is either exactly periodic,
or the full certified attached critical fan. The auxiliary
forbidden trace may be the original selected vertical or, in
a disjoint foreign host, the true dummy old divider ray with
the whole neighborhood contained in the original avoiding
domain. No fake tip/circle data. -/
def CertifiedFanCase {d:ℕ}(hd:2≤d){c:ℂ}{Y Z A M':Set ℂ}{P Q:ℂ→ℂ}{h k:ℝ}{ξ:ℂ→ℂ}
    (E:Endpoint hd c Y Z A M' P Q h k ξ):Prop:=
  A=E.K∨∃G:Fin (d-1)→Set ℂ,∃tip:Fin (d-1)→ℂ,
    Nonempty (CertifiedRelativeFan hd c E.K A M' E.W G tip E.η (ψ:=E.ψ) E.RF)∧
      (∀i,tip i∉E.M)∧Continuous E.η∧E.η 0∈E.K∧∀t∈Ioc (0:ℝ) 1,E.η t∉A

theorem actual_AL_periodic_contact_gap_all_cases {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {ι:Type*}{Y Z Periodic Davo Bad Cusp:Set ℂ}{A M W:ι→Set ℂ}
    {ψ ξ:ι→ℂ→ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (HS:Sys Z (fun i=>𝓝ˢ (A i)) P h)
    (F:∀i,UniversalEnd Z (𝓝ˢ (A i)) (ξ i) (P i) (h i))
    (RF:∀i,ReflectedOrdinaryEnd (ξ i) (P i) (h i))
    (EF:∀i,ExteriorPair (A i) (ψ i) (ξ i))
    (hA:∀i,IsCompact (A i))(hDis:Pairwise (Disjoint on A))
    (hAF:∀i,A i⊆filledJuliaSet d c)(hZA:∀i,Z⊆(A i)ᶜ)
    {bs:ℕ}(num:ι→ℕ)(r:ι→ℕ→ℝ)
    (hr:∀(i:ι)(j:ℕ),j<num i → r i j<r i (j+1))(hp:∀i,r i (num i)=r i 0+1)
    (hMarks:∀i x,x∈actualRealRayMarks hd c (M i) (RF i)↔∃j:Fin (num i),∃n:ℤ,x=r i j+n)
    {Q:ℂ→ℂ}{k:ℝ}(e₀:ι)(E:Endpoint hd c Y Z (A e₀) (M e₀) (P e₀) Q (h e₀) k (ξ e₀))
    (hRF:E.RF=RF e₀)(hW:E.W=W e₀)(hψ:E.ψ=ψ e₀)
    (hCase:CertifiedFanCase hd E)(hKP:E.K⊆Periodic)
    (hAvoidSub:(E.O\E.K)\(E.η '' Icc 0 1)⊆Davo)
    (hDo:IsOpen Davo){η:ι→ℝ→ℂ}
    (hGeo:∀i,¬ A i⊆Periodic→ActualIslandContactGeometry hd c (A i) (M i) (W i) Davo Periodic (η i) (φ:=ψ i) (RF i))
    (hMtar:∀i,MapsTo (criticalIter d c) (M i) Cusp)
    (hSafe:MapsTo (criticalIter d c) (Z\Davo) Bad)
    {a b x:ℝ}
    (hC:a∈actualRealRayMarks hd c E.M E.RC∧b∈actualRealRayMarks hd c E.M E.RC∧Disjoint (actualRealRayMarks hd c E.M E.RC) (Ioo a b))
    (hab:a<b)(hb1:b<a+1)(hx:x∈Ioo a b)
    {p:ℂ}{cEnd:S k}(old:Path p (Q cEnd))(coarse:Path (x:ℂ) (cEnd:ℂ))
    (hpK:p∈E.K)(hpNo:p∉M e₀)(hEndNo:Q cEnd∉Periodic)
    (hCoarse':∀v:I,0 < v → coarse v∈S k)
    (hOldCoarse:∀v∈Ioo (0:I) 1,Q (coarse v)=old v)
    (hChoice:ActualAvoidingChoice (P:=P) (h:=h) (b:=bs) (paddedLo num r) (paddedHi num r)
      (fun i=>actualRealRayMarks hd c (M i) (RF i)) (criticalIter d c) old.toContinuousMap Bad Cusp):
    ∃y∈Ioo a b,∃ζ:Path (y:ℂ) (cEnd:ℂ),∀v:I,0 < v → ζ v∈S k∧Q (ζ v)∈Davo:=by
  have hpA:p∈A e₀:=E.Ksub hpK
  have hId(i:ι)(hi:p∈A i):i=e₀:=by
    by_contra he
    exact disjoint_left.mp (hDis he) hi hpA
  rcases hChoice with hHop|⟨δ,⟨D⟩,hδ₀,hδ₁,hAvoid⟩
  · obtain ⟨i,j,j',n,m,α,hα₀,hα₁,hα,hRel⟩:=hHop
    have hOld0:=actual_literal_gap_start_mem (hA i) (HS.af i) α old.toContinuousMap hα
    have he:i=e₀:=hId i (by simpa using hOld0)
    subst i
    have hOld1:=actual_literal_peripheral_gap_finish_mem (hA e₀) (HS.af e₀) α old.toContinuousMap hα
    have hEnd:Q cEnd∈A e₀\E.K:=⟨by simpa using hOld1,fun he=>hEndNo (hKP he)⟩
    rcases hCase with hEq|⟨G₀,tip,⟨G⟩,hTipM,hη,hη0,hηout⟩
    · exact False.elim (hEnd.2 (hEq ▸ hEnd.1))
    have hA₀:=actual_padded_interval_consecutive num r hr hp hMarks hα₀
    have hA₁:=actual_padded_interval_consecutive num r hr hp hMarks hα₁
    have hA₀':paddedLo num r e₀ j+n∈actualRealRayMarks hd c (M e₀) E.RF∧
        paddedHi num r e₀ j+n∈actualRealRayMarks hd c (M e₀) E.RF∧Disjoint (actualRealRayMarks hd c (M e₀) E.RF)
          (Ioo (paddedLo num r e₀ j+n) (paddedHi num r e₀ j+n)):=by
      rw[hRF];exact ⟨hA₀.1,hA₀.2.1,hA₀.2.2.symm⟩
    have hA₁':paddedLo num r e₀ j'+m∈actualRealRayMarks hd c (M e₀) E.RF∧
        paddedHi num r e₀ j'+m∈actualRealRayMarks hd c (M e₀) E.RF∧Disjoint (actualRealRayMarks hd c (M e₀) E.RF)
          (Ioo (paddedLo num r e₀ j'+m) (paddedHi num r e₀ j'+m)):=by
      rw[hRF];exact ⟨hA₁.1,hA₁.2.1,hA₁.2.2.symm⟩
    obtain ⟨y,hy,ζ,hζ⟩:=actual_AL_certified_fan_hop_prefix hd hc E.Oopen E.Osc E.Obounded E.AO E.YK E.ZA E.ZY E.OY E.OZ
      E.EC E.EF E.C E.F E.RC E.RF G E.MK E.MM hTipM E.finiteRays E.nonemptyRays E.occupied hη hη0 hηout
      hC hA₀' hA₁' hab hb1 hx α hα₀ hα₁ hRel old coarse hpK hpNo hEnd hCoarse'
      (fun v hv=>(hα v hv).symm) hOldCoarse
    exact ⟨y,hy,ζ,fun v hv=>⟨(hζ v hv).1,hAvoidSub (hζ v hv).2⟩⟩
  · have hOld0:=actual_literal_gap_start_mem (hA D.near) (HS.af D.near) D.α old.toContinuousMap D.physicalOrig
    have he:D.near=e₀:=hId _ (by simpa using hOld0)
    subst e₀
    have hCase':ActualPeriodicEndCase hd c E.K (A D.near) (M D.near) (W D.near) E.η
      (ψ:=ψ D.near) (RF D.near) p:=by
      rw[←hW,←hψ,←hRF]
      exact E.periodicCase p hpK hpNo
    have hFGeo:¬ A D.far⊆Periodic:=by
      intro hh
      have hT:∀v∈Ioo (0:I) 1,P D.far (D.T (D.α.path v))=old v:=
        fun v hv=>(D.lift.c _ (D.α.interior v hv)).trans (D.physicalOrig v hv)
      have hP:Tendsto (P D.far∘D.T∘(actualProperPath D.α).extend) (𝓝[<] (1:ℝ)) (𝓝 (Q cEnd)):=by
        have hp:=old.continuous_extend.continuousAt.tendsto (x:=(1:ℝ))
        rw [Path.extend_one] at hp
        refine (hp.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
        rw [Function.comp_apply,Function.comp_apply,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
        exact (hT _ ht).symm
      exact hEndNo (hh (actual_completed_low_limit_mem_island (hA D.far) (HS.af D.far) (by simp) D.αfar hP))
    exact actual_AL_selected_essential_gap_prefix hd hc HS F RF EF hA hAF hZA old.toContinuousMap δ D E.Kcompact E.Knonempty
      E.Kfilled E.Ksub E.Oopen E.Osc E.Obounded E.AO E.YK E.ZY E.OY E.OZ E.EC E.C E.RC E.MK E.MM E.finiteRays
      E.nonemptyRays E.occupied hC hab hb1 hx old coarse hpK hCase'
      (fun _=>rfl) hCoarse' hOldCoarse hEndNo hDo (hGeo _ hFGeo) (hMtar _) (hMtar _) hδ₀ hδ₁ hSafe hAvoid

end GeneralMultibrot.ActualALPeriodicContactAllCases

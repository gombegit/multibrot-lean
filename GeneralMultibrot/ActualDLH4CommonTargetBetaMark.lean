/- The canonical reference target lower mark is genuinely common
to two relative depths. Their physical target paths need not be
literal equal: if they approach the same old cut contact through
one true physical attachment and meet the SAME exact lifted
beta, then the whole-component attachment limit is unique.
No finite-sheet endpoint or modulo-integer comparison. -/
module
public import GeneralMultibrot.ActualDLPhysicalContactLabel
public import GeneralMultibrot.ActualDLH4ProjectedWholeHalfOldLine
@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment

theorem actual_H4_same_beta_attachment_lower_mark {U K T:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(A:RingCoordinates U K)
    (R:ReflectedOrdinaryEnd A.theta A.P A.h)
    (B:PhysicalAttachment T K (U\K))
    {β w:ℂ}(hβ:β∈B.B∩(T\K))(hw:w∈S A.h)(hPw:A.P w=β)
    (Γ₀ Γ₁:Path B.p β)
    (hΓ₀:∀t:I,0<t→Γ₀ t∈B.B)(hΓ₁:∀t:I,0<t→Γ₁ t∈B.B)
    {g₀ g₁:I→ℂ}(gc₀:ContinuousOn g₀ (Ioc (0:I) 1))(gc₁:ContinuousOn g₁ (Ioc (0:I) 1))
    (hg₀:∀t:I,0<t → g₀ t∈S A.h∧A.P (g₀ t)=Γ₀ t)
    (hg₁:∀t:I,0<t → g₁ t∈S A.h∧A.P (g₁ t)=Γ₁ t)
    (hPin₀:g₀ 1=w)(hPin₁:g₁ 1=w)
    {x₀ x₁:ℝ}
    (hL₀:Tendsto (fun t:ℝ=>g₀ (Set.projIcc 0 1 zero_le_one t)) (𝓝[>] (0:ℝ)) (𝓝 (x₀:ℂ)))
    (hL₁:Tendsto (fun t:ℝ=>g₁ (Set.projIcc 0 1 zero_le_one t)) (𝓝[>] (0:ℝ)) (𝓝 (x₁:ℂ))):
    x₀=x₁:=by
  obtain ⟨D,hDB,hD0,hReg⟩:=actual_lifted_attachment_exists A.exteriorPair hK
    (hU.sdiff hK.isClosed) (fun _ hz=>hz.2) A.chart.af R A.fibers B hw (hPw.symm ▸ hβ)
  have hOne (Γ:Path B.p β)(hΓ:∀t:I,0<t→Γ t∈B.B)
      {g:I→ℂ}(gc:ContinuousOn g (Ioc (0:I) 1))
      (hg:∀t:I,0<t→ g t∈S A.h∧A.P (g t)=Γ t)
      (hPin:g 1=w){x:ℝ}
      (hL:Tendsto (fun t:ℝ=>g (Set.projIcc 0 1 zero_le_one t)) (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ))):D.mark=x:=by
    have hBΓ(t:I)(ht:0<t):Γ t∈D.sector.B:=hDB.symm ▸ hΓ t ht
    have hStart:D.L (Γ 1)=g 1:=by
      rw [Γ.target,←hPw,hPin,←hD0]
      exact D.pin
    have hEq:∀t∈Ioc (0:I) 1,D.L (Γ t)=g t:=
      A.chart.af.uniq isPreconnected_Ioc
        (D.cont.comp Γ.continuous.continuousOn (fun t ht=>hBΓ t ht.1)) gc
        (fun t ht=>D.maps (hBΓ t ht.1))
        (fun t ht=>(D.proj _ (hBΓ t ht.1)).trans (hg t ht.1).2.symm)
        (show (1:I)∈Ioc (0:I) 1 from ⟨by norm_num,le_rfl⟩) hStart
    have hΓL:Tendsto Γ.extend (𝓝[>] (0:ℝ)) (𝓝[D.sector.B] D.sector.p):=by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · rw [hDB]
        simpa using Γ.continuous_extend.continuousAt.tendsto.mono_left
          (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
      · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
        rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
        exact hBΓ _ ht.1
    have hLim: Tendsto (D.L∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (D.mark:ℂ)):=
      (D.realLimit.comp hΓL).mono_right nhdsWithin_le_nhds
    have hAgree:(D.L∘Γ.extend)=ᶠ[𝓝[>] (0:ℝ)] (fun t:ℝ=>g (Set.projIcc 0 1 zero_le_one t)):=by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      rw [Function.comp_apply,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,projIcc_of_mem _ ⟨ht.1.le,ht.2.le⟩]
      exact hEq _ ⟨ht.1,ht.2.le⟩
    exact Complex.ofReal_injective (tendsto_nhds_unique (hLim.congr' hAgree) hL)
  exact (hOne Γ₀ hΓ₀ gc₀ hg₀ hPin₀ hL₀).symm.trans (hOne Γ₁ hΓ₁ gc₁ hg₁ hPin₁ hL₁)

theorem actual_H4_common_canonical_target_reference_mark {κ:Type*}
    {Y U K T:Set ℂ}{M:κ→Filter ℂ}{Q:κ→ℂ→ℂ}{k:κ→ℝ}
    (HT:Sys Y M Q k)(b:Arc Q k)(hU:IsOpen U)(hK:IsCompact K)
    (A:RingCoordinates U K)(R:ReflectedOrdinaryEnd A.theta A.P A.h)
    (D:PhysicalAttachment T K (U\K))
    {rho:ℂ→ℂ}(E:EndTransport (Q b.e) A.P rho (k b.e) A.h)
    (ζ₀ ζ₁:ProperIdealPath (k b.e) 0 (k b.e) univ b.J)
    {β:ℂ}(hβ:β∈D.B∩(T\K))
    (Γ₀ Γ₁:Path D.p β)
    (hΓ₀:∀t:I,0<t→Γ₀ t∈D.B)(hΓ₁:∀t:I,0<t→Γ₁ t∈D.B)
    (hP₀:∀t:I,0<t → rho (Q b.e (ζ₀.path (H4half t)))=Γ₀ t)
    (hP₁:∀t:I,0<t → rho (Q b.e (ζ₁.path (H4half t)))=Γ₁ t)
    (hβpin:ζ₀.path (H4half 1)=ζ₁.path (H4half 1)):
    (ζ₀.path 0).re=(ζ₁.path 0).re:=by
  let g (ζ:ProperIdealPath (k b.e) 0 (k b.e) univ b.J)(t:I):ℂ:=E.T (ζ.path (H4half t))
  have hm (ζ:ProperIdealPath (k b.e) 0 (k b.e) univ b.J):MapsTo (fun t:I=>ζ.path (H4half t))
      (Ioc (0:I) 1) (S (k b.e)):=fun t ht=>ζ.interior _ (H4half_inner t ht.1)
  have gc(ζ:ProperIdealPath (k b.e) 0 (k b.e) univ b.J):ContinuousOn (g ζ) (Ioc (0:I) 1):=
    E.d.continuousOn.comp (ζ.path.continuous.comp H4half_cont).continuousOn (hm ζ)
  have hPhys(ζ:ProperIdealPath (k b.e) 0 (k b.e) univ b.J)(Γ:Path D.p β)
      (hP:∀t:I,0<t → rho (Q b.e (ζ.path (H4half t)))=Γ t):
      ∀t:I,0<t→ g ζ t∈S A.h∧A.P (g ζ t)=Γ t:=by
    intro t ht
    have h:=hm ζ (show t∈Ioc (0:I) 1 from ⟨ht,t.2.2⟩)
    exact ⟨E.m h,(E.c _ h).trans (hP t ht)⟩
  have hLow(ζ:ProperIdealPath (k b.e) 0 (k b.e) univ b.J):
      Tendsto (fun t:ℝ=>g ζ (Set.projIcc 0 1 zero_le_one t)) (𝓝[>] (0:ℝ))
        (𝓝 (E.k (ζ.path 0).re:ℂ)):=by
    obtain ⟨v,zc,zm,zlo,zhi⟩:=actual_H4_proper_marked_limits HT b ζ
    have hLim:Tendsto (fun t:ℝ=>ζ.path (H4half (Set.projIcc 0 1 zero_le_one t)))
        (𝓝[>] (0:ℝ)) (𝓝[S (k b.e)] ((ζ.path 0).re:ℂ)):=by
      apply (zlo.comp actual_H4_half_tendsto).congr
      intro t
      exact Path.extend_apply (actualProperPath ζ) (H4half (Set.projIcc 0 1 zero_le_one t)).2
    exact (E.low _).comp hLim
  have he:=hPhys ζ₀ Γ₀ hP₀ 1 (by norm_num)
  apply E.km.injective
  exact actual_H4_same_beta_attachment_lower_mark hU hK A R D hβ he.1
    (he.2.trans Γ₀.target) Γ₀ Γ₁ hΓ₀ hΓ₁ (gc ζ₀) (gc ζ₁) (hPhys ζ₀ Γ₀ hP₀) (hPhys ζ₁ Γ₁ hP₁)
    rfl (by dsimp [g];rw [←hβpin]) (hLow ζ₀) (hLow ζ₁)

end GeneralMultibrot.ActualDLRealAttachment

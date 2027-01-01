/- Actual global selected proper reference paths determine a
single exact old attachment line. The local one-hole attachment
lift is chosen at one actual positive source reference point;
both genuinely marked global lifts meet at the same divider.
No prescribed local deck or angular identification is assumed. -/
module
public import GeneralMultibrot.ActualDLReferenceAttachedLine
public import GeneralMultibrot.ActualDLH4InitialMark

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1900000

/-- Two actual global lifts of whole physical references to the
same selected divider are enough to identify their exact common
old real line. One of the references begins at the physical new
zero marker, away from the old bush; the other begins at the old
contact. The actual old inclusion can project an embedded sewn
cap rather than the identity in the original plane. -/
theorem actual_H4_global_reference_attachment_line_raw {U K T Y:Set ℂ}{N:Filter ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(A:RingCoordinates U K)
    (R:ReflectedOrdinaryEnd A.theta A.P A.h)
    (B:PhysicalAttachment T K (U\K))
    {P f:ℂ → ℂ}{h:ℝ}(H:AF Y N P h)(E:EndTransport A.P P f A.h h)
    {v a:ℂ}(hv:v∈B.B∩(T\K))
    (Γ:Path B.p a)(Λ:Path v a)
    (hΓ:∀t:I,0<t → Γ t∈B.B)(hΛ:∀t:I,Λ t∈B.B)
    {u:ℝ}{γ:I→ℂ}(γc:ContinuousOn γ (Ioc (0:I) 1))
    (hγL:Tendsto (fun t:ℝ=>γ (Set.projIcc 0 1 zero_le_one t)) (𝓝[>] (0:ℝ)) (𝓝 (u:ℂ)))
    {lp:I → ℂ}(lpc:ContinuousOn lp (Ioc (0:I) 1))
    (hγ:∀t:I,0<t → γ t∈S h ∧ P (γ t)=f (Γ t))
    (hlp:∀t:I,0<t → lp t∈S h ∧ P (lp t)=f (Λ t))
    (hPin:γ 1=lp 1)
    {t₀:I}(ht₀:0<t₀){z₀:ℂ}(hz₀:z₀∈S A.h)(hProj:A.P z₀=Λ t₀)
    (hSeed:E.T z₀=lp t₀):
    ∃x:ℝ,∃w:ℂ,E.k x=u ∧ MixedContactLabel (T:=T) A R x w∧
      A.P w=v ∧ w∈S A.h ∧ Tendsto (fun t:ℝ=>lp (Set.projIcc 0 1 zero_le_one t))
        (𝓝[>] (0:ℝ)) (𝓝 (E.T w)):=by
  obtain ⟨L,Lc,Lm,Lp,L₀,_⟩:=actual_sector_component_lift A.chart.af
    (hU.sdiff hK.isClosed) B.openB B.simplyB B.m hz₀ (hProj.symm ▸ hΛ t₀)
  let w:=L v
  have hw:w∈S A.h:=Lm hv.1
  have hPw:A.P w=v:=Lp _ hv.1
  obtain ⟨D,hDB,hD0,hDr⟩:=actual_lifted_attachment_exists A.exteriorPair hK
    (hU.sdiff hK.isClosed) (fun _ hz=>hz.2) A.chart.af R A.fibers B hw (hPw.symm ▸ hv)
  have hPinD:D.L v=w:=by
    rw [←hPw,←hD0];exact D.pin
  have hEq:∀z∈B.B,D.L z=L z:=A.chart.af.uniq
    B.simplyB.isPathConnected.isConnected.isPreconnected
    (hDB ▸ D.cont) Lc (hDB ▸ D.maps)
    (fun z hz=>(D.proj _ (hDB.symm ▸ hz)).trans (Lp _ hz).symm)
    hv.1 hPinD
  have hΓD(t:I)(ht:0<t):Γ t∈D.sector.B:=hDB.symm ▸ hΓ t ht
  have hΛD(t:I):Λ t∈D.sector.B:=hDB.symm ▸ hΛ t
  have hSourceEq:∀t∈Ioc (0:I) 1,E.T (D.L (Λ t))=lp t:=H.uniq isPreconnected_Ioc
    (E.d.continuousOn.comp (D.cont.comp Λ.continuous.continuousOn
      (fun t _=>hΛD t)) (fun t _=>D.maps (hΛD t))) lpc
    (fun t _=>E.m (D.maps (hΛD t)))
    (fun t ht=>by rw [E.c _ (D.maps (hΛD t)),D.proj _ (hΛD t)];exact (hlp t ht.1).2.symm)
    (show t₀∈Ioc (0:I) 1 from ⟨ht₀,t₀.2.2⟩)
    (by rw [hEq _ (hΛ t₀),←hProj,L₀,hSeed])
  have hTargetEq:∀t∈Ioc (0:I) 1,E.T (D.L (Γ t))=γ t:=H.uniq isPreconnected_Ioc
    (E.d.continuousOn.comp (D.cont.comp Γ.continuous.continuousOn
      (fun t ht=>hΓD t ht.1)) (fun t ht=>D.maps (hΓD t ht.1))) γc
    (fun t ht=>E.m (D.maps (hΓD t ht.1)))
    (fun t ht=>by rw [E.c _ (D.maps (hΓD t ht.1)),D.proj _ (hΓD t ht.1)];exact (hγ t ht.1).2.symm)
    (show (1:I)∈Ioc (0:I) 1 from ⟨by norm_num,le_rfl⟩)
    (by rw [Γ.target,←Λ.target,hSourceEq _ ⟨by norm_num,le_rfl⟩,hPin])
  have hΓL:Tendsto Γ.extend (𝓝[>] (0:ℝ)) (𝓝[D.sector.B] D.sector.p):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · rw [hDB]
      simpa using Γ.continuous_extend.continuousAt.tendsto.mono_left
        (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with u hu
      rw [Path.extend_apply _ ⟨hu.1.le,hu.2.le⟩]
      exact hΓD _ hu.1
  have hMark:Tendsto (fun t:ℝ=>E.T (D.L (Γ.extend t))) (𝓝[>] (0:ℝ))
      (𝓝 (E.k D.mark:ℂ)):=(E.low _).comp (D.realLimit.comp hΓL)
  have hEqF:(fun t:ℝ=>E.T (D.L (Γ.extend t)))=ᶠ[𝓝[>] (0:ℝ)]
      (fun t:ℝ=>γ (Set.projIcc 0 1 zero_le_one t)):=by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    rw [projIcc_of_mem _ (show t∈Icc (0:ℝ) 1 from ⟨ht.1.le,ht.2.le⟩)]
    exact hTargetEq _ ⟨ht.1,ht.2.le⟩
  have hReal:E.k D.mark=u:=Complex.ofReal_injective (tendsto_nhds_unique (hMark.congr' hEqF) hγL)
  have hSourceL:Tendsto (fun t:ℝ=>E.T (D.L (Λ.extend t))) (𝓝[>] (0:ℝ)) (𝓝 (E.T w)):=by
    have hΛL:Tendsto Λ.extend (𝓝[>] (0:ℝ)) (𝓝 v):=by
      simpa using Λ.continuous_extend.continuousAt.tendsto.mono_left
        (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    have hDL:Tendsto D.L (𝓝 v) (𝓝 w):=by
      change Tendsto D.L (𝓝 v) (𝓝 (L v))
      rw [←hEq _ hv.1]
      exact (D.cont.continuousAt (D.sector.openB.mem_nhds (hDB.symm ▸ hv.1))).tendsto
    exact (E.d.continuousOn.continuousAt ((CanonicalQuadCore.isOpen_S _).mem_nhds hw)).tendsto.comp
      (hDL.comp hΛL)
  have hSourceF:(fun t:ℝ=>E.T (D.L (Λ.extend t)))=ᶠ[𝓝[>] (0:ℝ)]
      (fun t:ℝ=>lp (Set.projIcc 0 1 zero_le_one t)):=by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    have he:Set.projIcc 0 1 zero_le_one t=(⟨t,ht.1.le,ht.2.le⟩:I):=projIcc_of_mem _ ⟨ht.1.le,ht.2.le⟩
    rw [he]
    exact hSourceEq _ ⟨ht.1,ht.2.le⟩
  exact ⟨D.mark,w,hReal,Or.inr ⟨D,hw,hPw.symm ▸ hv.2,hDr,rfl⟩,hPw,hw,hSourceL.congr' hSourceF⟩

end GeneralMultibrot.ActualDLRealAttachment

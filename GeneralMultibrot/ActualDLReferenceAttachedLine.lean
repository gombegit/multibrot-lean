/- Exact same old real attachment line for the two genuine
reference approaches. The new zero-bin reference starts in the
actual old-complement attachment component, the old reference
starts at its actual contact, and their selected old strip
lifts meet at the same physical divider. Whole-sector lift
uniqueness and its real ideal limit force the exact real mark,
not merely the circular phase. -/
module
public import GeneralMultibrot.ActualDLPhysicalContactLabel
public import GeneralMultibrot.ActualDLH4InitialMark

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1900000

/-- True attached old-strip starting point and its ideal lower
reference, pinned at a single actual common lifted divider. -/
theorem actual_H4_reference_same_attachment_line {U K T:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(A:RingCoordinates U K)
    (R:ReflectedOrdinaryEnd A.theta A.P A.h)
    (B:PhysicalAttachment T K (U\K))
    {v a:ℂ}(hv:v∈B.B∩(T\K))
    (Γ:Path B.p a)(Λ:Path v a)
    (hΓ:∀t:I,0<t→Γ t∈B.B)(hΛ:∀t:I,Λ t∈B.B)
    {x:ℝ}{w z:ℂ}(hw:w∈S A.h)(hP:A.P w=v)
    (γ:Path (x:ℂ) z)(lp:Path w z)
    (hγ:∀t:I,0<t→γ t∈S A.h∧A.P (γ t)=Γ t)
    (hl:∀t:I,lp t∈S A.h∧A.P (lp t)=Λ t):
    MixedContactLabel (T:=T) A R x w:=by
  obtain ⟨D,hDB,hD0,hDregion⟩:=actual_lifted_attachment_exists A.exteriorPair hK
    (hU.sdiff hK.isClosed) (fun _ hz=>hz.2) A.chart.af R A.fibers B hw (hP.symm ▸ hv)
  have hlB(t:I):Λ t∈D.sector.B:=hDB.symm ▸ hΛ t
  have hγB(t:I)(ht:0<t):Γ t∈D.sector.B:=hDB.symm ▸ hΓ t ht
  have hL0:D.L (Λ 0)=w:=by
    rw [Λ.source,←hP,←hD0]
    exact D.pin
  have hlEq:∀t∈(univ:Set I),D.L (Λ t)=lp t:=A.chart.af.uniq isPreconnected_univ
    (D.cont.comp_continuous Λ.continuous hlB).continuousOn lp.continuous.continuousOn
    (fun t _=>D.maps (hlB t)) (fun t _=>(D.proj _ (hlB t)).trans (hl t).2.symm)
    (mem_univ (0:I)) (hL0.trans lp.source.symm)
  have hL1:D.L (Γ 1)=γ 1:=by
    rw [Γ.target,←Λ.target,hlEq _ (mem_univ (1:I)),lp.target,γ.target]
  have hγEq:∀t∈Ioc (0:I) 1,D.L (Γ t)=γ t:=A.chart.af.uniq isPreconnected_Ioc
    (D.cont.comp Γ.continuous.continuousOn (fun t ht=>hγB t ht.1)) γ.continuous.continuousOn
    (fun t ht=>D.maps (hγB t ht.1)) (fun t ht=>(D.proj _ (hγB t ht.1)).trans (hγ t ht.1).2.symm)
    (show (1:I)∈Ioc (0:I) 1 from ⟨by norm_num,le_rfl⟩) hL1
  have hΓL:Tendsto Γ.extend (𝓝[>] (0:ℝ)) (𝓝[D.sector.B] D.sector.p):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · rw [hDB]
      simpa using Γ.continuous_extend.continuousAt.tendsto.mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with u hu
      rw [Path.extend_apply _ ⟨hu.1.le,hu.2.le⟩]
      exact hγB _ hu.1
  have hLim:=((D.realLimit.comp hΓL).mono_right nhdsWithin_le_nhds)
  have hγL:Tendsto γ.extend (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)):=by
    simpa using γ.continuous_extend.continuousAt.tendsto.mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  have hEqF:(D.L∘Γ.extend)=ᶠ[𝓝[>] (0:ℝ)] γ.extend:=by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with u hu
    change D.L (Γ.extend u)=γ.extend u
    rw [Path.extend_apply _ ⟨hu.1.le,hu.2.le⟩,Path.extend_apply _ ⟨hu.1.le,hu.2.le⟩]
    exact hγEq _ ⟨hu.1,hu.2.le⟩
  have he:(D.mark:ℂ)=(x:ℂ):=tendsto_nhds_unique (hLim.congr' hEqF) hγL
  exact Or.inr ⟨D,hw,hP.symm ▸ hv.2,hDregion,Complex.ofReal_injective he⟩

end GeneralMultibrot.ActualDLRealAttachment

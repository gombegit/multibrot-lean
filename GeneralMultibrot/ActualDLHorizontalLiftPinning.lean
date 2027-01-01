/-
Actual complete horizontal wave lift in the true source one-hole
strip, with exactly the original target real mark via degree-one
end transport. A continued lift may have nontrivial excursions;
one anchored integer deck pins the ENTIRE projected curve and
both endpoint limits. Actual physical a.e. landing is sufficient.
-/
module
public import GeneralMultibrot.ActualDLNestedImmersionEnd
public import GeneralMultibrot.ActualDLNestedRingLift
public import GeneralMultibrot.ActualDLPhysicalExcursionLimits
public import GeneralMultibrot.ActualPhysicalAnnularWidth

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualPhysicalAnnularWidth
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1500000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Exact horizontal complete lift. The original actual physical
Γ is carried by the actual immersion to the original target
strip path. After a single genuine integer deck alignment, the
source real endpoints map EXACTLY to the target real endpoints.
No global injectivity of the immersion is needed. -/
theorem actual_horizontal_complete_lift {U K V T:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(A:RingCoordinates U K)(B:RingCoordinates V T)
    (R:ReflectedOrdinaryEnd A.theta A.P A.h)
    {ι:ℂ→ℂ}(E:EndTransport A.P B.P ι A.h B.h)
    {p q:ℂ}(Γ:Path p q)(hp:p∈K)(hq:q∈K)
    (Γd:DifferentiableOn ℝ Γ.extend Ipar)
    (hΓ:∀t∈Ioo (0:I) 1,Γ t∈U\K)
    {η:ℝ→ℂ}(ηc:ContinuousOn η Ipar)(ηm:MapsTo η Ipar (S B.h))
    (ηP:∀t∈Ipar,B.P (η t)=ι (Γ.extend t))
    {a c:ℝ}(ha:Tendsto η (𝓝[>] (0:ℝ)) (𝓝 (a:ℂ)))
    (hc:Tendsto η (𝓝[<] (1:ℝ)) (𝓝 (c:ℂ))):
    ∃g:ℝ→ℂ,Continuous g∧DifferentiableOn ℝ g Ipar∧MapsTo g Ipar (S A.h)∧
      (∀t∈Ipar,A.P (g t)=Γ.extend t∧E.T (g t)=η t)∧
      ∃x y:ℝ,g 0=(x:ℂ)∧g 1=(y:ℂ)∧E.k x=a∧E.k y=c:=by
  have Γm:MapsTo Γ.extend Ipar (U\K):=by
    intro t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact hΓ _ ht
  obtain ⟨ζ,ζd,ζm,ζP⟩:=actual_AF_smooth_access_lift (hU.sdiff hK.isClosed) A.chart.af Γd Γm
  obtain ⟨x,y,hζ0,hζ1⟩:=actual_physical_excursion_new_real_limits hK A R Γ hp hq hΓ ζd.continuousOn ζm ζP
  let t₀:ℝ:=1/2
  have ht₀:t₀∈Ipar:=by constructor <;> norm_num [t₀]
  obtain ⟨n,hn⟩:=B.fibers _ (E.m (ζm ht₀)) _ (ηm ht₀)
    (by rw [E.c _ (ζm ht₀),ζP _ ht₀,ηP _ ht₀])
  let ζ':ℝ→ℂ:=fun t=>ζ t+n
  have ζ'd:DifferentiableOn ℝ ζ' Ipar:=ζd.add_const _
  have ζ'm:MapsTo ζ' Ipar (S A.h):=fun t ht=>CanonicalIdeal.add_mem (ζm ht) n
  have ζ'P:∀t∈Ipar,A.P (ζ' t)=Γ.extend t:=by
    intro t ht
    rw [show ζ' t=ζ t+n from rfl,A.chart.af.per (ζm ht) n,ζP _ ht]
  have ζ'η:∀t∈Ipar,E.T (ζ' t)=η t:=B.chart.af.uniq isPreconnected_Ioo
    (E.d.continuousOn.comp ζ'd.continuousOn ζ'm) ηc (E.m.comp ζ'm)
    (fun t ht=>by rw [E.c _ (ζ'm ht),ζ'P _ ht,ηP _ ht]) ht₀
    (by rw [show ζ' t₀=ζ t₀+n from rfl,actual_nested_lift_period_int E.per (ζ t₀) (ζm ht₀) n,hn])
  let x':ℝ:=x+n
  let y':ℝ:=y+n
  have hζ'0:Tendsto ζ' (𝓝[>] (0:ℝ)) (𝓝 (x':ℂ)):=by simpa [ζ',x'] using hζ0.add_const (n:ℂ)
  have hζ'1:Tendsto ζ' (𝓝[<] (1:ℝ)) (𝓝 (y':ℂ)):=by simpa [ζ',y'] using hζ1.add_const (n:ℂ)
  have hT₀:Tendsto (E.T∘ζ') (𝓝[>] (0:ℝ)) (𝓝 (E.k x':ℂ)):=(E.low x').comp
    (tendsto_nhdsWithin_iff.mpr ⟨hζ'0,(show ∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ipar from Ioo_mem_nhdsGT one_pos).mono fun t ht=>ζ'm ht⟩)
  have hT₁:Tendsto (E.T∘ζ') (𝓝[<] (1:ℝ)) (𝓝 (E.k y':ℂ)):=(E.low y').comp
    (tendsto_nhdsWithin_iff.mpr ⟨hζ'1,(show ∀ᶠ t:ℝ in 𝓝[<] 1,t∈Ipar from Ioo_mem_nhdsLT one_pos).mono fun t ht=>ζ'm ht⟩)
  have hxE:E.k x'=a:=ofReal_injective (tendsto_nhds_unique (hT₀.congr' (by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using ζ'η _ ht)) ha)
  have hyE:E.k y'=c:=ofReal_injective (tendsto_nhds_unique (hT₁.congr' (by
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using ζ'η _ ht)) hc)
  let α:=Path.ofContinuousOnIoo (show (0:ℝ)<1 by norm_num) ζ'd.continuousOn hζ'0 hζ'1
  have hα:∀t∈Ipar,α.extend t=ζ' t:=by
    intro t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    rw [show α (⟨t,ht.1.le,ht.2.le⟩:I)=ζ' (AffineMap.lineMap (0:ℝ) 1 t) from Path.ofContinuousOnIoo_apply_of_mem_Ioo _ _ _ _ ht]
    simp [AffineMap.lineMap_apply_ring]
  refine ⟨α.extend,α.continuous_extend,ζ'd.congr (fun _ ht=>hα _ ht),?_ ,?_ ,x',y',?_ ,?_ ,hxE,hyE⟩
  · intro t ht;rw [hα t ht];exact ζ'm ht
  · intro t ht;rw [hα t ht];exact ⟨ζ'P _ ht,ζ'η _ ht⟩
  · simp [Path.extend_zero]
  · simp [Path.extend_one]

end GeneralMultibrot.ActualDLRealAttachment

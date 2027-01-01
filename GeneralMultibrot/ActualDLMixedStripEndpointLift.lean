/-
True completion of a smooth actual path lift around an obstacle,
with independent endpoint types: an accessible ordinary lower
mark on K, or an actual physical point of the old complement.
This is used for the standard/spiral DL5 source arcs.
-/
module
public import GeneralMultibrot.ActualDLPhysicalCrossing
public import GeneralMultibrot.ActualPhysicalAnnularWidth

@[expose] public section
open Set Filter Topology Function Complex Metric unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualPhysicalAnnularWidth
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1600000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- A continued lift approaching a genuine point inside the
physical covering domain has its own actual finite limit inside
the universal strip (not simply a convergent subsequence). -/
theorem actual_AF_interior_start_limit {Y:Set ℂ}(hY:IsOpen Y)
    {P:ℂ→ℂ}{h:ℝ}{N:Filter ℂ}(A:AF Y N P h)
    {γ ζ:ℝ→ℂ}(γc:ContinuousOn γ Ipar)(ζc:ContinuousOn ζ Ipar)
    (ζm:MapsTo ζ Ipar (S h))(ζP:∀t∈Ipar,P (ζ t)=γ t)
    {p:ℂ}(hp:p∈Y)(hγ:Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 p)):
    ∃z∈S h,P z=p∧Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝 z):=by
  obtain ⟨r,hr,hrY⟩:=Metric.isOpen_iff.mp hY p hp
  obtain ⟨ε,hε,hL⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp (hγ.eventually (ball_mem_nhds p hr))
  let a:=min ε 1
  have ha:0<a:=lt_min hε one_pos
  let D:=Ioo (0:ℝ) a
  have hDI:D⊆Ipar:=fun t ht=>⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩
  have hγB:MapsTo γ D (ball p r):=fun t ht=>hL ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩
  let t₀:=a/2
  have ht₀:t₀∈D:=⟨half_pos ha,half_lt_self ha⟩
  obtain ⟨L,Ld,Lm,Le,L0⟩:=A.lift (ball p r) isOpen_ball (convex_ball _ _)
    id differentiableOn_id (fun z hz=>hrY hz) (γ t₀) (hγB ht₀) (ζ t₀) (ζm (hDI ht₀))
    (ζP _ (hDI ht₀))
  have hEq:∀t∈D,ζ t=L (γ t):=A.uniq isPreconnected_Ioo (ζc.mono hDI)
    (Ld.continuousOn.comp (γc.mono hDI) hγB) (ζm.mono_left hDI)
    (fun t ht=>(ζP t (hDI ht)).trans (Le _ (hγB ht)).symm)
    ht₀ L0.symm
  have hLp:Tendsto L (𝓝 p) (𝓝 (L p)):=
    (Ld.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))).tendsto
  exact ⟨L p,Lm (mem_ball_self hr),Le _ (mem_ball_self hr),(hLp.comp hγ).congr'
    ((show ∀ᶠ t:ℝ in 𝓝[>] 0,t∈D from Ioo_mem_nhdsGT ha).mono fun t ht=>(hEq t ht).symm)⟩

/-- Start endpoint may lie on the old compact hole or in its
physical complement. The returned lower mark is genuinely real
in the first case and the returned physical point is exact in
the second. -/
theorem actual_mixed_strip_start_limit {U K:Set ℂ}(hU:IsOpen U)(hK:IsCompact K)
    (A:RingCoordinates U K)(R:ReflectedOrdinaryEnd A.theta A.P A.h)
    {γ ζ:ℝ→ℂ}(γc:ContinuousOn γ Ipar)(ζc:ContinuousOn ζ Ipar)(ζm:MapsTo ζ Ipar (S A.h))
    (ζP:∀t∈Ipar,A.P (ζ t)=γ t)
    {p:ℂ}(hp:p∈U)(hγ:Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 p))
    (hPhase:p∈K → ∃q:ℂ,‖q‖=1∧Tendsto (A.theta∘γ) (𝓝[>] (0:ℝ)) (𝓝 q)):
    ∃z:ℂ,Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝 z)∧
      (p∈K → ∃x:ℝ,z=(x:ℂ))∧(p∉K → z∈S A.h∧A.P z=p):=by
  by_cases hk:p∈K
  · obtain ⟨q,hq,hL⟩:=hPhase hk
    obtain ⟨x,_,hLim⟩:=actual_one_hole_access_lift_lower_limit A.exteriorPair
      (show U\K⊆Kᶜ from fun _ hz=>hz.2) A.chart.af R A.fibers γc ζc ζm ζP hq hL
    exact ⟨(x:ℂ),hLim.mono_right nhdsWithin_le_nhds,fun _=>⟨x,rfl⟩,fun hn=>(hn hk).elim⟩
  · obtain ⟨z,hz,hP,hL⟩:=actual_AF_interior_start_limit (hU.sdiff hK.isClosed) A.chart.af
      γc ζc ζm ζP ⟨hp,hk⟩ hγ
    exact ⟨z,hL,fun hp=>(hk hp).elim,fun _=>⟨hz,hP⟩⟩

/-- Actual complete smooth lift with arbitrary mixed physical and
ideal endpoints, chosen by the physical path. -/
theorem actual_mixed_completed_strip_lift {U K:Set ℂ}(hU:IsOpen U)(hK:IsCompact K)
    (A:RingCoordinates U K)(R:ReflectedOrdinaryEnd A.theta A.P A.h)
    {p q:ℂ}(Γ:Path p q)(hp:p∈U)(hq:q∈U)
    (Γd:DifferentiableOn ℝ Γ.extend Ipar)(hΓ:∀t∈Ioo (0:I) 1,Γ t∈U\K):
    ∃g:ℝ→ℂ,Continuous g∧DifferentiableOn ℝ g Ipar∧MapsTo g Ipar (S A.h)∧
      (∀t∈Ipar,A.P (g t)=Γ.extend t)∧
      (p∈K → ∃x:ℝ,g 0=(x:ℂ))∧(p∉K → g 0∈S A.h∧A.P (g 0)=p)∧
      (q∈K → ∃y:ℝ,g 1=(y:ℂ))∧(q∉K → g 1∈S A.h∧A.P (g 1)=q):=by
  have Γm:MapsTo Γ.extend Ipar (U\K):=by
    intro t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact hΓ _ ht
  obtain ⟨ζ,ζd,ζm,ζP⟩:=actual_AF_smooth_access_lift (hU.sdiff hK.isClosed) A.chart.af Γd Γm
  have hpLim:Tendsto Γ.extend (𝓝[>] (0:ℝ)) (𝓝 p):=by
    simpa using (Γ.continuous_extend.continuousAt (x:=(0:ℝ))).tendsto.mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  obtain ⟨z,hz,hzK,hzU⟩:=actual_mixed_strip_start_limit hU hK A R Γd.continuousOn
    ζd.continuousOn ζm ζP hp hpLim
    (fun hpK=>actual_completed_gap_start_phase A.exteriorPair hK Γ hpK (fun t ht=>(hΓ t ht).2))
  let v:ℝ→ℝ:=fun t=>1-t
  have vc:Continuous v:=continuous_const.sub continuous_id
  have vm:MapsTo v Ipar Ipar:=fun t ht=>⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have v0:Tendsto v (𝓝[>] (0:ℝ)) (𝓝[<] (1:ℝ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [v] using (vc.continuousAt (x:=(0:ℝ))).tendsto.mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_lt_self _ ht
  have v1:Tendsto v (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [v] using (vc.continuousAt (x:=(1:ℝ))).tendsto.mono_left
        (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr ht
  have hqLim:Tendsto Γ.extend (𝓝[<] (1:ℝ)) (𝓝 q):=by
    simpa using (Γ.continuous_extend.continuousAt (x:=(1:ℝ))).tendsto.mono_left
      (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
  obtain ⟨w,hw,hwK,hwU⟩:=actual_mixed_strip_start_limit hU hK A R
    (Γd.continuousOn.comp vc.continuousOn vm) (ζd.continuousOn.comp vc.continuousOn vm)
    (ζm.comp vm) (fun t ht=>ζP _ (vm ht)) hq (hqLim.comp v0)
    (fun hqK=>by
      obtain ⟨a,ha,hL⟩:=actual_completed_gap_finish_phase A.exteriorPair hK Γ hqK (fun t ht=>(hΓ t ht).2)
      exact ⟨a,ha,hL.comp v0⟩)
  have hw':Tendsto ζ (𝓝[<] (1:ℝ)) (𝓝 w):=by
    apply (hw.comp v1).congr
    intro t
    change ζ (1-(1-t))=ζ t
    congr 1
    ring
  let β:=Path.ofContinuousOnIoo (show (0:ℝ)<1 by norm_num) ζd.continuousOn hz hw'
  have he:∀t∈Ipar,β.extend t=ζ t:=by
    intro t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    rw [show β (⟨t,ht.1.le,ht.2.le⟩:I)=ζ (AffineMap.lineMap (0:ℝ) 1 t) from
      Path.ofContinuousOnIoo_apply_of_mem_Ioo _ _ _ _ ht]
    simp [AffineMap.lineMap_apply_ring]
  exact ⟨β.extend,β.continuous_extend,ζd.congr (fun t ht=>he t ht),
    fun t ht=>by rw [he t ht];exact ζm ht,
    fun t ht=>by rw [he t ht];exact ζP t ht,
    by simpa using hzK,by simpa using hzU,by simpa using hwK,by simpa using hwU⟩

end GeneralMultibrot.ActualDLRealAttachment

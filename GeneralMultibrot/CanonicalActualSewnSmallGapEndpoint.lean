/-
Private general-degree Multibrot AL4.3. The actual completed
sewn path short-gap transfer also discharges noncusp endpoint
mark exclusion via the TRUE corresponding physical paired
ray. One works locally in the common physical cap and projects
the original path there, without identifying arbitrary global
sewn and planar homotopy classes.
-/
module
public import GeneralMultibrot.CanonicalActualSewnSmallGapTransfer
public import GeneralMultibrot.CanonicalActualGapSideLabels
public import GeneralMultibrot.CanonicalWideSimultaneous

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open scoped Real
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.CanonicalActualSewnSmallGapTransfer
noncomputable section
namespace GeneralMultibrot.CanonicalActualSewnSmallGapEndpoint
set_option maxHeartbeats 2300000

/-- A true proper strip path with finite endpoint on its low
line has the exact ordinary exterior phase of that endpoint. -/
theorem actual_proper_low_start_phase {K Y:Set ℂ}{φ θ P:ℂ→ℂ}{h f:ℝ}
    (E:ExteriorPair K φ θ)(A:AF Y (𝓝ˢ K) P h)(R:ReflectedOrdinaryEnd θ P h)
    {B C:Set ℝ}(β:ProperIdealPath h 0 f B C)
    {p q:ℂ}(γ:Path p q)
    (hProj:∀t∈Ioo (0:I) 1,P (β.path t)=γ t):
    Tendsto (θ∘γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase (β.path 0).re)):=by
  let α:=actualProperPath β
  have h0:β.path 0=((β.path 0).re:ℂ):=by apply Complex.ext <;> simp [β.start.2]
  have hα:Tendsto α.extend (𝓝[>] (0:ℝ)) (𝓝[S h] ((β.path 0).re:ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have e:=α.continuous_extend.continuousAt (x:=(0:ℝ)).tendsto.mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
      have ep:α.extend 0=((β.path 0).re:ℂ):=by rw [Path.extend_zero]; exact h0
      rwa [ep] at e
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
      exact β.interior _ ht
  refine ((actual_reflected_general_phase R (β.path 0).re).comp hα).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  change θ (P (α.extend t))=θ (γ.extend t)
  rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
  exact congrArg θ (hProj _ ht)

theorem actual_proper_low_finish_phase {K Y:Set ℂ}{φ θ P:ℂ→ℂ}{h e:ℝ}
    (E:ExteriorPair K φ θ)(A:AF Y (𝓝ˢ K) P h)(R:ReflectedOrdinaryEnd θ P h)
    {B C:Set ℝ}(β:ProperIdealPath h e 0 B C)
    {p q:ℂ}(γ:Path p q)
    (hProj:∀t∈Ioo (0:I) 1,P (β.path t)=γ t):
    Tendsto (θ∘γ.extend) (𝓝[<] (1:ℝ)) (𝓝 (R.axisPhase (β.path 1).re)):=by
  let α:=actualProperPath β
  have h1:β.path 1=((β.path 1).re:ℂ):=by apply Complex.ext <;> simp [β.finish.2]
  have hα:Tendsto α.extend (𝓝[<] (1:ℝ)) (𝓝[S h] ((β.path 1).re:ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have e:=α.continuous_extend.continuousAt (x:=(1:ℝ)).tendsto.mono_left
        (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
      have ep:α.extend 1=((β.path 1).re:ℂ):=by rw [Path.extend_one]; exact h1
      rwa [ep] at e
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
      rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
      exact β.interior _ ht
  refine ((actual_reflected_general_phase R (β.path 1).re).comp hα).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
  change θ (P (α.extend t))=θ (γ.extend t)
  rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
  exact congrArg θ (hProj _ ht)

/-- No actual paired-ray cusp phase can equal the ordinary
initial phase of a genuine completed physical path whose
endpoint is a different point of the true compact island. -/
theorem actual_paired_endpoint_not_mark {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {K C:Set ℂ}{φ θ P:ℂ→ℂ}{h:ℝ}(E:ExteriorPair K φ θ)
    (hK:IsCompact K)(hKF:K⊆filledJuliaSet d c)(R:ReflectedOrdinaryEnd θ P h)
    (Pairs:ActualPairedCutSystem hd c K θ C)
    {p q:ℂ}(γ:Path p q)(hp:p∈K)(hNo:∀j:Fin Pairs.m,p≠(Pairs.pair j).p)
    (hγ:∀t∈Ioo (0:I) 1,γ t∈Kᶜ){x:ℝ}
    (hx:Tendsto (θ∘γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase x))):
    R.axisPhase x∉C:=by
  intro hC
  obtain ⟨j,hj⟩:=(Pairs.phase _).mp hC
  let M:=Pairs.pair j
  have hOne (a:ℝ)(hland:Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>] 0) (𝓝 M.p))
      {w:ℂ}(hw:‖w‖=1)(hLim:Tendsto (θ∘completedRay hd c a M.p) (𝓝[>] 0) (𝓝 w)):
      R.axisPhase x≠w:=by
    let r:=completedRay hd c a M.p
    have hr0:r 0=M.p:=by simp [r,completedRay,extendLanding]
    have hrout:∀t∈Ioc 0 1,r t∈Kᶜ:=by
      intro t ht hz
      have hG:=greenPotential_zero_of_mem_filled hd (hKF hz)
      rw [completedRay_green hd hc hland t ht.1.le] at hG
      exact ht.1.ne' hG
    have hrK:r 0∈K:=by rw [hr0];exact M.pK
    have hpNe:p≠r 0:=by rw [hr0];exact hNo j
    exact actual_gap_start_phase_not_cusp E hK γ hp hγ (r:=r)
      (completedRay_continuous hd hc hland) hrK hrout hpNe (R.axisPhase_norm x) hw hx hLim
  exact hj.elim (hOne M.A M.landA M.qAN M.limitA) (hOne M.B M.landB M.qBN M.limitB)

/-- Reverse of an actual completed gap preserves the exact
opposite ordinary endpoint phase. -/
theorem actual_paired_finish_not_mark {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {K C:Set ℂ}{φ θ P:ℂ→ℂ}{h:ℝ}(E:ExteriorPair K φ θ)
    (hK:IsCompact K)(hKF:K⊆filledJuliaSet d c)(R:ReflectedOrdinaryEnd θ P h)
    (Pairs:ActualPairedCutSystem hd c K θ C)
    {p q:ℂ}(γ:Path p q)(hq:q∈K)(hNo:∀j:Fin Pairs.m,q≠(Pairs.pair j).p)
    (hγ:∀t∈Ioo (0:I) 1,γ t∈Kᶜ){x:ℝ}
    (hx:Tendsto (θ∘γ.extend) (𝓝[<] (1:ℝ)) (𝓝 (R.axisPhase x))):
    R.axisPhase x∉C:=by
  have hRev:∀t∈Ioo (0:I) 1,γ.symm t∈Kᶜ:=fun t ht=>hγ (unitInterval.symm t)
    (by change 0<1-(t:ℝ)∧1-(t:ℝ)<1;exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩)
  have hL:Tendsto (θ∘γ.symm.extend) (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase x)):=by
    refine (hx.comp approach_flip_zero).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    change θ (γ.extend (1-t))=θ (γ.symm.extend t)
    rw [Path.extend_apply _ ⟨by linarith [ht.2],by linarith [ht.1]⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    rfl
  exact actual_paired_endpoint_not_mark hd hc E hK hKF R Pairs γ.symm hq hNo hRev hL

/-- Full small sewn gap theorem for an actual completed sewn
path: no extra endpoint mark-nonmembership hypothesis. Both
nonmark certificates are derived from the genuine physical
pair rays after local cap transport. -/
theorem actual_completed_sewn_small_gap_same_side
    {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {K K':Set ℂ}{Y:Set ℂ}{φ θ P Q J:ℂ→ℂ}{h k:ℝ}
    (E:ExteriorPair K φ θ)(hK:IsCompact K)(hKF:K⊆filledJuliaSet d c)(hYK:Y⊆Kᶜ)
    (A:UniversalEnd Y (𝓝ˢ K) θ P h)(R:ReflectedOrdinaryEnd θ P h)
    (T:EndTransport Q P J k h)(H:ℂ≃ₜℂ)
    (hK':K'=H '' K){O U:Set ℂ}(hO:IsOpen O)(hU:IsCompact U)(hUK':U⊆K')(hUO:U⊆O)
    (hJ:∀z∈O,J z=H.symm z)
    {C:Set ℂ}(hC:C.Finite)(Pairs:ActualPairedCutSystem hd c K θ C)
    (hNo:∀j:Fin Pairs.m,(Pairs.pair j).p∉H.symm '' U)
    {m:ℕ}(r r':ℕ→ℝ)
    (hCover:∀x:ℝ,R.axisPhase x∈C↔∃i:Fin m,∃n:ℤ,x=r i+n)
    (hSide:∀x:ℝ,R.axisPhase x∉C→∃i:Fin m,∃n:ℤ,x∈Ioo (r i+n) (r (i+1)+n))
    (hNext:∀i:Fin m,∀n:ℤ,R.axisPhase (r (i+1)+n)∈C)
    (hMarks:∀j:ℕ,T.k (r' j)=r j):
    ∃δ>0,∀p q:ℂ,p∈U→q∈U→∀(γ:Path p q),∀{B B':Set ℝ}(β:ProperIdealPath k 0 0 B B'),
      (∀t∈Ioo (0:I) 1,Q (β.path t)=γ t)→
      (∀t∈Ioo (0:I) 1,γ t∈ball p δ)→
      ∃i:Fin m,∃n:ℤ,(β.path 0).re∈Ioo (r' i+n) (r' (i+1)+n)∧
        (β.path 1).re∈Ioo (r' i+n) (r' (i+1)+n):=by
  obtain ⟨s,hs,hSmall⟩:=actual_sewn_small_gap_same_exact_side (Y':=Y) hd hc E hK hKF hYK A R T H hK' hO hU hUK' hUO hJ hC Pairs hNo r r' hCover hSide hNext hMarks
  obtain ⟨a,ha,hCap⟩:=hU.exists_thickening_subset_open hO hUO
  let δ:=min s a
  refine ⟨δ,lt_min hs ha,?_⟩
  intro p q hp hq γ B B' β hProj hβ
  obtain ⟨ξ,hξ0,hξ1,hξ⟩:=actual_transport_proper_same_end T β
  let η:=γ.map H.symm.continuous
  have hηP:∀t∈Ioo (0:I) 1,P (ξ.path t)=η t:=by
    intro t ht
    have hγO:γ t∈O:=hCap (Metric.mem_thickening_iff.mpr ⟨p,hp,(mem_ball.mp (hβ t ht)).trans_le (min_le_right _ _)⟩)
    rw [hξ t ht,hProj t ht,hJ _ hγO]
    rfl
  have hSub:H.symm '' U⊆K:=by
    rw [hK'] at hUK'
    rintro z ⟨w,hw,rfl⟩
    obtain ⟨x,hx,he⟩:=hUK' hw
    rw [←he,H.symm_apply_apply];exact hx
  have hpK:H.symm p∈K:=hSub (mem_image_of_mem _ hp)
  have hqK:H.symm q∈K:=hSub (mem_image_of_mem _ hq)
  have hη:∀t∈Ioo (0:I) 1,η t∈Kᶜ:=fun t ht=>hYK (by rw [←hηP t ht];exact A.af.maps (ξ.interior t ht))
  have hxNot:R.axisPhase (ξ.path 0).re∉C:=actual_paired_endpoint_not_mark hd hc E hK hKF R Pairs η hpK
    (fun j he=>hNo j (he ▸ mem_image_of_mem _ hp)) hη (actual_proper_low_start_phase E A.af R ξ η hηP)
  have hyNot:R.axisPhase (ξ.path 1).re∉C:=actual_paired_finish_not_mark hd hc E hK hKF R Pairs η hqK
    (fun j he=>hNo j (he ▸ mem_image_of_mem _ hq)) hη (actual_proper_low_finish_phase E A.af R ξ η hηP)
  rw [hξ0,ofReal_re] at hxNot
  rw [hξ1,ofReal_re] at hyNot
  exact hSmall p hp β (fun t ht=>by rw [hProj t ht];exact ball_subset_ball (min_le_left _ _) (hβ t ht)) hxNot hyNot

end GeneralMultibrot.CanonicalActualSewnSmallGapEndpoint

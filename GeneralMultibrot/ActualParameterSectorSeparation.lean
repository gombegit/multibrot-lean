module

public import GeneralMultibrot.ActualParameterShiftedModel
public import GeneralMultibrot.ActualDynamicalSectorSeparation

@[expose] public section

open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.PrimitiveExteriorSeparation
open GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.PlanarTopologyFacts
open GeneralMultibrot.ActualDynamicalSectorSeparation (extendLanding continuous_extendLanding)
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ParameterRaysCore

namespace GeneralMultibrot.ActualParameterSectorSeparation

set_option maxHeartbeats 1500000

noncomputable def completedParameterRay {d : ℕ} (E : ExteriorData d) (a : ℝ) (q : ℂ) (t : ℝ) : ℂ :=
  extendLanding (fun t => parameterStrip E (t,a)) q t

theorem completedParameterRay_continuous {d : ℕ} (E : ExteriorData d)
    {a : ℝ} {q : ℂ}
    (hland : Tendsto (fun t => parameterStrip E (t,a)) (𝓝[>] 0) (𝓝 q)) :
    Continuous (completedParameterRay E a q) :=
  continuous_extendLanding ((continuousOn_parameterStrip E).comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ h => h)) hland

theorem completedParameterRay_potential {d : ℕ} (hd : 2≤d) (E : ExteriorData d)
    {a : ℝ} {q : ℂ}
    (hland : Tendsto (fun t => parameterStrip E (t,a)) (𝓝[>] 0) (𝓝 q)) :
    ∀ t≥0,scaledPotential d (completedParameterRay E a q t)=t := by
  have hGc : Continuous (fun z : ℂ => scaledPotential d z) :=
    continuous_scaledPotential hd
  have hGt := (hGc.tendsto q).comp hland
  have hEq : (fun t => scaledPotential d (parameterStrip E (t,a))) =ᶠ[𝓝[>] 0] id := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact parameterStrip_potential E ht
  have hq : scaledPotential d q=0 :=
    tendsto_nhds_unique hGt ((show Tendsto (id:ℝ→ℝ) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).congr' hEq.symm)
  intro t ht
  rcases ht.eq_or_lt with h|h
  · subst t; simpa [completedParameterRay,extendLanding] using hq
  · rw [completedParameterRay,extendLanding,ite_eq_left h]
    exact parameterStrip_potential E h

noncomputable def actualClosedParameterRay {d : ℕ} (E : ExteriorData d) (a : ℝ) (q : ℂ) : Set ℂ :=
  completedParameterRay E a q '' Ici 0

/-- The actual parameter exterior angular samples on opposite sides of a landed
    parameter ray pair cannot be joined by any preconnected set avoiding
    the pair, for all degrees. -/
theorem actual_parameter_ray_pair_separates_angular_sides {d : ℕ} (hd : 2≤d) (E : ExteriorData d) {q : ℂ} {A B α β s t : ℝ}
    (hAB : A<B) (hB1 : B<A+1)
    (hα : α∈Ioo A B) (hβ : β∈Ioo B (A+1)) (hs : 0<s) (ht : 0<t)
    (hlandA : Tendsto (fun u => parameterStrip E (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u => parameterStrip E (u,B)) (𝓝[>] 0) (𝓝 q))
    {S : Set ℂ} (hSp : IsPreconnected S)
    (hSα : parameterStrip E (s,α)∈S) (hSβ : parameterStrip E (t,β)∈S)
    (hOff : S⊆(actualClosedParameterRay E A q ∪ actualClosedParameterRay E B q)ᶜ) :
    False := by
  let δ := min s t / 2
  have hδ : 0<δ := half_pos (lt_min hs ht)
  have hδs : δ<s := ((half_lt_self (lt_min hs ht)).trans_le (min_le_left _ _))
  have hδt : δ<t := ((half_lt_self (lt_min hs ht)).trans_le (min_le_right _ _))
  let r := shiftedParameterRay E δ
  let TA := completedParameterRay E A q '' Icc 0 δ
  let TB := completedParameterRay E B q '' Icc 0 δ
  let C := TA ∪ TB
  have hAc := completedParameterRay_continuous E hlandA
  have hBc := completedParameterRay_continuous E hlandB
  have hAg := completedParameterRay_potential hd E hlandA
  have hBg := completedParameterRay_potential hd E hlandB
  have hAcpt : IsCompact TA := isCompact_Icc.image hAc
  have hBcpt : IsCompact TB := isCompact_Icc.image hBc
  have hAcon : IsPreconnected TA := isPreconnected_Icc.image _ hAc.continuousOn
  have hBcon : IsPreconnected TB := isPreconnected_Icc.image _ hBc.continuousOn
  have hAinj : InjOn (completedParameterRay E A q) (Icc 0 δ) := by
    intro x hx y hy he
    have he' := congrArg (scaledPotential d) he
    rwa [hAg x hx.1,hAg y hy.1] at he'
  have hBinj : InjOn (completedParameterRay E B q) (Icc 0 δ) := by
    intro x hx y hy he
    have he' := congrArg (scaledPotential d) he
    rwa [hBg x hx.1,hBg y hy.1] at he'
  have hAf : IsPreconnected TAᶜ := simple_arc_full _ _ _ hδ.le hAc.continuousOn hAinj
  have hBf : IsPreconnected TBᶜ := simple_arc_full _ _ _ hδ.le hBc.continuousOn hBinj
  have hqA : q∈TA := ⟨0,⟨le_rfl,hδ.le⟩,by simp [completedParameterRay,extendLanding]⟩
  have hqB : q∈TB := ⟨0,⟨le_rfl,hδ.le⟩,by simp [completedParameterRay,extendLanding]⟩
  have hTouch : TA∩TB⊆{q} := by
    rintro z ⟨⟨u,hu,rfl⟩,⟨v,hv,he⟩⟩
    have heG := congrArg (scaledPotential d) he
    rw [hAg u hu.1,hBg v hv.1] at heG
    subst v
    rcases hu.1.eq_or_lt with h|h
    · subst u; simp [completedParameterRay,extendLanding]
    · rw [completedParameterRay,extendLanding,ite_eq_left h,completedParameterRay,extendLanding,ite_eq_left h] at he
      obtain ⟨_,j,hj⟩ := (parameterStrip_fibers E (q:=(u,B)) (q':=(u,A)) h h).mp he
      exact (no_integer_turn hAB hB1 (-j) (by push_cast; linarith)).elim
  have hCcpt : IsCompact C := hAcpt.union hBcpt
  have hCcon : IsPreconnected C := hAcon.union q hqA hqB hBcon
  have hCf : IsPreconnected Cᶜ := full_union_single_point janiszewski_first hAcpt hBcpt hAf hBf hTouch
  have hCT : C⊆parameterSublevel d δ := by
    rintro _ (⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)
    · exact (hAg u hu.1).trans_le hu.2
    · exact (hBg u hu.1).trans_le hu.2
  have hrA : r A 0∈C := Or.inl ⟨δ,⟨hδ.le,le_rfl⟩,by simp [r,shiftedParameterRay,completedParameterRay,extendLanding,hδ]⟩
  have hrB : r B 0∈C := Or.inr ⟨δ,⟨hδ.le,le_rfl⟩,by simp [r,shiftedParameterRay,completedParameterRay,extendLanding,hδ]⟩
  have hCsub : C⊆actualClosedParameterRay E A q ∪ actualClosedParameterRay E B q := by
    rintro _ (⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)
    · exact Or.inl ⟨u,hu.1,rfl⟩
    · exact Or.inr ⟨u,hu.1,rfl⟩
  have hRsub (a : ℝ) : fullRay r a⊆actualClosedParameterRay E a q := by
    rintro _ ⟨u,hu,rfl⟩
    change 0≤u at hu
    have hpos : 0<δ+u := by linarith
    exact ⟨δ+u,hpos.le,by simp [r,shiftedParameterRay,completedParameterRay,extendLanding,hpos]⟩
  have hOff' : S⊆(C∪(fullRay r A∪fullRay r B))ᶜ := by
    intro z hz hz'
    apply hOff hz
    rcases hz' with h|h|h
    · exact hCsub h
    · exact Or.inl (hRsub A h)
    · exact Or.inr (hRsub B h)
  have heA : r α (s-δ)=parameterStrip E (s,α) := by
    simp only [r,shiftedParameterRay]
    apply congrArg (parameterStrip E)
    apply Prod.ext <;> simp
  have heB : r β (t-δ)=parameterStrip E (t,β) := by
    simp only [r,shiftedParameterRay]
    apply congrArg (parameterStrip E)
    apply Prod.ext <;> simp
  have hAS : shiftedParameterRay E δ α (s-δ) ∈ S := by change r α (s-δ)∈S; rwa [heA]
  have hBS : shiftedParameterRay E δ β (t-δ) ∈ S := by change r β (t-δ)∈S; rwa [heB]
  exact (actual_shifted_parameter_model hd E hδ).separate_angular_sides janiszewski_second
    janiszewski_first simple_arc_full hCcpt hCcon hCf hCT hrA hrB hAB hB1 hα hβ
    (sub_pos.mpr hδs) (sub_pos.mpr hδt) hSp hAS hBS hOff'

/-- The normalized-height physical strip is the same genuine
parameter ray, with height divided by d. -/
theorem parameterStrip_as_ray {d : ℕ} (hd : 2≤d) (E : ExteriorData d) (a t : ℝ) :
    parameterStrip E (t,a)=ParameterRaysCore.rayPt E (stripExp (0,a)) (t/(d:ℝ)) := by
  have hd0 : (d:ℝ)≠0 := by exact_mod_cast (by omega : d≠0)
  unfold parameterStrip ParameterRaysCore.rayPt
  congr 1
  rw [show (d:ℝ)*(t/(d:ℝ))=t by field_simp]
  rw [stripExp,stripExp,Complex.ofReal_exp,← exp_add]
  congr 1
  apply Complex.ext <;> simp [stripComplex]

/-- A genuine landing in the parameter ray's unscaled Green height
is also a landing in the physical strip. -/
theorem parameterStrip_lands {d : ℕ} (hd : 2≤d) (E : ExteriorData d) {a : ℝ} {q : ℂ}
    (h : Tendsto (ParameterRaysCore.rayPt E (stripExp (0,a))) (𝓝[>] 0) (𝓝 q)) :
    Tendsto (fun t=>parameterStrip E (t,a)) (𝓝[>] 0) (𝓝 q) := by
  have hd0 : 0<(d:ℝ) := by exact_mod_cast (by omega : 0<d)
  have hscale : Tendsto (fun t : ℝ=>t/(d:ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using ((continuous_id.div_const (d:ℝ)).continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_pos ht hd0
  exact (h.comp hscale).congr (fun t=>(parameterStrip_as_ray hd E a t).symm)


end GeneralMultibrot.ActualParameterSectorSeparation

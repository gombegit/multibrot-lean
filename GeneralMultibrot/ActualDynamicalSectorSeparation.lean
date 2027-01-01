/-
Distinct actual angular sides of a dynamical ray pair are separated in
the physical plane. A positive Green-height shift allows the verified
Janiszewski crosscut theorem to be used without assuming boundary
continuity of the full Julia set. Only the two given landing rays are
extended to height zero.
-/
module
public import GeneralMultibrot.ActualShiftedRayModel
public import GeneralMultibrot.ActualMarkedRayCuts

@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualShiftedRayModel
open GeneralMultibrot.PrimitiveExteriorSeparation
open GeneralMultibrot.PlanarTopologyFacts
namespace GeneralMultibrot.ActualDynamicalSectorSeparation

set_option maxHeartbeats 1500000

noncomputable def extendLanding (r : ℝ→ℂ) (q : ℂ) (t : ℝ) : ℂ :=
  if 0<t then r t else q

/-- Extend only the marked landing ray; no global angular boundary
    extension appears in this proof. -/
theorem continuous_extendLanding {r : ℝ→ℂ} {q : ℂ}
    (hr : ContinuousOn r (Ioi 0)) (hland : Tendsto r (𝓝[>] 0) (𝓝 q)) :
    Continuous (extendLanding r q) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · have hconst : ContinuousAt (fun _ : ℝ => q) t := continuous_const.continuousAt
    apply hconst.congr
    filter_upwards [Iio_mem_nhds ht] with t' ht'
    simp [extendLanding,not_lt_of_ge ht'.le]
  · rw [ContinuousAt,Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨η,hη,hηsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (hland.eventually (ball_mem_nhds q hε))
    filter_upwards [ball_mem_nhds (0:ℝ) hη] with x hx
    by_cases h : 0<x
    · have hx' : x<η := by
        rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos h] at hx
        exact hx
      simpa [extendLanding,h,mem_ball] using hηsub ⟨h,hx'⟩
    · simp [extendLanding,h,hε]
  · have h := (hr t ht).continuousAt (Ioi_mem_nhds ht)
    apply h.congr
    filter_upwards [Ioi_mem_nhds ht] with x hx
    simp [extendLanding,(show 0<x from hx)]

noncomputable def completedRay {d : ℕ} (hd : 2≤d) (c : ℂ) (a : ℝ) (q : ℂ) (t : ℝ) : ℂ :=
  extendLanding (fun t => physicalStrip hd c (t,a)) q t

theorem completedRay_continuous {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {a : ℝ} {q : ℂ}
    (hland : Tendsto (fun t => physicalStrip hd c (t,a)) (𝓝[>] 0) (𝓝 q)) :
    Continuous (completedRay hd c a q) :=
  continuous_extendLanding ((continuousOn_physicalStrip hd hc).comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ h => h)) hland

theorem completedRay_green {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {a : ℝ} {q : ℂ}
    (hland : Tendsto (fun t => physicalStrip hd c (t,a)) (𝓝[>] 0) (𝓝 q)) :
    ∀ t≥0,greenPotential d c (completedRay hd c a q t)=t := by
  have hGc : Continuous (fun z : ℂ => greenPotential d c z) :=
    (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hGt := (hGc.tendsto q).comp hland
  have hEq : (fun t => greenPotential d c (physicalStrip hd c (t,a))) =ᶠ[𝓝[>] 0] id := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact physicalStrip_green hd hc ht
  have hq : greenPotential d c q=0 :=
    tendsto_nhds_unique hGt ((show Tendsto (id:ℝ→ℝ) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).congr' hEq.symm)
  intro t ht
  rcases ht.eq_or_lt with h|h
  · subst t; simpa [completedRay,extendLanding] using hq
  · rw [completedRay,extendLanding,ite_eq_left h]
    exact physicalStrip_green hd hc h

noncomputable def actualClosedRay {d : ℕ} (hd : 2≤d) (c : ℂ) (a : ℝ) (q : ℂ) : Set ℂ :=
  completedRay hd c a q '' Ici 0

/-- The actual exterior angular samples on opposite sides of a landed
    physical ray pair cannot be joined by any preconnected set avoiding
    the pair, for all degrees. -/
theorem actual_ray_pair_separates_angular_sides {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {q : ℂ} {A B α β s t : ℝ}
    (hAB : A<B) (hB1 : B<A+1)
    (hα : α∈Ioo A B) (hβ : β∈Ioo B (A+1)) (hs : 0<s) (ht : 0<t)
    (hlandA : Tendsto (fun u => physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u => physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q))
    {S : Set ℂ} (hSp : IsPreconnected S)
    (hSα : physicalStrip hd c (s,α)∈S) (hSβ : physicalStrip hd c (t,β)∈S)
    (hOff : S⊆(actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ) :
    False := by
  let δ := min s t / 2
  have hδ : 0<δ := half_pos (lt_min hs ht)
  have hδs : δ<s := ((half_lt_self (lt_min hs ht)).trans_le (min_le_left _ _))
  have hδt : δ<t := ((half_lt_self (lt_min hs ht)).trans_le (min_le_right _ _))
  let r := shiftedRay hd c δ
  let TA := completedRay hd c A q '' Icc 0 δ
  let TB := completedRay hd c B q '' Icc 0 δ
  let C := TA ∪ TB
  have hAc := completedRay_continuous hd hc hlandA
  have hBc := completedRay_continuous hd hc hlandB
  have hAg := completedRay_green hd hc hlandA
  have hBg := completedRay_green hd hc hlandB
  have hAcpt : IsCompact TA := isCompact_Icc.image hAc
  have hBcpt : IsCompact TB := isCompact_Icc.image hBc
  have hAcon : IsPreconnected TA := isPreconnected_Icc.image _ hAc.continuousOn
  have hBcon : IsPreconnected TB := isPreconnected_Icc.image _ hBc.continuousOn
  have hAinj : InjOn (completedRay hd c A q) (Icc 0 δ) := by
    intro x hx y hy he
    have he' := congrArg (greenPotential d c) he
    rwa [hAg x hx.1,hAg y hy.1] at he'
  have hBinj : InjOn (completedRay hd c B q) (Icc 0 δ) := by
    intro x hx y hy he
    have he' := congrArg (greenPotential d c) he
    rwa [hBg x hx.1,hBg y hy.1] at he'
  have hAf : IsPreconnected TAᶜ := simple_arc_full _ _ _ hδ.le hAc.continuousOn hAinj
  have hBf : IsPreconnected TBᶜ := simple_arc_full _ _ _ hδ.le hBc.continuousOn hBinj
  have hqA : q∈TA := ⟨0,⟨le_rfl,hδ.le⟩,by simp [completedRay,extendLanding]⟩
  have hqB : q∈TB := ⟨0,⟨le_rfl,hδ.le⟩,by simp [completedRay,extendLanding]⟩
  have hTouch : TA∩TB⊆{q} := by
    rintro z ⟨⟨u,hu,rfl⟩,⟨v,hv,he⟩⟩
    have heG := congrArg (greenPotential d c) he
    rw [hAg u hu.1,hBg v hv.1] at heG
    subst v
    rcases hu.1.eq_or_lt with h|h
    · subst u; simp [completedRay,extendLanding]
    · rw [completedRay,extendLanding,ite_eq_left h,completedRay,extendLanding,ite_eq_left h] at he
      obtain ⟨_,j,hj⟩ := (physicalStrip_fibers hd hc (q:=(u,B)) (q':=(u,A)) h h).mp he
      exact (no_integer_turn hAB hB1 (-j) (by push_cast; linarith)).elim
  have hCcpt : IsCompact C := hAcpt.union hBcpt
  have hCcon : IsPreconnected C := hAcon.union q hqA hqB hBcon
  have hCf : IsPreconnected Cᶜ := full_union_single_point janiszewski_first hAcpt hBcpt hAf hBf hTouch
  have hCT : C⊆greenSublevel d c δ := by
    rintro _ (⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)
    · exact (hAg u hu.1).trans_le hu.2
    · exact (hBg u hu.1).trans_le hu.2
  have hrA : r A 0∈C := Or.inl ⟨δ,⟨hδ.le,le_rfl⟩,by simp [r,shiftedRay,completedRay,extendLanding,hδ]⟩
  have hrB : r B 0∈C := Or.inr ⟨δ,⟨hδ.le,le_rfl⟩,by simp [r,shiftedRay,completedRay,extendLanding,hδ]⟩
  have hCsub : C⊆actualClosedRay hd c A q ∪ actualClosedRay hd c B q := by
    rintro _ (⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)
    · exact Or.inl ⟨u,hu.1,rfl⟩
    · exact Or.inr ⟨u,hu.1,rfl⟩
  have hRsub (a : ℝ) : fullRay r a⊆actualClosedRay hd c a q := by
    rintro _ ⟨u,hu,rfl⟩
    change 0≤u at hu
    have hpos : 0<δ+u := by linarith
    exact ⟨δ+u,hpos.le,by simp [r,shiftedRay,completedRay,extendLanding,hpos]⟩
  have hOff' : S⊆(C∪(fullRay r A∪fullRay r B))ᶜ := by
    intro z hz hz'
    apply hOff hz
    rcases hz' with h|h|h
    · exact hCsub h
    · exact Or.inl (hRsub A h)
    · exact Or.inr (hRsub B h)
  have heA : r α (s-δ)=physicalStrip hd c (s,α) := by
    simp only [r,shiftedRay]
    apply congrArg (physicalStrip hd c)
    apply Prod.ext <;> simp
  have heB : r β (t-δ)=physicalStrip hd c (t,β) := by
    simp only [r,shiftedRay]
    apply congrArg (physicalStrip hd c)
    apply Prod.ext <;> simp
  have hAS : shiftedRay hd c δ α (s-δ) ∈ S := by change r α (s-δ)∈S; rwa [heA]
  have hBS : shiftedRay hd c δ β (t-δ) ∈ S := by change r β (t-δ)∈S; rwa [heB]
  exact (actual_shifted_rayModel hd hc hδ).separate_angular_sides janiszewski_second
    janiszewski_first simple_arc_full hCcpt hCcon hCf hCT hrA hrB hAB hB1 hα hβ
    (sub_pos.mpr hδs) (sub_pos.mpr hδt) hSp hAS hBS hOff'

end GeneralMultibrot.ActualDynamicalSectorSeparation

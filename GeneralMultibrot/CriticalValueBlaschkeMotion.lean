module
public import GeneralMultibrot.CriticalValueBasinMotion

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.CenterBasinChart
open GeneralMultibrot.AttractingBasinImmediate GeneralMultibrot.CriticalValueBasinMotion
open GeneralMultibrot.ActualBasinBlaschke GeneralMultibrot.LittleCycleDynamics

namespace GeneralMultibrot.CriticalValueBlaschkeMotion

set_option maxHeartbeats 2000000

/-- All normalization data of the genuine critical-value attracting
component, over any actual parameter domain of fixed exact period. -/
structure Family (d p : ℕ) (H : Set ℂ) where
  a : H→ℂ
  a_spec : ∀ s : H,a s∈fatouComponent d s s ∧
    ExactPeriodicPoint d s (a s) p ∧ ‖cycleMultiplier d s (a s) p‖<1
  G : ∀ s : H,BasinDisc (fatouComponent d s s) (a s)
  u : H→ℂ
  v : H→ℂ
  χ : H→ℂ
  data : ∀ s : H,‖u s‖<1 ∧ ‖v s‖<1 ∧ ‖χ s‖=1 ∧
    v s=(G s).φ s ∧ orbitPoint d s ((G s).ψ (u s)) (p-1)=0 ∧
    -v s=χ s*(-u s)^d ∧ ∀ z∈ball 0 1,
      (G s).φ (orbitPoint d s ((G s).ψ z) p)=m (-v s) (χ s*(m (u s) z)^d)

/-- The family is constructed from actual attracting cycles,
not from a choice of abstract disk models. -/
theorem exists_family {d p : ℕ} (hd : 2≤d) {H : Set ℂ}
    (hH : H⊆attractingPeriodLocus d p) : Nonempty (Family d p H) := by
  classical
  have hA (s : H) : ∃ a∈fatouComponent d s s,
      ExactPeriodicPoint d s a p ∧ ‖cycleMultiplier d s a p‖<1 := by
    obtain ⟨b,hb,hm⟩ := hH s.2
    obtain ⟨a,ha,haP,haM,_,_,_⟩ := actual_attracting_criticalValue_period hd hb hm
    exact ⟨a,ha,haP,haM ▸ hm⟩
  choose a hmem hper hmult using hA
  have ha (s : H) : a s∈fatouComponent d s s ∧ ExactPeriodicPoint d s (a s) p ∧ ‖cycleMultiplier d s (a s) p‖<1 :=
    ⟨hmem s,hper s,hmult s⟩
  have hChart (s : H) : Nonempty (BasinDisc (fatouComponent d s s) (a s)) := by
    have hI := connectedComponentIn_subset _ _ (hmem s)
    obtain ⟨G⟩ := fatou_basin_disc hd s (a s) hI
    have he : fatouComponent d s s=fatouComponent d s (a s) := connectedComponentIn_eq (hmem s)
    exact ⟨transportDisc he.symm G⟩
  let G : ∀ s : H,BasinDisc (fatouComponent d s s) (a s) := fun s=>Classical.choice (hChart s)
  have hB (s : H) := actual_attracting_criticalValue_period hd (hper s) (hmult s)
  have hD (s : H) : ∃ u v χ : ℂ,‖u‖<1 ∧ ‖v‖<1 ∧ ‖χ‖=1 ∧
      v=(G s).φ s ∧ orbitPoint d s ((G s).ψ u) (p-1)=0 ∧ -v=χ*(-u)^d ∧
      ∀ z∈ball 0 1,(G s).φ (orbitPoint d s ((G s).ψ z) p)=m (-v) (χ*(m u z)^d) := by
    obtain ⟨_,_,_,_,hc,hU,hmin⟩ := hB s
    exact actual_return_blaschke hd hc (hper s).1 hU hmin (hmem s) (hper s).periodic.2 (G s)
  choose u v χ hd1 using hD
  exact ⟨⟨a,ha,G,u,v,χ,hd1⟩⟩

theorem m_continuousAt {X : Type*} [TopologicalSpace X] {A Z : X→ℂ} {s : X}
    (hA : ContinuousAt A s) (hZ : ContinuousAt Z s) (ha : ‖A s‖<1) (hz : ‖Z s‖<1) :
    ContinuousAt (fun t=>m (A t) (Z t)) s := by
  have hn : 1-(starRingEnd ℂ) (A s)*Z s≠0 := by
    intro he
    have h := congrArg norm (sub_eq_zero.mp he)
    rw [norm_one,norm_mul] at h
    change 1=‖star (A s)‖*‖Z s‖ at h
    rw [norm_star] at h
    have hlt : ‖A s‖*‖Z s‖<1 := (mul_le_of_le_one_right (norm_nonneg _) hz.le).trans_lt ha
    linarith
  exact (hZ.sub hA).div (continuousAt_const.sub ((continuous_star.continuousAt.comp hA).mul hZ)) hn

namespace Family
variable {d p : ℕ} {H : Set ℂ} (F : Family d p H)

theorem a_continuous (hd : 2≤d) : Continuous F.a := critical_value_phase_continuous hd F.a_spec

theorem chart_motion (hd : 2≤d) (s : H) :
    TendstoLocallyUniformlyOn (fun t=>(F.G t).ψ) (F.G s).ψ (𝓝 s) (ball 0 1) ∧
      TendstoLocallyUniformlyOn (fun t=>(F.G t).φ) (F.G s).φ (𝓝 s) (fatouComponent d s s) :=
  critical_value_chart_motion hd F.a_spec F.G s

theorem u_continuous (hd : 2≤d) : Continuous F.u := by
  let b : H→ℂ := fun s=>(F.G s).ψ (F.u s)
  have hb (s : H) : b s∈fatouComponent d s s ∧ orbitPoint d s (b s) (p-1)=0 :=
    ⟨(F.G s).ψbij.mapsTo (mem_ball_zero_iff.2 (F.data s).1),(F.data s).2.2.2.2.1⟩
  have hbc := critical_prefix_preimage_continuous hd F.a_spec hb
  have he (s : H) : (F.G s).φ (b s)=F.u s := (F.G s).inv.1 (mem_ball_zero_iff.2 (F.data s).1)
  apply continuous_iff_continuousAt.2
  intro s
  have h := critical_value_chart_eval hd F.a_spec F.G s hbc.continuousAt (hb s).1
  simpa only [he] using h

theorem v_continuous (hd : 2≤d) : Continuous F.v := by
  apply continuous_iff_continuousAt.2
  intro s
  obtain ⟨_,_,_,_,hc,_,_⟩ := actual_attracting_criticalValue_period hd (F.a_spec s).2.1 (F.a_spec s).2.2
  have h := critical_value_chart_eval hd F.a_spec F.G s (z:=fun t : H=>(t:ℂ))
    continuous_subtype_val.continuousAt (mem_connectedComponentIn hc)
  have he : (fun t : H=>(F.G t).φ t)=F.v := funext fun t=>(F.data t).2.2.2.1.symm
  rwa [he] at h

theorem χ_continuous (hd : 2≤d) : Continuous F.χ := by
  apply continuous_iff_continuousAt.2
  intro s
  obtain ⟨z,hz,hzu⟩ : ∃ z∈ball (0:ℂ) 1,z≠F.u s := by
    by_cases h : F.u s=0
    · refine ⟨(1/2:ℂ),?_,?_⟩
      · rw [mem_ball_zero_iff]; norm_num
      · rw [h]; norm_num
    · exact ⟨0,mem_ball_self one_pos,Ne.symm h⟩
  let W : H→ℂ := fun t=>orbitPoint d t ((F.G t).ψ z) p
  let B : H→ℂ := fun t=>(F.G t).φ (W t)
  have hψ := critical_value_inverse_chart_eval hd F.a_spec F.G s
    (z:=fun _=>z) continuousAt_const hz
  have hW : ContinuousAt W s :=
    (continuous_orbitPoint_joint d p).continuousAt.comp (continuous_subtype_val.continuousAt.prodMk hψ)
  have hU (t : H) : W t∈fatouComponent d t t := by
    obtain ⟨_,_,_,_,_,hper,_⟩ := actual_attracting_criticalValue_period hd (F.a_spec t).2.1 (F.a_spec t).2.2
    have h : W t∈(criticalIter d t)^[p] '' fatouComponent d t t :=
      ⟨(F.G t).ψ z,(F.G t).ψbij.mapsTo hz,rfl⟩
    rwa [hper] at h
  have hB := critical_value_chart_eval hd F.a_spec F.G s hW (hU s)
  have hBnorm (t : H) : ‖B t‖<1 := mem_ball_zero_iff.1 ((F.G t).normφ.mapsTo (hU t))
  have hu := F.u_continuous hd
  have hv := F.v_continuous hd
  have hMu : ContinuousAt (fun t=>m (F.u t) z) s :=
    m_continuousAt hu.continuousAt continuousAt_const (F.data s).1 (mem_ball_zero_iff.1 hz)
  have hMv : ContinuousAt (fun t=>m (F.v t) (B t)) s :=
    m_continuousAt hv.continuousAt hB (F.data s).2.1 (hBnorm s)
  have hmne : m (F.u s) z≠0 := by
    intro he
    exact hzu (m_inj (F.data s).1 hz (mem_ball_zero_iff.2 (F.data s).1) (he.trans (m_self _).symm))
  have hcq := hMv.div (hMu.pow d) (pow_ne_zero _ hmne)
  have he : ∀ᶠ t in 𝓝 s,m (F.v t) (B t)/(m (F.u t) z)^d=F.χ t := by
    have he' : ∀ᶠ t in 𝓝 s,m (F.u t) z≠0 := hMu.eventually_ne hmne
    filter_upwards [he'] with t ht
    have hD := F.data t
    have hPower : F.χ t*(m (F.u t) z)^d∈ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff,norm_mul,norm_pow,hD.2.2.1,one_mul]
      exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 (m_maps hD.1 hz)) (by omega : d≠0)
    have hv' : ‖-F.v t‖<1 := by simpa using hD.2.1
    have hinv := m_inv hv' hPower
    have heq : B t=m (-F.v t) (F.χ t*(m (F.u t) z)^d) := hD.2.2.2.2.2.2 z hz
    change m (- -F.v t) (m (-F.v t) (F.χ t*(m (F.u t) z)^d))=_ at hinv
    simp only [neg_neg] at hinv
    rw [heq,hinv,mul_div_cancel_right₀ _ (pow_ne_zero _ ht)]
  have he_s := he.self_of_nhds
  have hlim := hcq.tendsto.congr' he
  change Tendsto F.χ (𝓝 s) (𝓝 (m (F.v s) (B s)/(m (F.u s) z)^d)) at hlim
  rw [he_s] at hlim
  exact hlim

end Family
end GeneralMultibrot.CriticalValueBlaschkeMotion

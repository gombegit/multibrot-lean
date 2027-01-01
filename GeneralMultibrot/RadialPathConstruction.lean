/- Assemble the actual repelling radial mark path from a coherent
normalized critical-value basin family and one center direction.
The near-unit multiplier limit is an exact consequence, not a separate
hypothesis. -/
module
public import GeneralMultibrot.ActualRadialModelData

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.ActualBasinBlaschke
open GeneralMultibrot.ActualRadialModelData GeneralMultibrot.BasinCriticalRadius
open GeneralMultibrot.ContinuousRadialMarkPath GeneralMultibrot.NearNeutralFixedMark
open GeneralMultibrot.UnboundedReturnModel GeneralMultibrot.FatouComponentCover
namespace GeneralMultibrot.RadialPathConstruction
set_option maxHeartbeats 1200000

lemma radial_direction_continuous {u:ℝ→ℂ} {η₀:ℂ}
    (hu:ContinuousOn u (Ico (0:ℝ) 1)) (huNe:∀ t∈Ioo (0:ℝ) 1,u t≠0)
    (hlim:Tendsto (fun t:ℝ=>u t/(‖u t‖:ℂ)) (𝓝[>] 0) (𝓝 η₀)) :
    ContinuousOn (fun t:ℝ=>if t=0 then η₀ else u t/(‖u t‖:ℂ)) (Ico 0 1) := by
  let η := fun t:ℝ=>if t=0 then η₀ else u t/(‖u t‖:ℂ)
  intro t ht
  by_cases he:t=0
  · subst t
    have hlim' : Tendsto η (𝓝[>] (0:ℝ)) (𝓝 (η 0)) := by
      have hEq : (fun t:ℝ=>u t/(‖u t‖:ℂ))=ᶠ[𝓝[>] (0:ℝ)] η :=
        (show ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin).mono
          (fun t ht=>by simp [η,ht.ne'])
      simpa [η] using hlim.congr' hEq
    have hcont : ContinuousWithinAt η (Ioi 0) 0 := hlim'
    apply hcont.insert.mono
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h|h
    · exact Or.inl h.symm
    · exact Or.inr h
  · have ht' : 0<t := lt_of_le_of_ne ht.1 (Ne.symm he)
    have hNormC : ContinuousWithinAt (fun t:ℝ=>(‖u t‖:ℂ)) (Ico 0 1) t :=
      Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt ((hu t ht).norm)
    have hNormNe : (‖u t‖:ℂ)≠0 := by exact_mod_cast (norm_ne_zero_iff.mpr (huNe t ⟨ht',ht.2⟩))
    have hRatio := (hu t ht).div hNormC hNormNe
    have hEq : (fun s:ℝ=>u s/(‖u s‖:ℂ))=ᶠ[𝓝[Ico 0 1] t] η :=
      (show ∀ᶠ s:ℝ in 𝓝[Ico 0 1] t,s≠0 from nhdsWithin_le_nhds (isOpen_ne.mem_nhds he)).mono (fun s hs=>by simp [η,hs])
    have hR : Tendsto (fun s:ℝ=>u s/(‖u s‖:ℂ)) (𝓝[Ico 0 1] t) (𝓝 (u t/(‖u t‖:ℂ))) := hRatio
    change Tendsto η (𝓝[Ico 0 1] t) (𝓝 (η t))
    simpa [η,he] using hR.congr' hEq

lemma critical_multiplier_product {d:ℕ} (hd:2≤d) {r:ℝ} (hr:0≤r) (hr':r<1) :
    (1-r^(2*d))*criticalMultiplier d r=(d:ℝ)*r^(d-1)*(1-r^2) := by
  have hsum := geom_sum_mul_neg (r^2) d
  simp only [←pow_mul] at hsum
  have hS := sum_pos (by omega:0<d) hr
  unfold criticalMultiplier
  rw [←hsum]
  field_simp
  <;> ring

/-- Given the physically normalized family on a radial multiplier path,
a selected center dividing mark continues all the way to the neutral
boundary with the same exact physical return and a unit multiplier norm
limit. All hypotheses are actual interior-chart statements. -/
theorem construct_center_mark_radial_path {d p:ℕ} (hd:2≤d) (hp:0<p)
    {c a u v χ:ℝ→ℂ} {ψ:ℝ→ℂ→ℂ}
    (hc:ContinuousOn c (Ico (0:ℝ) 1))
    (huC:ContinuousOn u (Ico (0:ℝ) 1))
    (hψ:∀ t∈Ico (0:ℝ) 1,TendstoLocallyUniformlyOn ψ (ψ t) (𝓝[Ico (0:ℝ) 1] t) (ball 0 1))
    (hu0:u 0=0) (hv0:v 0=0)
    (hμ:∀ t∈Ico (0:ℝ) 1,cycleMultiplier d (c t) (a t) p=((t^(d-1):ℝ):ℂ))
    (hData:∀ t∈Ico (0:ℝ) 1,
      ∃ G:BasinDisc (fatouComponent d (c t) (c t)) (a t),
        ψ t=G.ψ ∧
        c t∈interior (filledJuliaSet d (c t)) ∧
        a t∈fatouComponent d (c t) (c t) ∧
        (criticalIter d (c t))^[p] (a t)=a t ∧
        (criticalIter d (c t))^[p] '' fatouComponent d (c t) (c t)=fatouComponent d (c t) (c t) ∧
        (∀ j:ℕ,0<j→j<p→
          (criticalIter d (c t))^[j] '' fatouComponent d (c t) (c t)≠fatouComponent d (c t) (c t)) ∧
        ‖u t‖<1 ∧ ‖v t‖<1 ∧ ‖χ t‖=1 ∧
        (criticalIter d (c t))^[p-1] (G.ψ (u t))=0 ∧
        -v t=χ t*(-u t)^d ∧
        ∀ w∈ball (0:ℂ) 1,G.φ ((criticalIter d (c t))^[p] (G.ψ w))=
          m (-(v t)) (χ t*(m (u t) w)^d))
    {η₀ q:ℂ} (hη₀:‖η₀‖=1) (hηχ:χ 0*(-η₀)^d= -η₀)
    (hηLim:Tendsto (fun t:ℝ=>u t/(‖u t‖:ℂ)) (𝓝[>] 0) (𝓝 η₀))
    (hqFix:(criticalIter d (c 0))^[p] q=q)
    (hqRep:1<‖cycleMultiplier d (c 0) q p‖)
    (hqLand:Tendsto (fun x:ℝ=>ψ 0 (η₀*(x:ℂ))) (𝓝[>] (-1)) (𝓝 q)) :
    ∃ z:ℝ→ℂ,z 0=q ∧ ContinuousOn z (Ico (0:ℝ) 1) ∧
      (∀ t∈Ico (0:ℝ) 1,(criticalIter d (c t))^[p] (z t)=z t ∧
        1<‖cycleMultiplier d (c t) (z t) p‖) ∧
      Tendsto (fun t:ℝ=>‖cycleMultiplier d (c t) (z t) p‖) (𝓝[<] (1:ℝ)) (𝓝 1) := by
  let I := Ico (0:ℝ) 1
  let r := fun t:ℝ=>‖u t‖
  let η := fun t:ℝ=>if t=0 then η₀ else u t/(‖u t‖:ℂ)
  have hrC : ContinuousOn r I := huC.norm
  have htμ (t:ℝ) (ht:t∈I) : ‖cycleMultiplier d (c t) (a t) p‖<1 := by
    rw [hμ t ht,norm_real,Real.norm_of_nonneg (pow_nonneg ht.1 _)]
    exact pow_lt_one₀ ht.1 ht.2 (by omega)
  have hPos (t:ℝ) (ht:t∈Ioo (0:ℝ) 1) :
      0<r t ∧ (t^(d-1):ℝ)=criticalMultiplier d (r t) ∧
      ∃ z:ℂ,z∈frontier (fatouComponent d (c t) (c t)) ∧
        (criticalIter d (c t))^[p] z=z ∧
        1<‖cycleMultiplier d (c t) z p‖ ∧
        ‖cycleMultiplier d (c t) z p‖≤(boundarySlope d (r t))^5 ∧
        Tendsto (fun x:ℝ=>ψ t (η t*(x:ℂ))) (𝓝[>] (-1)) (𝓝 z) := by
    have htI : t∈I := ⟨ht.1.le,ht.2⟩
    obtain ⟨G,hψG,hcI,haU,hFix,hPer,hMin,hu,hv,hχ,hCrit,hV,hEq⟩ := hData t htI
    obtain ⟨huPos,hM,z,hFr,hzFix,hzRep,hB,hL⟩ :=
      selected_positive_return_boundary_mark hd hcI hp hPer hMin haU hFix
        (pow_pos ht.1 _) (pow_lt_one₀ ht.1.le ht.2 (by omega)) (hμ t htI) G hu hCrit
    exact ⟨huPos,hM,z,hFr,hzFix,hzRep,hB,by simpa [η,ht.1.ne',hψG] using hL⟩
  have hηC : ContinuousOn η I := radial_direction_continuous huC
    (fun t ht=>norm_pos_iff.mp (hPos t ht).1) hηLim
  have hModel (t:ℝ) (ht:t∈I) :
      ‖η t‖=1 ∧ u t=η t*(‖u t‖:ℂ) ∧ v t=η t*(‖u t‖^d:ℝ) ∧ χ t*(-η t)^d= -η t := by
    by_cases h:t=0
    · subst t;simpa [η,hu0,hv0,zero_pow (by omega:d≠0)] using ⟨hη₀,hηχ⟩
    · have ht' : 0<t := lt_of_le_of_ne ht.1 (Ne.symm h)
      obtain ⟨G,hψG,hcI,haU,hFix,hPer,hMin,hu,hv,hχ,hCrit,hV,hEq⟩ := hData t ht
      have hD := actual_positive_factor_direction hd hPer hFix (pow_pos ht' _) (hμ t ht) G hu hv hχ hV hEq
      exact (by simpa [η,h] using hD.2)
  have hReal (t:ℝ) (ht:t∈I) : ∀ x∈Ioo (-1:ℝ) 0,
      x<returnMap d (r t) x ∧
      (criticalIter d (c t))^[p] (ψ t (η t*(x:ℂ)))=
        ψ t (η t*(returnMap d (r t) x:ℂ)) := by
    obtain ⟨G,hψG,hcI,haU,hFix,hPer,hMin,hu,hv,hχ,hCrit,hV,hEq⟩ := hData t ht
    obtain ⟨hηU,hUeq,hVeq,hχeq⟩ := hModel t ht
    simpa [r,hψG] using actual_real_radius_conjugacy hd hPer hFix (htμ t ht) G hu hv hηU hUeq hVeq hχeq hEq
  have hzExists (t:ℝ) (ht:t∈I) :
      ∃ z:ℂ, (t=0→z=q) ∧ (criticalIter d (c t))^[p] z=z ∧
        1<‖cycleMultiplier d (c t) z p‖ ∧
        (0<t→‖cycleMultiplier d (c t) z p‖≤(boundarySlope d (r t))^5) ∧
        Tendsto (fun x:ℝ=>ψ t (η t*(x:ℂ))) (𝓝[>] (-1)) (𝓝 z) := by
    by_cases h:t=0
    · subst t
      exact ⟨q,fun _=>rfl,hqFix,hqRep,(by norm_num),by simpa [η] using hqLand⟩
    · have ht' : 0<t := lt_of_le_of_ne ht.1 (Ne.symm h)
      obtain ⟨_,_,z,_,hFix,hRep,hB,hL⟩ := hPos t ⟨ht',ht.2⟩
      exact ⟨z,fun h'=>False.elim (h h'),hFix,hRep,fun _=>hB,hL⟩
  classical
  let z : ℝ→ℂ := fun t=>if ht:t∈I then Classical.choose (hzExists t ht) else 0
  have hzData (t:ℝ) (ht:t∈I) := by
    have h := Classical.choose_spec (hzExists t ht)
    rw [←show z t=Classical.choose (hzExists t ht) by simp [z,ht]] at h
    exact h
  have hz0 : z 0=q := (hzData 0 (by norm_num [I])).1 rfl
  have hzC : ContinuousOn z I := actual_radial_mark_path_continuous hd hp hc hηC hrC
    (fun t ht=>(hModel t ht).1)
    (fun t ht=>⟨norm_nonneg _,by obtain ⟨G,_,_,_,_,_,_,hu,_⟩ := hData t ht;exact hu⟩)
    (fun t ht=>by obtain ⟨G,hψG,_⟩ := hData t ht;rw [hψG];exact G.ψholo) hψ
    (fun t ht=>(hzData t ht).2.1) (fun t ht=>(hzData t ht).2.2.1)
    (fun t ht=>(hzData t ht).2.2.2.2)
    (fun t ht x hx=>(hReal t ht x hx).1) (fun t ht x hx=>(hReal t ht x hx).2)
  have hNear : ∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),t∈Ioo (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht ht'
    exact ⟨ht',ht⟩
  have hEqEv : ∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),0≤r t ∧ r t<1 ∧
      (1-r t^(2*d))*(t^(d-1):ℝ)=(d:ℝ)*r t^(d-1)*(1-r t^2) := by
    filter_upwards [hNear] with t ht
    have htI : t∈I := ⟨ht.1.le,ht.2⟩
    obtain ⟨G,_,_,_,_,_,_,hu,_⟩ := hData t htI
    have hEq := (hPos t ht).2.1
    refine ⟨norm_nonneg _,hu,?_⟩
    rw [hEq]
    exact critical_multiplier_product hd (norm_nonneg _) hu
  have htPow : Tendsto (fun t:ℝ=>t^(d-1)) (𝓝[<] (1:ℝ)) (𝓝 1) := by
    have hC : Continuous (fun t:ℝ=>t^(d-1)) := by fun_prop
    have h := hC.continuousAt (x:=(1:ℝ))
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have hrLim := criticalRadius_tends_one hd hEqEv htPow
  have hSLim := (boundarySlope_tendsto_one (by omega:0<d)).comp hrLim
  have hUp : Tendsto (fun t:ℝ=>(boundarySlope d (r t))^5) (𝓝[<] (1:ℝ)) (𝓝 1) := by simpa using hSLim.pow 5
  have hLow : ∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),1≤‖cycleMultiplier d (c t) (z t) p‖ :=
    hNear.mono fun t ht=>(hzData t ⟨ht.1.le,ht.2⟩).2.2.1.le
  have hUpper : ∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),‖cycleMultiplier d (c t) (z t) p‖≤(boundarySlope d (r t))^5 :=
    hNear.mono fun t ht=>(hzData t ⟨ht.1.le,ht.2⟩).2.2.2.1 ht.1
  exact ⟨z,hz0,hzC,fun t ht=>⟨(hzData t ht).2.1,(hzData t ht).2.2.1⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp hLow hUpper⟩

end GeneralMultibrot.RadialPathConstruction

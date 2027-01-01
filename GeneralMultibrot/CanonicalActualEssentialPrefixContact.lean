/-
Private general-degree Multibrot. Complete actual AL6.3 essential
endpoint replacement from a true coarse-side start to the original
physical nonperiodic contact.  The new exact inverse essential
representative has a verified lower real coarse limit.  Connect its
terminal truncation to the old terminal truncation through the
actual common LOW rectangle at the true other fine end, lifted
back through the original transition and the pinned coarse lift.
There is no free coarse component/deck assumption.
-/
module
public import GeneralMultibrot.CanonicalActualEssentialPrefixSlide

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal
set_option maxHeartbeats 2300000

/-- The actual short lower segment of a lifted proper path, with
continuous completion at its true real endpoint. Its whole positive
projection is the original selected fine path in the avoiding set. -/
theorem actual_lower_segment_of_coarse_lift {Y : Set ℂ} {N : Filter ℂ}
    {P Q T : ℂ→ℂ} {h k e : ℝ} (B : AF Y N Q k)
    {J L : Set ℝ} (β : ProperIdealPath h 0 e J L)
    (Td : DifferentiableOn ℂ T (S h)) (Tm : MapsTo T (S h) (S k))
    (Te : ∀ z∈S h,Q (T z)=P z)
    {y : ℝ} (hStart : Tendsto (T∘(actualProperPath β).extend) (𝓝[>] (0:ℝ)) (𝓝[S k] (y:ℂ)))
    {D : Set ℂ} (hβ : ∀ v∈Ioo (0:I) 1,P (β.path v)∈D)
    {t : I} (ht : t∈Ioo (0:I) 1) :
    ∃ η : Path (y:ℂ) (T (β.path t)),∀ v:I,0<v→η v∈S k∧Q (η v)∈D := by
  let βP := actualProperPath β
  let g : ℝ→ℂ := fun v=>T (βP.extend ((t:ℝ)*v))
  have ht0 : 0<(t:ℝ) := ht.1
  have ht1 : (t:ℝ)<1 := ht.2
  have hTime (v : ℝ) (hv : v∈Ioo (0:ℝ) 1) : (t:ℝ)*v∈Ioo (0:ℝ) 1 :=
    ⟨mul_pos ht0 hv.1,(mul_lt_of_lt_one_right ht0 hv.2).trans ht1⟩
  have hm0 : MapsTo (fun v :ℝ=>βP.extend ((t:ℝ)*v)) (Ioo 0 1) (S h) := by
    intro v hv
    change βP.extend ((t:ℝ)*v)∈S h
    rw [Path.extend_apply _ ⟨(hTime v hv).1.le,(hTime v hv).2.le⟩]
    exact β.interior _ (hTime v hv)
  have hc : Continuous (fun v:ℝ=>βP.extend ((t:ℝ)*v)) := βP.continuous_extend.comp (by fun_prop)
  have gc : ContinuousOn g (Ioo 0 1) := Td.continuousOn.comp hc.continuousOn hm0
  have gL : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (y:ℂ)) :=
    (hStart.mono_right nhdsWithin_le_nhds).comp (actual_positive_scale_lower_nhds ht0)
  have hG1 : βP.extend ((t:ℝ)*1)=β.path t := by rw [mul_one,Path.extend_apply _ t.2];rfl
  have gR : Tendsto g (𝓝[<] (1:ℝ)) (𝓝 (T (β.path t))) := by
    have hc₁ := Td.continuousOn.continuousAt (isOpen_S h |>.mem_nhds (β.interior t ht))
    have he : Tendsto (fun v:ℝ=>βP.extend ((t:ℝ)*v)) (𝓝[<] (1:ℝ)) (𝓝 (β.path t)) := by
      have hh := (hc.continuousAt (x:=(1:ℝ))).tendsto.mono_left
        (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
      change Tendsto (fun v:ℝ=>βP.extend ((t:ℝ)*v)) (𝓝[<] 1) (𝓝 (βP.extend ((t:ℝ)*1))) at hh
      rwa [hG1] at hh
    exact hc₁.tendsto.comp he
  let η := Path.ofContinuousOnIoo one_pos gc gL gR
  refine ⟨η,?_⟩
  intro v hv
  by_cases h1 : v=1
  · subst v;rw [η.target,Te _ (β.interior t ht)]
    exact ⟨Tm (β.interior t ht),hβ t ht⟩
  have hvi : v∈Ioo (0:I) 1 := ⟨hv,lt_of_le_of_ne (unitInterval.le_one v) h1⟩
  have he := Path.ofContinuousOnIoo_apply_of_mem_Ioo (show (0:ℝ)<1 from one_pos) gc gL gR hvi
  have hv' : (v:ℝ)∈Ioo (0:ℝ) 1 := hvi
  have heq : η v=g (v:ℝ) := by simpa [η,AffineMap.lineMap_apply_ring] using he
  rw [heq]
  change T (βP.extend ((t:ℝ)*(v:ℝ)))∈S k ∧ Q (T (βP.extend ((t:ℝ)*(v:ℝ))))∈D
  rw [Path.extend_apply _ ⟨(hTime _ hv').1.le,(hTime _ hv').2.le⟩]
  change T (β.path ⟨(t:ℝ)*(v:ℝ),⟨(hTime _ hv').1.le,(hTime _ hv').2.le⟩⟩)∈S k ∧
    Q (T (β.path ⟨(t:ℝ)*(v:ℝ),⟨(hTime _ hv').1.le,(hTime _ hv').2.le⟩⟩))∈D
  exact ⟨Tm (β.interior _ (hTime _ hv')),by rw [Te _ (β.interior _ (hTime _ hv'))];exact hβ _ (hTime _ hv')⟩

/-- Attach the true essential avoiding replacement to the original
actual coarse contact. The far endpoint can be on the original
fine flower or another via the actual transition. Convex low
rectangle joins and the actual terminal coarse segment keep the
same lifted avoiding component. -/
theorem actual_essential_prefix_join_contact {Y Z : Set ℂ} {N N' M : Filter ℂ}
    {P P' Q T R U : ℂ→ℂ} {h j k e : ℝ}
    (A' : AF Z N' P' j) (B : AF Y M Q k)
    (L : Lift P P' h j T R)
    {J K J' K' : Set ℝ} (α : ProperIdealPath h 0 e J K)
    (β : ProperIdealPath h 0 e J' K')
    {x y : ℝ} {b : S k}
    (oldCoarse : Path (x:ℂ) (b:ℂ))
    (hCoarse : ∀ t:I,0<t → oldCoarse t∈S k)
    (Ud : DifferentiableOn ℂ U (S h)) (Um : MapsTo U (S h) (S k))
    (Ue : ∀ z∈S h,Q (U z)=P z)
    (hOldEq : ∀ t∈Ioo (0:I) 1,U (α.path t)=oldCoarse t)
    (hStart : Tendsto (U∘(actualProperPath β).extend) (𝓝[>] (0:ℝ)) (𝓝[S k] (y:ℂ)))
    {D : Set ℂ} (hD : IsOpen D) (hb : Q b∈D)
    (hβ : ∀ t∈Ioo (0:I) 1,P (β.path t)∈D)
    {l u τ p q : ℝ} (hτ : 0<τ)
    (hp : p∈Ioo l u) (hq : q∈Ioo l u)
    (hαEnd : Tendsto (T∘(actualProperPath α).extend) (𝓝[<] 1) (𝓝[S j] (p:ℂ)))
    (hβEnd : Tendsto (T∘(actualProperPath β).extend) (𝓝[<] 1) (𝓝[S j] (q:ℂ)))
    (hLow : ∀ z∈S j,z∈lowRect l u τ→P' z∈D) :
    ∃ η : Path (y:ℂ) (b:ℂ),∀ v:I,0<v→η v∈S k∧Q (η v)∈D := by
  have hc : ContinuousOn Q (S k) := B.diff.continuousOn
  have hbc : ContinuousAt Q b := hc.continuousAt ((isOpen_S k).mem_nhds b.2)
  have hOldL : Tendsto (Q∘oldCoarse.extend) (𝓝 (1:ℝ)) (𝓝 (Q b)) := by
    have hh : Tendsto oldCoarse.extend (𝓝 (1:ℝ)) (𝓝 (b:ℂ)) := by
      simpa [Path.extend_one] using (oldCoarse.continuous_extend.continuousAt (x:=(1:ℝ))).tendsto
    exact hbc.tendsto.comp hh
  obtain ⟨ε,hε,hNear⟩ := Metric.mem_nhds_iff.mp (hOldL.eventually (hD.mem_nhds hb))
  have hsEv := actual_tendsto_low_rect hτ hp hαEnd
  have htEv := actual_tendsto_low_rect hτ hq hβEnd
  have hsN : ∀ᶠ v:ℝ in 𝓝[<] 1,v∈Ioo (max (1/2) (1-ε)) 1 :=
    Ioo_mem_nhdsLT (max_lt (by norm_num) (sub_lt_self _ hε))
  have htN : ∀ᶠ v:ℝ in 𝓝[<] 1,v∈Ioo (1/2:ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨s,hs,hLs⟩ := (hsN.and hsEv).exists
  obtain ⟨t,ht,hLt⟩ := (htN.and htEv).exists
  have hsi : s∈Ioo (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<1/2).trans ((le_max_left _ _).trans_lt hs.1),hs.2⟩
  have hti : t∈Ioo (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<1/2).trans ht.1,ht.2⟩
  let s₀ : I := ⟨s,⟨hsi.1.le,hsi.2.le⟩⟩
  let t₀ : I := ⟨t,⟨hti.1.le,hti.2.le⟩⟩
  let z : S h := ⟨α.path s₀,α.interior _ hsi⟩
  let w : S h := ⟨β.path t₀,β.interior _ hti⟩
  have hzL : T z∈lowRect l u τ := by
    change T (α.path s₀)∈lowRect l u τ
    change T ((actualProperPath α).extend s)∈lowRect l u τ at hLs
    rwa [Path.extend_apply _ ⟨hsi.1.le,hsi.2.le⟩] at hLs
  have hwL : T w∈lowRect l u τ := by
    change T (β.path t₀)∈lowRect l u τ
    change T ((actualProperPath β).extend t)∈lowRect l u τ at hLt
    rwa [Path.extend_apply _ ⟨hti.1.le,hti.2.le⟩] at hLt
  have hJoin : JoinedIn (Subtype.val ⁻¹' (P⁻¹' D) : Set (S h)) w z :=
    actual_fine_far_rectangle_join A' L hwL hzL hLow
  have hJoin' := actual_lift_joined_pair Ud Um Ue hJoin
  have hSeg : ∀ v∈Icc s₀ (1:I),oldCoarse v∈S k := fun v hv=>hCoarse v (hsi.1.trans_le hv.1)
  have hSegD : ∀ v∈Icc s₀ (1:I),Q (oldCoarse v)∈D := by
    intro v hv
    have hvB : (v:ℝ)∈ball (1:ℝ) ε := by
      rw [mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr v.2.2)]
      have hsE := (le_max_right (1/2:ℝ) (1-ε)).trans_lt hs.1
      have hv' : s≤(v:ℝ) := hv.1
      linarith
    have hh := hNear hvB
    change Q (oldCoarse.extend (v:ℝ))∈D at hh
    rwa [Path.extend_apply _ v.2] at hh
  have hJ := actual_join_curve_segment oldCoarse.toContinuousMap (s:=s₀) (t:=1) s₀.2.2 hSeg hSegD
  have hEq : (⟨U z,Um z.2⟩:S k)=⟨oldCoarse s₀,hSeg s₀ ⟨le_rfl,s₀.2.2⟩⟩ :=
    Subtype.ext (hOldEq s₀ hsi)
  have hEq' : (⟨oldCoarse 1,hSeg 1 ⟨s₀.2.2,le_rfl⟩⟩:S k)=b :=
    Subtype.ext oldCoarse.target
  change JoinedIn (Subtype.val ⁻¹' (Q⁻¹' D) : Set (S k))
    ⟨oldCoarse s₀,hSeg s₀ ⟨le_rfl,s₀.2.2⟩⟩ ⟨oldCoarse 1,hSeg 1 ⟨s₀.2.2,le_rfl⟩⟩ at hJ
  rw [hEq',←hEq] at hJ
  obtain ⟨ν,hν⟩ := hJoin'.trans hJ
  obtain ⟨η,hη⟩ := actual_lower_segment_of_coarse_lift B β Ud Um Ue hStart hβ (t:=t₀) hti
  let ν₀ := ν.map continuous_subtype_val
  let μ := η.trans ν₀
  refine ⟨μ,?_⟩
  intro v hv
  change (η.trans ν₀) v∈S k∧Q ((η.trans ν₀) v)∈D
  rw [Path.trans_apply]
  split_ifs with he
  · exact hη _ (by change 0<2*(v:ℝ);exact mul_pos (by norm_num) hv)
  · exact ⟨(ν _).2,hν _⟩

end GeneralMultibrot.CanonicalFullContinuum

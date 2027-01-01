/-
Actual noncut theorem at a fixed-angle landing, in all degrees.
The explicit omitted-pair estimate is the sole input until the elementary
Schottky proof is imported in the unconditional wrapper.
-/
module
public import GeneralMultibrot.ActualBetaPreimageDensityCore
public import GeneralMultibrot.ActualFixedRayUniqueness
public import GeneralMultibrot.ActualCutPointRayAccessibility
public import GeneralMultibrot.ActualDynamicalRaySectors

@[expose] public section
open Set Filter Metric Topology Function Complex
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualBetaPreimageDensityCore GeneralMultibrot.ActualFixedRayUniqueness
open GeneralMultibrot.ActualCutPointRayAccessibility GeneralMultibrot.LittleCycleFullness
namespace GeneralMultibrot.ActualBetaNoncutCore
set_option maxHeartbeats 1600000

/-- A nonempty separated piece of the punctured filled set necessarily
contains an actual Julia boundary point. -/
theorem piece_meets_boundary {K D : Set ℂ} (hK : IsCompact K) {b : ℂ}
    (hDK : D⊆K) (hbD : b∉D) (hD : IsClosed (D∪{b})) (hKD : IsClosed (K\D))
    (hne : D.Nonempty) : (D∩frontier K).Nonempty := by
  by_contra! hNo
  have hDI : D⊆interior K := by
    intro z hz
    by_contra he
    have hh : z∈D∩frontier K := ⟨hz,subset_closure (hDK hz),he⟩
    rw [hNo] at hh;exact hh
  have hDeq : D=interior K∩(K\D)ᶜ := by
    ext z
    constructor
    · intro hz;exact ⟨hDI hz,fun h=>h.2 hz⟩
    · rintro ⟨hz,hzn⟩
      by_contra he
      exact hzn ⟨interior_subset hz,he⟩
  have hDo : IsOpen D := hDeq ▸ isOpen_interior.inter hKD.isOpen_compl
  have hcl : closure D⊆D∪{b} := closure_minimal subset_union_left hD
  have hfr : frontier D⊆{b} := by
    intro z hz
    exact (hcl hz.1).resolve_left (fun h=>hz.2 (hDo.interior_eq.symm ▸ h))
  have hfill : TauCeti.filledHull ({b}:Set ℂ)={b} :=
    TauCeti.filledHull_eq_self
      (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) b).isPreconnected
      (unbounded_compl_of_bounded (isCompact_singleton (x:=b)).isBounded)
  have hs := TauCeti.subset_filledHull_of_frontier_subset (hK.isBounded.subset hDK) hfr
  rw [hfill] at hs
  obtain ⟨z,hz⟩ := hne
  exact hbD (hs hz ▸ hz)

/-- Density of actual preimages yields a true landed ray in any of the
nonempty separated punctured pieces. -/
theorem piece_contains_landed_ray {d : ℕ} (hd : 2≤d) (hSch : SchottkyDiskBound)
    {c b : ℂ} (hc : c∈multibrotSet d) (hb : b≠0)
    (hfix : criticalIter d c b=b) {A : ℝ} (hA : A∈landingAngles d hd c b)
    {D : Set ℂ} (hDK : D⊆filledJuliaSet d c) (hbD : b∉D)
    (hD : IsClosed (D∪{b})) (hKD : IsClosed (filledJuliaSet d c\D)) (hne : D.Nonempty) :
    ∃ y∈D,∃ θ,θ∈landingAngles d hd c y := by
  obtain ⟨z,hz,hzJ⟩ := piece_meets_boundary (isCompact_filledJuliaSet hd c) hDK hbD hD hKD hne
  have hzO : z∈(filledJuliaSet d c\D)ᶜ := fun h=>h.2 hz
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.1 hKD.isOpen_compl z hzO
  obtain ⟨n,y,hy,hiter⟩ := fixed_preimages_dense_boundary hd hSch hb hfix hzJ hδ
  obtain ⟨θ,hθ⟩ := iterate_preimage_of_ray_landing_has_ray hd hc hA hiter
  have hyK : y∈filledJuliaSet d c := by
    have hyJ := landing_mem_boundary hd (globalChart d hd) hc (norm_phaseAngle θ) hθ
    have h := hyJ.1
    rwa [(isClosed_filledJuliaSet hd c).closure_eq] at h
  have hyD : y∈D := by
    by_contra he
    exact hsub (mem_ball_iff_norm.2 hy) ⟨hyK,he⟩
  exact ⟨y,hyD,θ,hθ⟩

/-- Noncut of any true fixed-angle landing, assuming only the explicit
Schottky estimate, no general Julia local connectivity. -/
theorem beta_noncut_of_schottky {d : ℕ} (hd : 2≤d) (hSch : SchottkyDiskBound)
    {c b : ℂ} (hc : c∈multibrotSet d) (hb : b≠0)
    (hfix : criticalIter d c b=b) {A : ℝ} (hA : A∈landingAngles d hd c b)
    (hAP : (phaseAngle A)^d=phaseAngle A) : IsConnected (filledJuliaSet d c\{b}) := by
  let K := filledJuliaSet d c
  let V := K\{b}
  have hbK : b∈K := by
    have h := (landing_mem_boundary hd (globalChart d hd) hc (norm_phaseAngle A) hA).1
    rwa [(isClosed_filledJuliaSet hd c).closure_eq] at h
  obtain ⟨v,hvb,hvfix⟩ := exists_distinct_fixed_preimage hd hb hfix
  obtain ⟨θv,hθv⟩ := preimage_of_ray_landing_has_ray hd hc hA hvfix
  have hvK : v∈K := by
    have h := (landing_mem_boundary hd (globalChart d hd) hc (norm_phaseAngle θv) hθv).1
    rwa [(isClosed_filledJuliaSet hd c).closure_eq] at h
  have hp1 : IsPeriodicPt (criticalIter d c) 1 b := hfix
  have hp : ExactPeriodicPoint d c b 1 := by
    refine ⟨one_pos,?_⟩
    exact le_antisymm (hp1.minimalPeriod_le one_pos) (hp1.minimalPeriod_pos one_pos)
  have hμ : cycleMultiplier d c b 1≠0 := by
    rw [cycleMultiplier_one]
    exact mul_ne_zero (by exact_mod_cast (show d≠0 by omega)) (pow_ne_zero _ hb)
  refine ⟨⟨v,hvK,hvb⟩,?_⟩
  change IsPreconnected V
  by_contra hcon
  rw [isPreconnected_closed_iff] at hcon
  push_neg at hcon
  obtain ⟨s,t,hs,ht,hcover,hsn,htn,hdis⟩ := hcon
  have hst : ∀ z∈V,z∈s→z∉t := fun z hz hzS hzT=>by
    have hh : z∈V∩(s∩t) := ⟨hz,hzS,hzT⟩
    rw [hdis] at hh;exact hh
  let D := V∩s
  let E := V∩t
  have make (s t : Set ℂ) (hs : IsClosed s) (ht : IsClosed t)
      (hcover : V⊆s∪t) (hdis : ∀ z∈V,z∈s→z∉t) :
      V∩s⊆K ∧ b∉V∩s ∧ IsClosed ((V∩s)∪{b}) ∧ IsClosed (K\(V∩s)) := by
    refine ⟨fun _ hz=>hz.1.1,fun hz=>hz.1.2 rfl,?_,?_⟩
    · have he : (V∩s)∪{b}=(K∩s)∪{b} := by
        ext z;constructor
        · rintro (hz|hz)
          · exact Or.inl ⟨hz.1.1,hz.2⟩
          · exact Or.inr hz
        · rintro (hz|hz)
          · by_cases hzB : z=b
            · exact Or.inr hzB
            · exact Or.inl ⟨⟨hz.1,hzB⟩,hz.2⟩
          · exact Or.inr hz
      rw [he];exact ((isClosed_filledJuliaSet hd c).inter hs).union isClosed_singleton
    · have he : K\(V∩s)=(K∩t)∪{b} := by
        ext z;constructor
        · rintro ⟨hzK,hzN⟩
          by_cases hzB : z=b
          · exact Or.inr hzB
          · exact Or.inl ⟨hzK,(hcover ⟨hzK,hzB⟩).resolve_left (fun h=>hzN ⟨⟨hzK,hzB⟩,h⟩)⟩
        · rintro (hz|hz)
          · exact ⟨hz.1,fun hzS=>hdis z hzS.1 hzS.2 hz.2⟩
          · rw [show z=b from hz];exact ⟨hbK,fun hzS=>hzS.1.2 rfl⟩
      rw [he];exact ((isClosed_filledJuliaSet hd c).inter ht).union isClosed_singleton
  obtain ⟨hDK,hbD,hDc,hKD⟩ := make s t hs ht hcover hst
  obtain ⟨hEK,hbE,hEc,hKE⟩ := make t s ht hs (by rwa [union_comm t s]) (fun z hz hzt hzs=>hst z hz hzs hzt)
  obtain ⟨y,hy,α,hα⟩ := piece_contains_landed_ray hd hSch hc hb hfix hA hDK hbD hDc hKD hsn
  obtain ⟨y',hy',β,hβ⟩ := piece_contains_landed_ray hd hSch hc hb hfix hA hEK hbE hEc hKE htn
  have hyN : y∉E := fun he=>hst y hy.1 hy.2 he.2
  have hy'N : y'∉D := fun he=>hst y' hy'.1 he.2 hy'.2
  have hyb : y≠b := hy.1.2
  have hy'b : y'≠b := hy'.1.2
  obtain ⟨j,hαβ,hβα1⟩ := normalize_angle_interval α β
  let β' := β+(j:ℝ)
  have hβ' : β'∈landingAngles d hd c y' := landingAngles_add_int hβ j
  have hαβ' : α<β' := by
    refine lt_of_le_of_ne hαβ ?_
    intro he
    have hβ'' : α∈landingAngles d hd c y' := he.symm ▸ hβ'
    have heq : y=y' := tendsto_nhds_unique hα hβ''
    exact hy'N (heq ▸ hy)
  obtain ⟨θ₁,hθ₁,hL₁⟩ := actual_ray_between_separate_pieces hd hc hbK hDK hbD hDc hKD hαβ' hα hβ' hy hy'N hy'b
  have hα1 : α+1∈landingAngles d hd c y := by simpa only [Int.cast_one] using landingAngles_add_int hα 1
  obtain ⟨θ₂,hθ₂,hL₂⟩ := actual_ray_between_separate_pieces hd hc hbK hEK hbE hEc hKE hβα1 hβ' hα1 hy' hyN hyb
  have hEq := (only_landing_phase_of_fixed_anchor hd hc hb hp hμ hA hAP θ₁ hL₁).trans
    (only_landing_phase_of_fixed_anchor hd hc hb hp hμ hA hAP θ₂ hL₂).symm
  obtain ⟨k,hk⟩ := phaseAngle_eq_iff.1 hEq
  have hk0 : (k:ℝ)<0 := by linarith [hθ₁.2,hθ₂.1]
  have hk1 : (-1:ℝ)<k := by linarith [hθ₁.1,hθ₂.2]
  have hk0' : k<0 := by exact_mod_cast hk0
  have hk1' : -1<k := by exact_mod_cast hk1
  omega
end GeneralMultibrot.ActualBetaNoncutCore

/-
Every cutpoint of the actual connected filled Julia set is landed by two
actual distinct external phases, in arbitrary degree. This is obtained
from real preimage density and the verified separating-access theorem,
not from general local connectivity or the assertion all rays land.
-/
module
public import GeneralMultibrot.ActualBetaNoncut
public import GeneralMultibrot.RationalRayLanding

@[expose] public section
open Set Filter Topology Complex Metric Function
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.RationalRayLanding GeneralMultibrot.ActualBetaNoncutCore
open GeneralMultibrot.ActualBetaPreimageDensityCore GeneralMultibrot.ActualCutPointRayAccessibility
open GeneralMultibrot.ActualPeriodicParameterLanding GeneralMultibrot.ActualShortestPortraitSector
namespace GeneralMultibrot.ActualCutPointTwoRays
set_option maxHeartbeats 1800000

/-- A canonical fixed-angle landing gives a nonzero fixed anchor whose
actual preimages are dense in the Julia boundary. -/
theorem exists_fixed_anchor {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d) :
    ∃ b : ℂ,b≠0 ∧ criticalIter d c b=b ∧ (0:ℝ)∈landingAngles d hd c b := by
  obtain ⟨b,hfix,hJ,hL⟩ := periodic_ray_lands hd (globalChart d hd) hc
    (u:=phaseAngle 0) (norm_phaseAngle 0) (m:=1) one_pos (by simp [phaseAngle])
  have hb : b≠0 := by
    intro he
    have hfix' : PeriodicPointOfPeriod d c b 1 := ⟨one_pos,hfix⟩
    have hμ : ‖cycleMultiplier d c b 1‖<1 := by
      rw [cycleMultiplier_one,he,zero_pow (by omega),mul_zero,norm_zero]
      norm_num
    exact hJ.2 (attracting_point_interior_filled hd hfix' hμ)
  exact ⟨b,hb,hfix,hL⟩

/-- Each nonempty separated piece of K minus a point contains a true
external ray landing, from the fixed β preimage density. -/
theorem any_piece_contains_landed_ray {d : ℕ} (hd : 2≤d)
    {c v : ℂ} (hc : c∈multibrotSet d) {D : Set ℂ}
    (hDK : D⊆filledJuliaSet d c) (hvD : v∉D)
    (hD : IsClosed (D∪{v})) (hKD : IsClosed (filledJuliaSet d c\D)) (hne : D.Nonempty) :
    ∃ y∈D,∃ θ,θ∈landingAngles d hd c y := by
  obtain ⟨b,hb,hfix,hA⟩ := exists_fixed_anchor hd hc
  obtain ⟨z,hz,hzJ⟩ := piece_meets_boundary (isCompact_filledJuliaSet hd c) hDK hvD hD hKD hne
  have hzO : z∈(filledJuliaSet d c\D)ᶜ := fun h=>h.2 hz
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.1 hKD.isOpen_compl z hzO
  obtain ⟨n,y,hy,hiter⟩ := fixed_preimages_dense_boundary hd ElementarySchottky.schottky_disk_bound hb hfix hzJ hδ
  obtain ⟨θ,hθ⟩ := iterate_preimage_of_ray_landing_has_ray hd hc hA hiter
  have hyK : y∈filledJuliaSet d c := by
    have hyJ := landing_mem_boundary hd (globalChart d hd) hc (norm_phaseAngle θ) hθ
    have h := hyJ.1
    rwa [(isClosed_filledJuliaSet hd c).closure_eq] at h
  have hyD : y∈D := by
    by_contra he
    exact hsub (mem_ball_iff_norm.2 hy) ⟨hyK,he⟩
  exact ⟨y,hyD,θ,hθ⟩

/-- Every genuine cutpoint is accessible by two distinct actual
external rays, with angular lifts in one turn in strictly increasing order. -/
theorem actual_cutpoint_has_two_rays {d : ℕ} (hd : 2≤d) {c v : ℂ}
    (hc : c∈multibrotSet d) (hvK : v∈filledJuliaSet d c)
    (hcon : ¬IsPreconnected (filledJuliaSet d c\{v})) :
    ∃ A B : ℝ,A<B ∧ B<A+1 ∧ A∈landingAngles d hd c v ∧ B∈landingAngles d hd c v ∧
      phaseAngle A≠phaseAngle B := by
  let K := filledJuliaSet d c
  let V := K\{v}
  change ¬IsPreconnected V at hcon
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
      V∩s⊆K ∧ v∉V∩s ∧ IsClosed ((V∩s)∪{v}) ∧ IsClosed (K\(V∩s)) := by
    refine ⟨fun _ hz=>hz.1.1,fun hz=>hz.1.2 rfl,?_,?_⟩
    · have he : (V∩s)∪{v}=(K∩s)∪{v} := by
        ext z;constructor
        · rintro (hz|hz)
          · exact Or.inl ⟨hz.1.1,hz.2⟩
          · exact Or.inr hz
        · rintro (hz|hz)
          · by_cases hzB : z=v
            · exact Or.inr hzB
            · exact Or.inl ⟨⟨hz.1,hzB⟩,hz.2⟩
          · exact Or.inr hz
      rw [he];exact ((isClosed_filledJuliaSet hd c).inter hs).union isClosed_singleton
    · have he : K\(V∩s)=(K∩t)∪{v} := by
        ext z;constructor
        · rintro ⟨hzK,hzN⟩
          by_cases hzB : z=v
          · exact Or.inr hzB
          · exact Or.inl ⟨hzK,(hcover ⟨hzK,hzB⟩).resolve_left (fun h=>hzN ⟨⟨hzK,hzB⟩,h⟩)⟩
        · rintro (hz|hz)
          · exact ⟨hz.1,fun hzS=>hdis z hzS.1 hzS.2 hz.2⟩
          · rw [show z=v from hz];exact ⟨hvK,fun hzS=>hzS.1.2 rfl⟩
      rw [he];exact ((isClosed_filledJuliaSet hd c).inter ht).union isClosed_singleton
  obtain ⟨hDK,hvD,hDc,hKD⟩ := make s t hs ht hcover hst
  obtain ⟨hEK,hvE,hEc,hKE⟩ := make t s ht hs (by rwa [union_comm t s]) (fun z hz hzt hzs=>hst z hz hzs hzt)
  obtain ⟨y,hy,α,hα⟩ := any_piece_contains_landed_ray hd hc hDK hvD hDc hKD hsn
  obtain ⟨y',hy',β,hβ⟩ := any_piece_contains_landed_ray hd hc hEK hvE hEc hKE htn
  have hyN : y∉E := fun he=>hst y hy.1 hy.2 he.2
  have hy'N : y'∉D := fun he=>hst y' hy'.1 he.2 hy'.2
  have hyv : y≠v := hy.1.2
  have hy'v : y'≠v := hy'.1.2
  obtain ⟨j,hαβ,hβα1⟩ := normalize_angle_interval α β
  let β' := β+(j:ℝ)
  have hβ' : β'∈landingAngles d hd c y' := landingAngles_add_int hβ j
  have hαβ' : α<β' := by
    refine lt_of_le_of_ne hαβ ?_
    intro he
    have hβ'' : α∈landingAngles d hd c y' := he.symm ▸ hβ'
    have heq : y=y' := tendsto_nhds_unique hα hβ''
    exact hy'N (heq ▸ hy)
  obtain ⟨θ₁,hθ₁,hL₁⟩ := actual_ray_between_separate_pieces hd hc hvK hDK hvD hDc hKD hαβ' hα hβ' hy hy'N hy'v
  have hα1 : α+1∈landingAngles d hd c y := by simpa only [Int.cast_one] using landingAngles_add_int hα 1
  obtain ⟨θ₂,hθ₂,hL₂⟩ := actual_ray_between_separate_pieces hd hc hvK hEK hvE hEc hKE hβα1 hβ' hα1 hy' hyN hyv
  refine ⟨θ₁,θ₂,lt_trans hθ₁.2 hθ₂.1,by linarith [hθ₁.1,hθ₂.2],hL₁,hL₂,?_⟩
  intro hEq
  obtain ⟨k,hk⟩ := phaseAngle_eq_iff.1 hEq
  have hk0 : (k:ℝ)<0 := by linarith [hθ₁.2,hθ₂.1]
  have hk1 : (-1:ℝ)<k := by linarith [hθ₁.1,hθ₂.2]
  have hk0' : k<0 := by exact_mod_cast hk0
  have hk1' : -1<k := by exact_mod_cast hk1
  omega
end GeneralMultibrot.ActualCutPointTwoRays

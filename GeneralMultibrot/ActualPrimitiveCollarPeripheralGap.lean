/- An actual proper excursion contained in one genuine broad collar
that meets no other fine mark is peripheral. The collar product is
the actual semiclosed radial product around that one compact inner
disk. Compact-away-from-core sets have positive radial height.
Radial shrinking of the same path gives one whole proper homotopy
and arbitrary compact avoidance. Source-only, no extra width or
nontriviality premise. -/
module
public import GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
public import GeneralMultibrot.ActualPrimitiveProperHomotopyEndRecovery
public import GeneralMultibrot.RouteArcCountB
@[expose] public section
noncomputable section
open Set Function Topology Metric
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery (J I₀)
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (actual_uniform_proper)
open GeneralMultibrot.ActualPrimitiveProperHomotopyEndRecovery (proper_avoids_uniform)
open GeneralMultibrot.RouteArcCount
namespace GeneralMultibrot.ActualPrimitiveCollarPeripheralGap
variable {W K X:Set ℂ}
variable (hW:IsCompact (closure W))(hK:Disjoint X K)(hSub:closure W\K⊆X)
local notation "H"=>{r:ℝ // r∈Ioc (0:ℝ) 1}
local notation "B"=>{z:ℂ // z∈frontier W}
variable (E:H×B≃ₜ↥(closure W\K))
def inc(z:↥(closure W\K)):X:=⟨z,hSub z.property⟩
variable (γ:J→X)(hγ:IsProperMap γ)(hRange:∀t:J,(γ t:ℂ)∈closure W)
def corePath (hK' : Disjoint X K) (γ' : J→X) (hRange' : ∀t:J,(γ' t:ℂ)∈closure W) (t:J):↥(closure W\K):=
  ⟨γ' t,hRange' t,fun hz=>disjoint_left.1 hK' (γ' t).property hz⟩
def coord (hK' : Disjoint X K) (E' : H×B≃ₜ↥(closure W\K)) (γ' : J→X)
    (hRange' : ∀t:J,(γ' t:ℂ)∈closure W) (t:J):H×B:=E'.symm (corePath hK' γ' hRange' t)
theorem coord_cont (hK : Disjoint X K) (E : H×B≃ₜ↥(closure W\K))
    (γ : J→X) (hγ : IsProperMap γ) (hRange : ∀ t:J,(γ t:ℂ)∈closure W) :
    Continuous (coord hK E γ hRange) :=
  E.symm.continuous.comp ((continuous_subtype_val.comp hγ.continuous).subtype_mk _)
theorem actual_height_gap (hK : Disjoint X K) (hSub : closure W\K⊆X)
    (E : H×B≃ₜ↥(closure W\K)) (C : Set X) (hC : IsCompact C) :
    ∃r>0,∀z∈C,∀u:H×B,((inc hSub (E u))=z) → r≤(u.1:ℝ):=by
  let C₀ : Set X := C ∩ (Subtype.val : X → ℂ) ⁻¹' closure W
  have hC₀ : IsCompact C₀ :=
    hC.inter_right (isClosed_closure.preimage
      (continuous_subtype_val : Continuous (fun z : X => (z:ℂ))))
  let f : C₀ → ↥(closure W\K) := fun z =>
    ⟨((z:X):ℂ), z.property.2, fun hz => disjoint_left.1 hK (z:X).property hz⟩
  have hf₀ : Continuous (fun z : C₀ => ((z:X):ℂ)) :=
    (continuous_subtype_val : Continuous (fun z : X => (z:ℂ))).comp
      (continuous_subtype_val : Continuous (fun z : C₀ => (z:X)))
  have hf : Continuous f := hf₀.subtype_mk _
  let height : C₀ → ℝ := fun z => ((E.symm (f z)).1:ℝ)
  have hh₀ : Continuous (fun u : H × B => (u.1:ℝ)) :=
    (continuous_subtype_val : Continuous (fun t : H => (t:ℝ))).comp continuous_fst
  have hh : Continuous height := hh₀.comp (E.symm.continuous.comp hf)
  letI : CompactSpace C₀ := isCompact_iff_compactSpace.1 hC₀
  let heights : Set ℝ := Set.range height
  have hHeights : IsCompact heights := isCompact_range hh
  have fromCollar (z : X) (hz : z∈C) (u : H×B) (he : inc hSub (E u)=z) :
      (u.1:ℝ) ∈ heights := by
    have hz₀ : z ∈ C₀ := by
      refine ⟨hz, ?_⟩
      rw [← he]
      exact (E u).property.1
    let y : C₀ := ⟨z,hz₀⟩
    have he' : f y = E u := by
      apply Subtype.ext
      exact (congrArg (fun x : X => (x:ℂ)) he).symm
    refine ⟨y,?_⟩
    change ((E.symm (f y)).1:ℝ)=(u.1:ℝ)
    rw [he',E.symm_apply_apply]
  rcases eq_empty_or_nonempty heights with hEmpty|hNonempty
  · refine ⟨1,one_pos,fun z hz u he=>?_⟩
    have hu := fromCollar z hz u he
    rw [hEmpty] at hu
    exact False.elim hu
  · obtain ⟨r,hr,hrMin⟩ := hHeights.exists_isMinOn hNonempty continuousOn_id
    obtain ⟨z,hz⟩ := hr
    have hrPos : 0 < r := hz ▸ (E.symm (f z)).1.property.1
    exact ⟨r,hrPos,fun z hz u he=>hrMin (fromCollar z hz u he)⟩

theorem actual_low_height (hW : IsCompact (closure W)) (hK : Disjoint X K)
    (hSub : closure W\K⊆X) (E : H×B≃ₜ↥(closure W\K))
    (γ : J→X) (hγ : IsProperMap γ) (hRange : ∀t:J,(γ t:ℂ)∈closure W) :
    ∀r>0,∃δ>0,∀t:J,((t:ℝ)<δ∨1-δ<(t:ℝ)) → ((coord hK E γ hRange t).1:ℝ)<r:=by
  intro r hr
  have hInc : Icc r 1 ⊆ Ioc (0:ℝ) 1 :=
    fun z hz => ⟨hr.trans_le hz.1,hz.2⟩
  let e : ↥(Icc r 1) → H := fun z => ⟨z,hInc z.property⟩
  have he : Continuous e :=
    (continuous_subtype_val : Continuous (fun z : ↥(Icc r 1) => (z:ℝ))).subtype_mk _
  letI : CompactSpace ↥(Icc r 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  letI : CompactSpace B := isCompact_iff_compactSpace.1
    (hW.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  have hIncC : Continuous (inc hSub : ↥(closure W\K) → X) :=
    (continuous_subtype_val : Continuous (fun z : ↥(closure W\K) => (z:ℂ))).subtype_mk _
  let f : ↥(Icc r 1) × B → X := fun u => inc hSub (E (e u.1,u.2))
  have hf : Continuous f := hIncC.comp (E.continuous.comp
    ((he.comp continuous_fst).prodMk continuous_snd))
  let C : Set X := Set.range f
  have hC : IsCompact C := isCompact_range hf
  let H₀ : I₀×J → X := γ ∘ Prod.snd
  have hP : IsProperMap H₀ := hγ.comp isProperMap_snd_of_compactSpace
  obtain ⟨δ,hδ,hAvoid⟩ := proper_avoids_uniform H₀ hP hC
  refine ⟨δ,hδ,fun t ht=>?_⟩
  by_contra! hn
  let u := coord hK E γ hRange t
  have hu : (u.1:ℝ) ∈ Icc r 1 := ⟨hn,u.1.property.2⟩
  let v : ↥(Icc r 1) × B := (⟨u.1,hu⟩,u.2)
  have hv : (e v.1,v.2)=u := Prod.ext (Subtype.ext rfl) rfl
  apply hAvoid 0 t ht
  refine ⟨v,?_⟩
  change inc hSub (E (e v.1,v.2))=γ t
  rw [hv]
  change inc hSub (E (E.symm (corePath hK γ hRange t)))=γ t
  rw [E.apply_symm_apply]
  rfl

theorem actual_collar_excursion_peripheral (hW : IsCompact (closure W)) (hK : Disjoint X K)
    (hSub : closure W\K⊆X) (E : H×B≃ₜ↥(closure W\K))
    (γ : J→X) (hγ : IsProperMap γ) (hRange : ∀t:J,(γ t:ℂ)∈closure W) :
    PTriv γ := by
  intro C hC
  obtain ⟨r,hr,hGap⟩ := actual_height_gap (X:=X) hK hSub E C hC
  let η : ℝ := min (r/2) (1/2)
  have hη : 0<η := lt_min (half_pos hr) (by norm_num)
  have hη₁ : η≤1 := (min_le_right _ _).trans (by norm_num)
  let β : J→H×B := coord hK E γ hRange
  have hβ : Continuous β := coord_cont hK E γ hγ hRange
  let scale : I₀→ℝ := fun s => 1-(s:ℝ)+(s:ℝ)*η
  have hScalePos (s : I₀) : 0<scale s := by
    change 0<1-(s:ℝ)+(s:ℝ)*η
    by_cases hs : (s:ℝ)=1
    · simpa only [hs,sub_self,one_mul,zero_add] using hη
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 (lt_of_le_of_ne s.property.2 hs))
        (mul_nonneg s.property.1 hη.le)
  have hScaleLe (s : I₀) : scale s≤1 := by
    change 1-(s:ℝ)+(s:ℝ)*η≤1
    nlinarith [mul_nonneg s.property.1 (sub_nonneg.2 hη₁)]
  have hScaleC : Continuous scale := by
    unfold scale
    fun_prop
  let Er : I₀×J→H := fun z =>
    ⟨scale z.1 * (β z.2).1.val,
      mul_pos (hScalePos z.1) (β z.2).1.property.1,
      (mul_le_mul_of_nonneg_right (hScaleLe z.1) (β z.2).1.property.1.le).trans
        (by simpa only [one_mul] using (β z.2).1.property.2)⟩
  have hHeight : Continuous (fun u : H×B => (u.1:ℝ)) :=
    (continuous_subtype_val : Continuous (fun z : H => (z:ℝ))).comp continuous_fst
  have hEr : Continuous Er :=
    ((hScaleC.comp continuous_fst).mul (hHeight.comp (hβ.comp continuous_snd))).subtype_mk _
  have hIncC : Continuous (inc hSub : ↥(closure W\K) → X) :=
    (continuous_subtype_val : Continuous (fun z : ↥(closure W\K) => (z:ℂ))).subtype_mk _
  let Q : I₀×J→X := fun z => inc hSub (E (Er z,(β z.2).2))
  have hQ : Continuous Q := hIncC.comp
    (E.continuous.comp (hEr.prodMk (continuous_snd.comp (hβ.comp continuous_snd))))
  have hp : IsProperMap Q := by
    apply actual_uniform_proper Q hQ
    intro D hD
    obtain ⟨u,hu,hDu⟩ := actual_height_gap hK hSub E D hD
    obtain ⟨δ,hδ,hLow⟩ := actual_low_height hW hK hSub E γ hγ hRange u hu
    refine ⟨δ,hδ,fun s t ht hmem=>?_⟩
    have hR : (β t).1.val<u := hLow t ht
    have hM : (Er (s,t):ℝ)≤(β t).1.val := by
      change scale s * (β t).1.val ≤ (β t).1.val
      exact (mul_le_mul_of_nonneg_right (hScaleLe s) (β t).1.property.1.le).trans_eq (one_mul _)
    exact (hM.trans_lt hR).not_ge (hDu (Q (s,t)) hmem (Er (s,t),(β t).2) rfl)
  let b : J→X := fun t => Q (1,t)
  refine ⟨b,⟨Q,hp,fun t=>?_,fun _=>rfl⟩,fun t ht=>?_⟩
  · have he : Er (0,t)=(β t).1 := by
      apply Subtype.ext
      change scale 0 * (β t).1.val = (β t).1.val
      simp [scale]
    change inc hSub (E (Er (0,t),(β t).2))=γ t
    rw [he]
    change inc hSub (E (E.symm (corePath hK γ hRange t)))=γ t
    rw [E.apply_symm_apply]
    rfl
  · have hR : (Er (1,t):ℝ)≤η := by
      change scale 1 * (β t).1.val ≤ η
      have hs : scale 1 = η := by simp [scale]
      rw [hs]
      exact (mul_le_mul_of_nonneg_left (β t).1.property.2 hη.le).trans_eq (mul_one _)
    exact (hR.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr))).not_ge
      (hGap (b t) ht (Er (1,t),(β t).2) rfl)

end GeneralMultibrot.ActualPrimitiveCollarPeripheralGap

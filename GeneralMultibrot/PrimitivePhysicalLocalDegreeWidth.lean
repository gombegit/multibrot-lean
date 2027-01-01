/-
SPDX-License-Identifier: Apache-2.0
Exact physical finite-cover local width. The peripheral deck integer
is read from an actual finite physical inverse fiber in a selected
compactly confined phase neighborhood. No ideal-loop count is assumed.
-/
module
public import GeneralMultibrot.PrimitivePeripheralWidth
public import GeneralMultibrot.PrimitiveActualOneStepSheets

@[expose] public section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip (UniversalEnd)
open GeneralMultibrot.PrimitivePeripheralWidth
open GeneralMultibrot.PrimitiveActualOneStepSheets
namespace GeneralMultibrot.PrimitivePhysicalLocalDegreeWidth
noncomputable section
set_option maxHeartbeats 3000000

/-- A bounded phase neighborhood whose only inverse points of the
target continuum in its closure lie in the marked source continuum
has genuine uniform confinement for nearby target points. -/
theorem confined_local_preimage {K L W O : Set ℂ} {F : ℂ→ℂ}
    (Fc : Continuous F) (hW : Bornology.IsBounded W)
    (hpre : closure W∩F⁻¹' L⊆K) (hO : O∈𝓝ˢ K) :
    ∃ V∈𝓝ˢ L,∀ z∈W,F z∈V→z∈O := by
  let C := closure W\interior O
  have hC : IsCompact C := hW.isCompact_closure.diff isOpen_interior
  have hKO : K⊆interior O := fun z hz=>mem_interior_iff_mem_nhds.mpr
    (mem_nhdsSet_iff_forall.mp hO z hz)
  let V := (F '' C)ᶜ
  have hVo : IsOpen V := (hC.image Fc).isClosed.isOpen_compl
  have hLV : L⊆V := by
    intro z hz
    rintro ⟨w,hw,rfl⟩
    exact hw.2 (hKO (hpre ⟨hw.1,hz⟩))
  refine ⟨V,hVo.mem_nhdsSet.mpr hLV,fun z hz hF=>?_⟩
  by_contra hn
  exact hF ⟨z,⟨subset_closure hz,fun h=>hn (interior_subset h)⟩,rfl⟩

/-- An actual physical local sheet census determines the precise
canonical width multiplier. This is the general-degree covering
step of the planar primitive width comparison. -/
theorem actual_local_degree_width {X Y K L W V : Set ℂ} {F P Q θ η : ℂ→ℂ}
    {h k : ℝ} {m : ℕ}
    (A : UniversalEnd X (𝓝ˢ K) θ P h)
    (B : UniversalEnd Y (𝓝ˢ L) η Q k)
    (hX : IsOpen X) (Fc : Continuous F) (Fd : DifferentiableOn ℂ F X)
    (Fder : ∀ z∈X,deriv F z≠0) (Fm : MapsTo F X Y) (Fcov : IsCoveringMap Fm.restrict)
    (hKL : MapsTo F K L)
    (hW : W∈𝓝ˢ K) (hWb : Bornology.IsBounded W)
    (hpre : closure W∩F⁻¹' L⊆K)
    (hV : V∈𝓝ˢ L)
    (hCount : ∀ y∈V∩Y,{z:ℂ|z∈W∩X∧F z=y}.ncard=m) :
    1/h=(m:ℝ)*(1/k) := by
  obtain ⟨T,R,e,he,Td,Rd,Tm,Rm,Te,Re,hRT,hTR,Tp,Tlow⟩ :=
    actual_cover_low_peripheral_equiv A.af B hX Fd Fder Fm Fcov
      (actual_physical_cover_end_approach A.af Fc hKL)
  have Rlow := cover_inverse_low A.af.h_pos he Td Tm Rm hRT hTR Tp Tlow
  obtain ⟨τ₀,hτ₀,hWlow⟩ := A.af.low W hW
  obtain ⟨τ,hτ,hτh,hττ₀,δ,hδ,hC⟩ :=
    actual_peripheral_deck_eq_physical_fiber he A.af B.af Tm Rm hRT hTR Te Re Tp Tlow Rlow τ₀ hτ₀
  obtain ⟨O,hO,hOLow⟩ := A.onto τ hτ
  have hOLow' : O∩X⊆P '' S τ := by simpa [min_eq_left hτh.le] using hOLow
  obtain ⟨V',hV',hCon⟩ := confined_local_preimage Fc hWb hpre hO
  obtain ⟨δ',hδ',hQlow⟩ := B.af.low (V∩V') (inter_mem hV hV')
  let r := min k (min δ δ')/2
  have hrMin : 0<min k (min δ δ') := lt_min B.af.h_pos (lt_min hδ hδ')
  have hr : 0<r := half_pos hrMin
  have hrk : r<k := (half_lt_self hrMin).trans_le (min_le_left _ _)
  have hrδ : r<δ := (half_lt_self hrMin).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrδ' : r<δ' := (half_lt_self hrMin).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let w : ℂ := (r:ℂ)*I
  have hw : w∈S k := by simpa [w,S] using ⟨hr,hrk⟩
  have hwδ : w.im<δ := by simpa [w] using hrδ
  have hQV := hQlow w hw (by simpa [w] using hrδ')
  have hQY := B.af.maps hw
  have hSet : {z : ℂ|z∈P '' S τ∧F z=Q w}={z:ℂ|z∈W∩X∧F z=Q w} := by
    ext z
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,hF⟩
      have hu' : u∈S h := ⟨hu.1,hu.2.trans hτh⟩
      exact ⟨⟨hWlow u hu' (hu.2.trans hττ₀),A.af.maps hu'⟩,hF⟩
    · rintro ⟨⟨hzW,hzX⟩,hF⟩
      have hzO := hCon z hzW (hF.symm ▸ hQV.2)
      exact ⟨hOLow' ⟨hzO,hzX⟩,hF⟩
  have hM := hC w hw hwδ
  rw [hSet,hCount _ ⟨hQV.1,hQY⟩] at hM
  have hE : e=(m:ℤ) := by omega
  have hEq := exact_cover_height A.af.h_pos B.af.h_pos he Td Rd Tm Rm hRT hTR Tp
  have hmr : 0<(m:ℝ) := by rw [hE] at he;exact_mod_cast he
  rw [hE] at hEq
  push_cast at hEq
  rw [hEq]
  field_simp [A.af.h_pos.ne',hmr.ne']

/-- The physical one-step polynomial phase width is exact. The
selected source core is the entire physical preimage component of
the target core in its marked open phase neighborhood. -/
theorem actual_unicritical_local_degree_width {d : ℕ} (hd : 2≤d) (c : ℂ)
    {U K L V : Set ℂ} {P Q θ η : ℂ→ℂ} {h k : ℝ}
    (A : UniversalEnd ((criticalIter d c)⁻¹' U) (𝓝ˢ K) θ P h)
    (B : UniversalEnd U (𝓝ˢ L) η Q k)
    (hU : IsOpen U) (hc : c∉U)
    (hV : IsOpen V) (hVconn : IsPreconnected V) (hVb : Bornology.IsBounded V)
    (hVf : IsPreconnected Vᶜ) (hLV : L⊆V)
    {x : ℂ} (hx : criticalIter d c x∈V)
    (hK : K=connectedComponentIn ((criticalIter d c)⁻¹' V) x∩(criticalIter d c)⁻¹' L) :
    1/h=(if (0:ℂ)∈connectedComponentIn ((criticalIter d c)⁻¹' V) x then (d:ℝ) else 1)*(1/k) := by
  let F := criticalIter d c
  let W := connectedComponentIn (F⁻¹' V) x
  have Fc : Continuous F := (actual_criticalIter_proper hd c).continuous
  have Fd : Differentiable ℂ F := by unfold F criticalIter;fun_prop
  have hFo : IsOpen (F⁻¹' V) := hV.preimage Fc
  have hWo : IsOpen W := hFo.connectedComponentIn
  have hWb := (actual_preimage_component_full_bounded hd c hV hVb hVf x).1
  have hKW : K⊆W := by rw [hK];exact inter_subset_left
  have hpre : closure W∩F⁻¹' L⊆K := by
    have hcl : closure W⊆W∪(F⁻¹' V)ᶜ := by
      simpa [W] using CutTopology.closure_comp (X:=ℂ) hFo.isClosed_compl x
    rw [hK]
    intro z hz
    exact ⟨(hcl hz.1).resolve_right (fun hn=>hn (hLV hz.2)),hz.2⟩
  let m := if (0:ℂ)∈W then d else 1
  have Fm : MapsTo F (F⁻¹' U) U := fun _ hz=>hz
  have Fcov : IsCoveringMap Fm.restrict := by
    exact ((PolynomialCovering.criticalIter_isCoveringMapOn d (by omega) c).mono (show U⊆({c}:Set ℂ)ᶜ from fun z hz hn=>hc ((mem_singleton_iff.mp hn) ▸ hz))).isCoveringMap_restrictPreimage
  have Fder (z : ℂ) (hz : z∈F⁻¹' U) : deriv F z≠0 := by
    have hz0 : z≠0 := by
      intro hzero
      subst z
      apply hc
      simpa [F,criticalIter,zero_pow (show d≠0 by omega)] using hz
    rw [(GeneralMultibrot.BoundedLocalBranches.critical_map_strictDeriv d c z).hasDerivAt.deriv]
    exact GeneralMultibrot.BoundedLocalBranches.critical_map_deriv_ne_zero (by omega) hz0
  have hCount (y : ℂ) (hy : y∈V∩U) : {z:ℂ|z∈W∩F⁻¹' U∧F z=y}.ncard=m := by
    have hSet : {z:ℂ|z∈W∩F⁻¹' U∧F z=y}={z:ℂ|z∈W∧F z=y} := by
      ext z
      exact ⟨fun hz=>⟨hz.1.1,hz.2⟩,fun hz=>⟨⟨hz.1,by change F z∈U; rw [hz.2]; exact hy.2⟩,hz.2⟩⟩
    rw [hSet,←Nat.card_coe_set_eq]
    exact actual_preimage_component_local_card hd c hV hVconn hVb hVf hx hy.1 (fun he=>hc (he ▸ hy.2))
  have hw := actual_local_degree_width A B (hU.preimage Fc) Fc Fd.differentiableOn Fder Fm Fcov
    (by rw [hK];exact fun _ hz=>hz.2)
    (hWo.mem_nhdsSet.mpr hKW) hWb hpre (hV.mem_nhdsSet.mpr hLV) hCount
  change 1/h=(if (0:ℂ)∈W then (d:ℝ) else 1)*(1/k)
  by_cases h0 : (0:ℂ)∈W <;> simpa [m,h0] using hw

end
end GeneralMultibrot.PrimitivePhysicalLocalDegreeWidth

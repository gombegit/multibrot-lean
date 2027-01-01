/-
SPDX-License-Identifier: Apache-2.0
Actual plane separation after removing a complete proper line from an open
connected domain containing the line. The proof uses a genuine continuously
varying half-collar and the boundary of open connected components; no
transverse-position or finite crossing assumption is used.
-/
module
public import GeneralMultibrot.PrimitiveExteriorSeparation
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section
open Set Filter Topology Metric Function Complex
open scoped Classical

namespace GeneralMultibrot.PrimitivePhysicalLineCut
noncomputable section
set_option maxHeartbeats 5000000

def Upper : Set ℂ := {z|0<z.im}

theorem upper_open : IsOpen Upper := isOpen_lt continuous_const continuous_im

theorem upper_convex : Convex ℝ Upper := (convex_Ioi (0:ℝ)).linear_preimage Complex.imLm

/-- An open connected planar set containing the full real axis remains
connected on its upper side. Its entire real axis has an actual connected
variable-width collar on that side. -/
theorem upper_inter_preconnected {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hAxis : ∀ x : ℝ,(x:ℂ)∈U) : IsPreconnected (U∩Upper) := by
  by_cases hAll : U=univ
  · rw [hAll,univ_inter];exact upper_convex.isPreconnected
  have hUne : Uᶜ.Nonempty := nonempty_compl.2 hAll
  let ρ : ℝ→ℝ := fun x=>infDist (x:ℂ) Uᶜ
  have hρC : Continuous ρ := (continuous_infDist_pt _).comp continuous_ofReal
  have hρ (x : ℝ) : 0<ρ x := (hU.isClosed_compl.notMem_iff_infDist_pos hUne).1 (by simpa using hAxis x)
  let W := U∩Upper
  let V : Set ℂ := {z|z.im<ρ z.re}
  let J := Upper∩V
  have hVo : IsOpen V := isOpen_lt continuous_im (hρC.comp continuous_re)
  have hJo : IsOpen J := upper_open.inter hVo
  have hWo : IsOpen W := hU.inter upper_open
  let f : ℝ×ℝ→ℂ := fun z=>(z.1:ℂ)+(z.2*ρ z.1:ℝ)*I
  have hf : Continuous f := continuous_ofReal.comp continuous_fst |>.add
    ((continuous_ofReal.comp (continuous_snd.mul (hρC.comp continuous_fst))).mul continuous_const)
  have hJimg : f '' ((univ : Set ℝ)×ˢ Ioo (0:ℝ) 1)=J := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨?_,?_⟩
      · change 0<(f w).im
        simpa [f,Complex.mul_im] using mul_pos hw.2.1 (hρ w.1)
      · change (f w).im<ρ (f w).re
        simp only [f,Complex.add_im,Complex.add_re,Complex.ofReal_im,Complex.ofReal_re,Complex.mul_im,Complex.mul_re,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_mul,add_zero,zero_add,sub_zero]
        nlinarith [hw.2.2,hρ w.1]
    · rintro ⟨hz,hz'⟩
      refine ⟨(z.re,z.im/ρ z.re),⟨trivial,?_⟩,?_⟩
      · exact ⟨div_pos hz (hρ _),(div_lt_one (hρ _)).2 hz'⟩
      · apply Complex.ext
        · simp [f,Complex.mul_re]
        · simp [f,Complex.mul_im,div_mul_cancel₀ _ (ne_of_gt (hρ _))]
  have hJc : IsPreconnected J := by
    rw [←hJimg]
    exact (isPreconnected_univ.prod isPreconnected_Ioo).image f hf.continuousOn
  have hJW : J⊆W := by
    intro z hz
    refine ⟨?_,hz.1⟩
    by_contra hn
    have hd : ρ z.re≤dist (z.re:ℂ) z := infDist_le_dist_of_mem hn
    have he : (z.re:ℂ)-z=-(z.im:ℂ)*I := by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    have hzpos : 0<z.im := hz.1
    have hd' : dist (z.re:ℂ) z=z.im := by
      rw [dist_eq_norm,he,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hzpos,Complex.norm_I,mul_one]
    rw [hd'] at hd
    exact (not_le_of_gt hz.2) hd
  let a : ℂ := ⟨0,ρ 0/2⟩
  have haJ : a∈J := by
    change 0<ρ 0/2 ∧ ρ 0/2<ρ 0
    constructor <;> linarith [hρ 0]
  have hMeet (z : ℂ) (hz : z∈W) : (connectedComponentIn W z∩J).Nonempty := by
    let C := connectedComponentIn W z
    have hCo : IsOpen C := hWo.connectedComponentIn
    have hzC : z∈C := mem_connectedComponentIn hz
    by_contra hNo
    have hCloser : closure C∩U⊆C := by
      intro x hx
      have hIm : 0≤x.im := closure_minimal
        (fun w hw=>le_of_lt (connectedComponentIn_subset W z hw).2)
        (isClosed_le continuous_const continuous_im) hx.1
      rcases lt_or_eq_of_le hIm with hpos|heq
      · have hxW : x∈W := ⟨hx.2,hpos⟩
        obtain ⟨w,hw,hwC⟩ := mem_closure_iff.1 hx.1 _ hWo.connectedComponentIn (mem_connectedComponentIn hxW)
        change x∈connectedComponentIn W z
        change w∈connectedComponentIn W z at hwC
        rw [connectedComponentIn_eq hwC,←connectedComponentIn_eq hw]
        exact mem_connectedComponentIn hxW
      · have hxV : x∈V := by
          change x.im<ρ x.re
          rw [←heq];exact hρ _
        obtain ⟨w,hwV,hwC⟩ := mem_closure_iff.1 hx.1 _ hVo hxV
        exact False.elim (hNo ⟨w,hwC,(connectedComponentIn_subset W z hwC).2,hwV⟩)
    have hUC : U⊆C := hUc.subset_of_closure_inter_subset hCo ⟨z,hz.1,hzC⟩ hCloser
    have hBad := (connectedComponentIn_subset W z (hUC (hAxis 0))).2
    norm_num [Upper] at hBad
  have hEq : W=connectedComponentIn W a := by
    refine Subset.antisymm ?_ (connectedComponentIn_subset _ _)
    intro z hz
    obtain ⟨w,hw,hj⟩ := hMeet z hz
    have hJsub := hJc.subset_connectedComponentIn haJ hJW
    have hw' : w∈connectedComponentIn W a := hJsub hj
    rw [connectedComponentIn_eq hw',←connectedComponentIn_eq hw]
    exact mem_connectedComponentIn hz
  change IsPreconnected W
  rw [hEq]
  exact isPreconnected_connectedComponentIn

/-- The lower side follows by the genuine reflection of the plane. -/
theorem lower_inter_preconnected {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hAxis : ∀ x : ℝ,(x:ℂ)∈U) : IsPreconnected (U∩{z|z.im<0}) := by
  let e : ℂ≃ₜℂ := (Homeomorph.neg ℂ)
  have hA (x : ℝ) : (x:ℂ)∈e '' U := ⟨(-x:ℝ),hAxis (-x),by simp [e]⟩
  have hUp := upper_inter_preconnected (e.isOpenMap _ hU) (hUc.image _ e.continuous.continuousOn) hA
  have he : e '' ((e '' U)∩Upper)=U∩{z|z.im<0} := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨v,hv,rfl⟩ := hw.1
      refine ⟨by simpa [e] using hv,?_⟩
      simpa [e,Upper] using hw.2
    · rintro ⟨hz,hz'⟩
      refine ⟨e z,⟨⟨z,hz,rfl⟩,?_⟩,by simp [e]⟩
      simpa [e,Upper] using hz'
  rw [←he]
  exact hUp.image _ e.continuous.continuousOn

end
end GeneralMultibrot.PrimitivePhysicalLineCut

/-
SPDX-License-Identifier: Apache-2.0
Exact rank and connectedness of the genuine punctured marked physical
domains, obtained from the actual full-domain Riemann map and the
checked punctured-plane generator theorem. This is the local input for
actual monodromy and regular components.
-/
module
public import GeneralMultibrot.PrimitiveActualLocalMonodromy
public import GeneralMultibrot.ActualLittleFillProperties
public import GeneralMultibrot.CenterBasinChart

@[expose] public section
open Set Topology Function Metric Complex
open GeneralMultibrot.RouteOrder GeneralMultibrot.RoutePunct GeneralMultibrot.ActualLittleFillProperties
open scoped Classical
namespace GeneralMultibrot.PrimitivePhysicalPunctureRank
noncomputable section
set_option maxHeartbeats 2500000

/-- The actual arbitrary bounded full connected open plane region
has a full homeomorphism from the plane by its genuine Riemann chart. -/
theorem actual_full_domain_plane {V : Set ℂ} (hVo : IsOpen V) (hVc : IsConnected V)
    (hVb : Bornology.IsBounded V) (hVf : IsPreconnected Vᶜ) : Nonempty (ℂ ≃ₜ V) := by
  obtain ⟨z,hz⟩ := hVc.nonempty
  have hSC := actual_full_target_simplyConnected hVo hVc.isPreconnected hVb hVf hVc.nonempty
  have hProper : V≠univ := fun h=>NormedSpace.unbounded_univ ℝ ℂ (h ▸ hVb)
  obtain ⟨φ,hφ⟩ := TauCeti.exists_isNormalizedRiemannMapOn hVo hSC hProper hz
  let ψ := Function.invFunOn φ V
  have hψ : DifferentiableOn ℂ ψ (ball 0 1) := by
    have h := DifferentiableOn.invFunOn hφ.differentiableOn hVo hφ.injOn
    rwa [hφ.image_eq] at h
  have hb := hφ.bijOn
  have hinv := hb.invOn_invFunOn
  have hψb : BijOn ψ (ball 0 1) V := hb.symm hinv.symm
  let eV : V≃ₜ ↥(ball (0:ℂ) 1) :=
    { toFun := fun x=>⟨φ x,hb.mapsTo x.2⟩
      invFun := fun y=>⟨ψ y,hψb.mapsTo y.2⟩
      left_inv := fun x=>Subtype.ext (hinv.1 x.2)
      right_inv := fun y=>Subtype.ext (hinv.2 y.2)
      continuous_toFun := Continuous.subtype_mk
        (hφ.differentiableOn.continuousOn.comp_continuous continuous_subtype_val (fun x=>x.2)) _
      continuous_invFun := Continuous.subtype_mk
        (hψ.continuousOn.comp_continuous continuous_subtype_val (fun x=>x.2)) _ }
  let B := OpenPartialHomeomorph.univBall (0:ℂ) 1
  have hs : B.source=univ := OpenPartialHomeomorph.univBall_source _ _
  have ht : B.target=ball (0:ℂ) 1 := OpenPartialHomeomorph.univBall_target _ one_pos
  let eB : ℂ≃ₜ ↥(ball (0:ℂ) 1) :=
    (Homeomorph.Set.univ ℂ).symm.trans ((Homeomorph.setCongr hs.symm).trans
      (B.toHomeomorphSourceTarget.trans (Homeomorph.setCongr ht)))
  exact ⟨eB.trans eV.symm⟩

/-- A homeomorphism of a physical domain with the plane restricts to
the actual punctured domains, with the true number of punctures. -/
theorem actual_punctured_rank {V P : Set ℂ} (β : ℂ≃ₜ V) {q : ℕ}
    (hP : (P∩V).encard≤q) : Gen q ↥(V\P) := by
  let Q : Set ℂ := {z | ((β z):ℂ)∈P}
  have hQ : Q.encard≤q := by
    let f : ℂ→ℂ := fun z=>β z
    have hf : Injective f := Subtype.val_injective.comp β.injective
    rw [←hf.encard_image]
    exact (encard_le_encard (t:=P∩V) (by rintro _ ⟨z,hz,rfl⟩;exact ⟨hz,(β z).2⟩)).trans hP
  let S : Set V := {z | (z:ℂ)∉P}
  have he : β '' Qᶜ=S := by
    ext z
    obtain ⟨w,rfl⟩ := β.surjective z
    rw [β.injective.mem_set_image]
    rfl
  let e : ↥Qᶜ≃ₜ (V\P : Set ℂ) :=
    (β.image Qᶜ).trans ((Homeomorph.setCongr he).trans
      { toFun := fun z=>⟨z.val.val,z.val.2,z.2⟩
        invFun := fun z=>⟨⟨z.val,z.2.1⟩,z.2.2⟩
        left_inv := fun _=>rfl
        right_inv := fun _=>rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop })
  exact gen_homeo e (gen_plane hQ)

/-- Exact number of generators for an arbitrary actual bounded full
open physical domain with q punctures; no extra +1 per phase. -/
theorem actual_full_punctured_rank {V P : Set ℂ} (hVo : IsOpen V) (hVc : IsConnected V)
    (hVb : Bornology.IsBounded V) (hVf : IsPreconnected Vᶜ) {q : ℕ}
    (hP : (P∩V).encard≤q) : Gen q ↥(V\P) := by
  obtain ⟨β⟩ := actual_full_domain_plane hVo hVc hVb hVf
  exact actual_punctured_rank β hP

/-- In particular, puncturing the finitely many removed true branch
fibers from an actual connected full preimage component does not split
the regular component. -/
theorem actual_full_remove_finite_pathconnected {V P : Set ℂ} (hVo : IsOpen V)
    (hVc : IsConnected V) (hVb : Bornology.IsBounded V) (hVf : IsPreconnected Vᶜ)
    (hP : P.Finite) : IsPathConnected (V\P) := by
  have hQ : (P∩V).encard≤(P.ncard:ℕ∞) := by
    rw [hP.cast_ncard_eq]
    exact encard_le_encard inter_subset_left
  exact isPathConnected_iff_pathConnectedSpace.2 (actual_full_punctured_rank hVo hVc hVb hVf hQ).1

end
end GeneralMultibrot.PrimitivePhysicalPunctureRank

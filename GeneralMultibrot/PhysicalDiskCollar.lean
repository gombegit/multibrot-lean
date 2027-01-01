/-
SPDX-License-Identifier: Apache-2.0
Actual annular collars of pairwise disjoint physical closed disks
represented by global planar homeomorphisms. No target local
connectivity or collar existence assertion is assumed.
-/
module

public import GeneralMultibrot.PrimitiveExteriorAccess
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Tactic.Linarith

@[expose] public section

open Set Filter Topology Function Metric Complex
open GeneralMultibrot.PrimitiveAccessGeometry GeneralMultibrot.PrimitiveExteriorAccess
open scoped Classical

namespace GeneralMultibrot.PhysicalDiskCollar

noncomputable section

/-- The closed annulus of inner radius one and positive width k. -/
def roundCollarSet (k : ℝ) : Set ℂ := {z | 1≤‖z‖ ∧ ‖z‖≤1+k}

def angleToUnit : Angle ≃ₜ Circle := AddCircle.homeomorphCircle (T:=1) one_ne_zero

def collarPolar (k : ℝ) (u : Collar) : ℂ :=
  ((1+k*(u.2:ℝ):ℝ):ℂ) * (angleToUnit u.1 : ℂ)

theorem collarPolar_norm {k : ℝ} (hk : 0≤k) (u : Collar) :
    ‖collarPolar k u‖=1+k*(u.2:ℝ) := by
  rw [collarPolar,norm_mul,Complex.norm_real,Circle.norm_coe,mul_one,Real.norm_eq_abs,
    abs_of_nonneg (by linarith [mul_nonneg hk (unitInterval.nonneg u.2)])]

theorem continuous_collarPolar (k : ℝ) : Continuous (collarPolar k) := by
  exact (continuous_ofReal.comp (continuous_const.add (continuous_const.mul
    (continuous_subtype_val.comp continuous_snd)))).mul
    (continuous_subtype_val.comp (angleToUnit.continuous.comp continuous_fst))

theorem collarPolar_maps {k : ℝ} (hk : 0≤k) (u : Collar) :
    collarPolar k u∈roundCollarSet k := by
  change 1≤‖collarPolar k u‖ ∧ ‖collarPolar k u‖≤1+k
  rw [collarPolar_norm hk]
  exact ⟨by linarith [mul_nonneg hk (unitInterval.nonneg u.2)],
    by linarith [mul_le_of_le_one_right hk (unitInterval.le_one u.2)]⟩

theorem collarPolar_injective {k : ℝ} (hk : 0<k) : Injective (collarPolar k) := by
  intro u v he
  have hnorm := congrArg norm he
  rw [collarPolar_norm hk.le,collarPolar_norm hk.le] at hnorm
  have ht : u.2=v.2 := Subtype.ext (mul_left_cancel₀ hk.ne' (add_left_cancel hnorm))
  have hscale : ((1+k*(u.2:ℝ):ℝ):ℂ)≠0 := by
    exact_mod_cast (show 1+k*(u.2:ℝ)≠0 from
      ne_of_gt (by linarith [mul_nonneg hk.le (unitInterval.nonneg u.2)]))
  have he' : (angleToUnit u.1:ℂ)=(angleToUnit v.1:ℂ) := by
    apply mul_left_cancel₀ hscale
    simpa [collarPolar,ht] using he
  exact Prod.ext (angleToUnit.injective (Subtype.ext he')) ht

theorem collarPolar_onto {k : ℝ} (hk : 0<k) {z : ℂ} (hz : z∈roundCollarSet k) :
    ∃ u : Collar, collarPolar k u=z := by
  have hzpos : 0<‖z‖ := zero_lt_one.trans_le hz.1
  have hz0 : (‖z‖:ℂ)≠0 := by exact_mod_cast hzpos.ne'
  let w : Circle := ⟨z/(‖z‖:ℂ),by
    change z/(‖z‖:ℂ)∈sphere (0:ℂ) 1
    rw [mem_sphere_zero_iff_norm,norm_div,Complex.norm_real,Real.norm_of_nonneg hzpos.le,div_self hzpos.ne']⟩
  let t : unitInterval := ⟨(‖z‖-1)/k,div_nonneg (sub_nonneg.mpr hz.1) hk.le,
    (div_le_one hk).mpr (by linarith [hz.2])⟩
  refine ⟨(angleToUnit.symm w,t),?_⟩
  have hscale : 1+k*(t:ℝ)=‖z‖ := by
    dsimp [t]
    rw [mul_comm k,div_mul_cancel₀ _ hk.ne']
    ring
  unfold collarPolar
  change ((1+k*(t:ℝ):ℝ):ℂ)*(angleToUnit (angleToUnit.symm w):ℂ)=z
  rw [hscale,angleToUnit.apply_symm_apply]
  change (‖z‖:ℂ)*(z/(‖z‖:ℂ))=z
  field_simp

/-- The entire physical round annulus, not an angular sub-sector,
is parametrized by the actual compact collar. -/
def roundCollarHomeo {k : ℝ} (hk : 0<k) : Collar ≃ₜ ↥(roundCollarSet k) := by
  let f : Collar→↥(roundCollarSet k) := fun u=>⟨collarPolar k u,collarPolar_maps hk.le u⟩
  have hf : Continuous f := (continuous_collarPolar k).subtype_mk _
  have hi : Injective f := fun x y he=>collarPolar_injective hk (congrArg Subtype.val he)
  have hs : Surjective f := by
    rintro ⟨z,hz⟩
    obtain ⟨u,hu⟩ := collarPolar_onto hk hz
    exact ⟨u,Subtype.ext hu⟩
  exact (Equiv.ofBijective f ⟨hi,hs⟩).toHomeomorphOfContinuousClosed hf hf.isClosedMap

theorem roundCollarHomeo_apply {k : ℝ} (hk : 0<k) (u : Collar) :
    ((roundCollarHomeo hk u):ℂ)=collarPolar k u := rfl

/-- Actual physical collar of one disk, separated from all other
members of a finite pairwise disjoint family of compact disks. -/
theorem exists_physical_lower_collar {ι : Type*} [Finite ι] (i₀ : ι)
    (C : ι→Set ℂ) (hC : ∀ i,IsCompact (C i))
    (hd : ∀ i j,i≠j→Disjoint (C i) (C j))
    (e : ℂ≃ₜℂ) (he : C i₀=e '' closedBall 0 1) :
    ∃ N : Set ℂ, Nonempty (PhysicalLowerCollar (C i₀) (⋃ i,C i) N) := by
  let O := (⋃ i∈{i : ι | i≠i₀},C i)ᶜ
  have hO : IsOpen O :=
    ((toFinite {i : ι | i≠i₀}).isClosed_biUnion fun i _=>(hC i).isClosed).isOpen_compl
  have hCO : C i₀⊆O := by
    intro z hz hn
    obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp hn
    exact disjoint_left.1 (hd i i₀ hi) hzi hz
  have hpre : closedBall (0:ℂ) 1⊆e ⁻¹' O := by
    intro z hz
    exact hCO (he.symm ▸ mem_image_of_mem e hz)
  obtain ⟨δ,hδ,hδ'⟩ := (isCompact_closedBall (0:ℂ) 1).exists_thickening_subset_open
    (hO.preimage e.continuous) hpre
  let k := δ/2
  have hk : 0<k := half_pos hδ
  let N : Set ℂ := e '' roundCollarSet k
  have hNO : N⊆O := by
    rintro _ ⟨z,hz,rfl⟩
    apply hδ'
    rw [thickening_closedBall hδ zero_le_one]
    apply mem_ball_zero_iff.mpr
    have hnorm : ‖z‖≤1+k := hz.2
    dsimp [k] at hnorm
    linarith
  let E : Collar ≃ₜ N := (roundCollarHomeo hk).trans (e.isEmbedding.homeomorphImage _)
  let U : Set ℂ := e '' ball 0 (1+k)
  have hU : IsOpen U := e.isOpenMap _ isOpen_ball
  have hCU : C i₀⊆U := by
    rw [he]
    apply image_mono
    intro z hz
    apply mem_ball_zero_iff.mpr
    exact (mem_closedBall_zero_iff.mp hz).trans_lt (by linarith)
  have hExterior : U\(⋃ i,C i)⊆N := by
    rintro _ ⟨⟨z,hz,rfl⟩,hdisk⟩
    refine ⟨z,⟨?_,(mem_ball_zero_iff.mp hz).le⟩,rfl⟩
    by_contra! hn
    apply hdisk
    exact mem_iUnion.mpr ⟨i₀,he.symm ▸ mem_image_of_mem e (mem_closedBall_zero_iff.mpr hn.le)⟩
  refine ⟨N,⟨E,?_,U,hU,hCU,hExterior⟩⟩
  intro u
  have eu : (E u:ℂ)=e (collarPolar k u) := rfl
  constructor
  · intro hD
    obtain ⟨i,hi⟩ := mem_iUnion.mp hD
    have hi0 : i=i₀ := by
      by_contra hn
      exact hNO (E u).property (mem_iUnion₂.mpr ⟨i,hn,hi⟩)
    subst i
    rw [eu,he] at hi
    obtain ⟨z,hz,hh⟩ := hi
    have hh' := e.injective hh
    rw [hh'] at hz
    have hz' := mem_closedBall_zero_iff.mp hz
    rw [collarPolar_norm hk.le] at hz'
    apply Subtype.ext
    have hm : 0≤(u.2:ℝ) := unitInterval.nonneg u.2
    exact le_antisymm ((nonpos_of_mul_nonpos_right (by linarith : k*(u.2:ℝ)≤0) hk)) hm
  · intro hz
    apply mem_iUnion.mpr
    refine ⟨i₀,?_⟩
    rw [eu,he]
    apply mem_image_of_mem
    rw [mem_closedBall_zero_iff,collarPolar_norm hk.le,hz]
    simp

end
end GeneralMultibrot.PhysicalDiskCollar

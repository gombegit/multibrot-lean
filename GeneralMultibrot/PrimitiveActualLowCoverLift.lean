/-
SPDX-License-Identifier: Apache-2.0
A genuine lift of a physical path which stays in a small canonical
end collar stays on its initial low annular sheet. This is a lifting
theorem, not a choice of arbitrary low representatives as the path
varies.
-/
module
public import GeneralMultibrot.CanonicalActualRadialSides
public import GeneralMultibrot.CanonicalAllMarkedWidthMonotonicity

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.AnnularTurnLift GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
open scoped Classical
namespace GeneralMultibrot.PrimitiveActualLowCoverLift
noncomputable section
set_option maxHeartbeats 2000000

variable {Y : Set ℂ} {N : Filter ℂ} {P : ℂ→ℂ} {h : ℝ}
variable (A : AF Y N P h) {k : ℝ}

theorem low_image_eq : ((fun z=>P (I*z)) '' verticalStrip k)=P '' S k := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩;exact ⟨I*w,rotate_to_horizontal hw,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    refine ⟨-I*w,rotate_to_vertical hw,?_⟩
    change P (I*(-I*w))=P w
    rw [show I*(-I*w)=w by linear_combination (-w)*I_sq]

include A in
/-- The entire physical path remains in the initial lifted low strip,
using the exact local annular covering and uniqueness for the
ambient global AF. -/
theorem stays_low (hkh : k≤h)
    (B : AnnularStripCover k ((fun z=>P (I*z)) '' verticalStrip k) (fun z=>P (I*z)))
    (G : C(unitInterval,ℂ)) (hm : ∀ s,G s∈S h)
    (hbase : ∀ s,P (G s)∈P '' S k) (hstart : G 0∈S k) :
    ∀ s,G s∈S k := by
  let Z := (fun z=>P (I*z)) '' verticalStrip k
  have hcont : Continuous (fun s=>P (G s)) := A.diff.continuousOn.comp_continuous G.continuous hm
  have hZ (s : unitInterval) : P (G s)∈Z := by
    change P (G s)∈((fun z=>P (I*z)) '' verticalStrip k)
    rw [low_image_eq (P:=P) (k:=k)]
    exact hbase s
  let β : C(unitInterval,Z) := ⟨fun s=>⟨P (G s),hZ s⟩,hcont.subtype_mk _⟩
  let a : verticalStrip k := ⟨-I*G 0,rotate_to_vertical hstart⟩
  let π : verticalStrip k→Z := B.maps.restrict
  have ha : β 0=π a := by
    apply Subtype.ext
    change P (G 0)=P (I*(-I*G 0))
    rw [show I*(-I*G 0)=G 0 by linear_combination (-G 0)*I_sq]
  obtain ⟨Γ,hΓ,hΓ0⟩ := B.cover.exists_path_lifts β a ha
  let L : unitInterval→ℂ := fun s=>I*(Γ s:ℂ)
  have hLc : Continuous L := continuous_const.mul (continuous_subtype_val.comp Γ.continuous)
  have hLm : ∀ s,L s∈S k := fun s=>rotate_to_horizontal (Γ s).2
  have hLmh : MapsTo L univ (S h) := fun s _=>S_mono hkh (hLm s)
  have hEq : ∀ s∈(univ : Set unitInterval), P (L s)=P (G s) :=
    fun s _=>congrArg Subtype.val (congrFun hΓ s)
  have hL0 : L 0=G 0 := by
    dsimp [L]
    rw [hΓ0]
    change I*(-I*G 0)=G 0
    linear_combination (-G 0)*I_sq
  have he := A.uniq isPreconnected_univ hLc.continuousOn G.continuous.continuousOn hLmh hEq
    (mem_univ (0:unitInterval)) hL0
  exact fun s=>he s trivial ▸ hLm s

include A in
/-- Sufficiently low actual collar levels admit the genuine lifting
theorem uniformly for every physical path. -/
theorem exists_low_lift (hY : IsOpen Y) :
    ∃ ε>0,ε≤h/2 ∧ ∀ k,0<k→k≤ε→
      (∀ G : C(unitInterval,ℂ),(∀ s,G s∈S h)→
        (∀ s,P (G s)∈P '' S k)→G 0∈S k→∀ s,G s∈S k) ∧
      (∀ z∈S k,∀ w∈S k,P z=P w→∃ n : ℤ,w=z+n) := by
  obtain ⟨δ,hδ,hδh,hLow⟩ := actual_AF_low_annular_cover A hY
  let ε := min δ (h/2)
  have hε : 0<ε := lt_min hδ (half_pos A.h_pos)
  refine ⟨ε,hε,min_le_right _ _,fun k hk hke=>?_⟩
  have hkδ := hke.trans (min_le_left _ _)
  obtain ⟨B,hFib⟩ := hLow k hk hkδ
  refine ⟨fun G=>stays_low A (hkδ.trans hδh) B G,?_⟩
  intro z hz w hw he
  obtain ⟨n,hn⟩ := hFib _ (rotate_to_vertical hz) _ (rotate_to_vertical hw) (by
    rw [show I*(-I*z)=z by linear_combination (-z)*I_sq,
      show I*(-I*w)=w by linear_combination (-w)*I_sq];exact he)
  refine ⟨-n,?_⟩
  push_cast
  linear_combination I*hn + (w-z+(n:ℂ))*I_sq

end
end GeneralMultibrot.PrimitiveActualLowCoverLift

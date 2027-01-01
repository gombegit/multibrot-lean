/-
SPDX-License-Identifier: Apache-2.0
Every positive-width canonical rectangle supplies an actual simple
proper leaf in the physical exterior. Exact canonical ideal
equivalence and nontriviality yield the checked topological 3p bound
for the whole positive-width support (no truncation).
-/
module
public import GeneralMultibrot.PrimitiveCanonicalProperNontrivial
public import GeneralMultibrot.RouteSfM

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveCanonicalProperClass GeneralMultibrot.PrimitiveCanonicalProperNontrivial
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.RouteSf GeneralMultibrot.RouteArcCount
open scoped Classical
namespace GeneralMultibrot.PrimitiveCanonicalLeafRealization
noncomputable section
set_option maxHeartbeats 3500000
variable {ι : Type} {Y : Set ℂ} {N : ι→Filter ℂ} {P : ι→ℂ→ℂ}
variable {h : ι→ℝ} (H : Sys Y N P h)
variable {m : ℕ} {a : Fin m→Arc P h} (D : MeasuredCanonicalFamily H a)

lemma ev_low {Q : ℝ→Prop} (hQ : ∀ᶠ t in 𝓝[>] (0:ℝ),Q t) :
    ∃ δ>0,∀ t : J,(t:ℝ)<δ→Q t := by
  obtain ⟨δ,hδ,hE⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hQ)
  exact ⟨δ,hδ,fun t ht=>hE (by simpa [Real.dist_eq,abs_of_pos t.2.1] using ht) t.2.1⟩

lemma ev_high {Q : ℝ→Prop} (hQ : ∀ᶠ t in 𝓝[<] (1:ℝ),Q t) :
    ∃ δ>0,∀ t : J,1-δ<(t:ℝ)→Q t := by
  obtain ⟨δ,hδ,hE⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hQ)
  refine ⟨δ,hδ,fun t ht=>hE ?_ t.2.2⟩
  rw [Real.dist_eq,abs_of_neg (sub_neg.2 t.2.2)]
  linarith

variable (i : Fin m) {x : ℝ} (hx : x∈Ioo 0 (D.X i))

def realLeaf (t : J) : Y := ⟨D.q i (x+(t:ℝ)*Complex.I),D.rect.maps i (GeneralMultibrot.CanonicalQuadCore.bx_pt hx t.2)⟩

/-- The actual physical straight-in-rectangle leaf has the marked
universal-strip lift with its true initial and terminal end labels. -/
def markedLeaf : MarkedPath (Y:=Y) (a i) := by
  have hwide : 0<D.X i := hx.1.trans hx.2
  have hw : D.X i=(D.R i).W-2 := by
    have he := D.width_eq i
    rw [he] at hwide
    have h0 : 0<(D.R i).W-2 := by by_contra! h;rw [max_eq_left h] at hwide;exact lt_irrefl 0 hwide
    exact he.trans (max_eq_right h0.le)
  have hx' : x+1∈Ioo 0 (D.R i).W := by
    have h2 := hx.2
    rw [hw] at h2
    exact ⟨by linarith [hx.1],by linarith⟩
  have hJ := (D.R i).joins H hx'
  unfold Arc.Joins at hJ
  let g := hJ.choose
  have hgc := hJ.choose_spec.1
  have hgm := hJ.choose_spec.2.1
  have hg0 := hJ.choose_spec.2.2.1
  have hg1 := hJ.choose_spec.2.2.2
  refine ⟨realLeaf H D i hx,⟨fun t=>g t,hgc.comp_continuous continuous_subtype_val (fun t=>t.2)⟩,
    fun t=>(hgm t t.2).1,?_,?_,?_⟩
  · intro t
    change P (a i).e (g t)=_
    rw [show P (a i).e (g t)=P (a i).e ((D.R i).Φ ((x+1:ℝ)+(t:ℝ)*Complex.I)) from (hgm t t.2).2]
    change P (a i).e ((D.R i).Φ ((x+1:ℝ)+(t:ℝ)*Complex.I))=D.q i (x+(t:ℝ)*Complex.I)
    rw [D.chart_eq]
    congr 2
    push_cast
    ring
  · intro ε hε
    exact ev_low (hg0.eventually_lt_const hε)
  · intro ε hε
    exact ev_high (hg1.eventually_lt_const hε)

theorem leaf_injective : Injective (realLeaf H D i hx) := by
  intro s t he
  have h := D.rect.inj i (GeneralMultibrot.CanonicalQuadCore.bx_pt hx s.2) (GeneralMultibrot.CanonicalQuadCore.bx_pt hx t.2) (congrArg Subtype.val he)
  have him := congrArg Complex.im h
  apply Subtype.ext
  simpa using him

/-- Physical properness: every actual compact subset of the exterior
is avoided by the genuine endpoint filter at either end. -/
theorem leaf_proper
    (hCompact : ∀ C : Set Y,IsCompact C→∀ e,(Subtype.val '' C)ᶜ∈N e) :
    IsProperMap (realLeaf H D i hx) := by
  have hc : Continuous (realLeaf H D i hx) := by
    exact ((D.rect.hol i).continuousOn.comp_continuous (by fun_prop)
      (fun t : J=>GeneralMultibrot.CanonicalQuadCore.bx_pt hx t.2)).subtype_mk _
  refine isProperMap_iff_isCompact_preimage.2 ⟨hc,fun C hC=>?_⟩
  let V : Set ℂ := Subtype.val '' C
  obtain ⟨δ,hδ,hL⟩ := ev_low (D.start i x hx Vᶜ (hCompact C hC (a i).e))
  obtain ⟨ε,hε,hR⟩ := ev_high (D.finish i x hx Vᶜ (hCompact C hC (a i).f))
  let δ' := min δ (1/2)
  let ε' := min ε (1/2)
  have hδ' : 0<δ' := lt_min hδ (by norm_num)
  have hε' : 0<ε' := lt_min hε (by norm_num)
  let I₀ : Set J := Subtype.val ⁻¹' Icc δ' (1-ε')
  have hI₀ : IsCompact I₀ := by
    rw [Subtype.isCompact_iff,Subtype.image_preimage_coe]
    rw [inter_eq_right.2 (show Icc δ' (1-ε')⊆J from fun t ht=>⟨hδ'.trans_le ht.1,lt_of_le_of_lt ht.2 (by linarith)⟩)]
    exact isCompact_Icc
  refine hI₀.of_isClosed_subset (hC.isClosed.preimage hc) ?_
  intro t ht
  have htV : D.q i (x+(t:ℝ)*Complex.I)∈V := ⟨realLeaf H D i hx t,ht,rfl⟩
  refine ⟨?_,?_⟩
  · by_contra! hn
    exact hL t (hn.trans_le (min_le_left _ _)) htV
  · by_contra! hn
    have hE := min_le_left ε (1/2:ℝ)
    exact hR t (by linarith) htV

/-- The actual physical marked exterior end filters avoid every
compact subset of that exterior, including if a hole is not LC. -/
theorem physical_end_avoids_compact {p : ℕ} {U : Set ℂ} {K : Fin p→Set ℂ}
    (A : PhysicalHoles U K) (C : Set (physicalDomain U K)) (hC : IsCompact C)
    (e : Option (Fin p)) : (Subtype.val '' C)ᶜ∈physicalF U K e := by
  have hPhys : IsCompact ((Subtype.val : physicalDomain U K→ℂ) '' C) := hC.image continuous_subtype_val
  cases e with
  | none =>
    exact ⟨Subtype.val '' C,by rintro _ ⟨z,hz,he⟩;rw [←he];exact z.2.1,hPhys,subset_rfl⟩
  | some j =>
    apply hPhys.isClosed.isOpen_compl.mem_nhdsSet.mpr
    intro z hz
    rintro ⟨w,hw,he⟩
    exact w.2.2 (mem_iUnion.2 ⟨j,he.symm ▸ hz⟩)

/-- Topological count for all positive-width classes, not a truncated
prefix: actual disjoint proper leaves, actual proper-homotopy
inequivalence, and actual nontriviality give the true 3p count. -/
theorem complete_positive_card (L : LowSystem H) (hY : IsOpen Y)
    (hCompact : ∀ C : Set Y,IsCompact C→∀ e,(Subtype.val '' C)ᶜ∈N e)
    (hneq : ∀ i j,i≠j→¬(a i).Rel H.pos (a j))
    {p : ℕ} (hp : 2≤p) (hg : HGen p ↥Y) :
    Fintype.card {i : Fin m // 0<D.X i}+3≤3*p := by
  let S := {i : Fin m // 0<D.X i}
  let n := Fintype.card S
  let e : Fin n≃S := (Fintype.equivFin S).symm
  let M (j : Fin n) := markedLeaf H D (e j).val (x:=D.X (e j).val/2) (by
    exact ⟨half_pos (e j).2,half_lt_self (e j).2⟩)
  let γ : Fin n→J→Y := fun j=>(M j).path
  letI : LocallyCompactSpace Y := hY.locallyCompactSpace
  apply arcBound ((Hyp.plane).sub hY) hp hg γ
  · intro j
    have hx : D.X (e j).val/2∈Ioo 0 (D.X (e j).val) := ⟨half_pos (e j).2,half_lt_self (e j).2⟩
    refine ⟨?_,?_,actual_nontrivial H L hY (M j)⟩
    · change IsProperMap (realLeaf H D (e j).val hx)
      exact leaf_proper H D _ hx hCompact
    · change Injective (realLeaf H D (e j).val hx)
      exact leaf_injective H D _ hx
  · intro j k hjk
    have hjk' : (e j).val≠(e k).val := fun he=>hjk (e.injective (Subtype.ext he))
    refine ⟨?_,?_,?_⟩
    · apply disjoint_left.2
      rintro z ⟨t,rfl⟩ ⟨s,hs⟩
      have hD := D.rect.disj (e j).val (e k).val hjk'
      have h₁ : (γ j t:ℂ)∈D.q (e j).val '' GeneralMultibrot.FoliatedRectangleFlow.Bx (D.X (e j).val) :=
        ⟨((D.X (e j).val/2:ℝ):ℂ)+(t:ℝ)*Complex.I,GeneralMultibrot.CanonicalQuadCore.bx_pt ⟨half_pos (e j).2,half_lt_self (e j).2⟩ t.2,rfl⟩
      have h₂ : (γ k s:ℂ)∈D.q (e k).val '' GeneralMultibrot.FoliatedRectangleFlow.Bx (D.X (e k).val) :=
        ⟨((D.X (e k).val/2:ℝ):ℂ)+(s:ℝ)*Complex.I,GeneralMultibrot.CanonicalQuadCore.bx_pt ⟨half_pos (e k).2,half_lt_self (e k).2⟩ s.2,rfl⟩
      exact Set.disjoint_left.1 hD h₁ (hs ▸ h₂)
    · intro hHom
      exact hneq _ _ hjk' (Or.inl (actual_homotopy_eqv H L hY (M j) (M k) hHom))
    · intro hHom
      have hRev := actual_homotopy_eqv H L hY (M j) (reverseMarked H (M k)) hHom
      exact hneq _ _ hjk' (Or.inr hRev)

end
end GeneralMultibrot.PrimitiveCanonicalLeafRealization

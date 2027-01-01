/-
SPDX-License-Identifier: Apache-2.0
Actual canonical marked paths cannot be made trivial by a genuine
proper homotopy. Their reverse and their properness are physical
facts derived from marked low-end geometry.
-/
module
public import GeneralMultibrot.PrimitiveCanonicalProperClass

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveProperHomotopyTails
open scoped Classical
namespace GeneralMultibrot.PrimitiveCanonicalProperNontrivial
noncomputable section
set_option maxHeartbeats 3000000

variable {ι : Type} {Y : Set ℂ} {N : ι→Filter ℂ} {P : ι→ℂ→ℂ}
variable {h : ι→ℝ} (H : Sys Y N P h) (L : LowSystem H) (hY : IsOpen Y)
variable {a : Arc P h} (A : MarkedPath (Y:=Y) a)

/-- Reversal of a genuine physical path corresponds precisely to
the actual reversed ideal lift and swapped low ends. -/
def reverseMarked : MarkedPath (Y:=Y) (a.rev H.pos) where
  path t := A.path (rev t)
  lift := ⟨fun t=>a.T (A.lift (rev t)),a.L.d.continuousOn.comp_continuous
    (A.lift.continuous.comp rev_cont) (fun t=>A.maps (rev t))⟩
  maps t := a.L.m (A.maps (rev t))
  projects t := (a.L.c _ (A.maps (rev t))).trans (A.projects (rev t))
  start ε hε := by
    obtain ⟨δ,hδ,h⟩ := A.finish ε hε
    exact ⟨δ,hδ,fun t ht=>h (rev t) (by change 1-δ<1-(t:ℝ);linarith)⟩
  finish ε hε := by
    obtain ⟨δ,hδ,h⟩ := A.start ε hε
    refine ⟨δ,hδ,fun t ht=>?_⟩
    change (a.T' (a.T (A.lift (rev t)))).im<ε
    rw [a.L.l _ (A.maps (rev t))]
    exact h (rev t) (by change 1-(t:ℝ)<δ;linarith)

include L hY in
/-- No genuine proper homotopy can move this nontrivial canonical
path off the compact physical core. Staying entirely in one low
collar would contradict the defining nontrivial transition Nt. -/
theorem actual_nontrivial : ¬ PTriv A.path := by
  intro htriv
  obtain ⟨γ,hHom,hAvoid⟩ := htriv (K H L) (Kcompact H L)
  obtain ⟨F,hF,h0,h1⟩ := hHom
  obtain ⟨G,hGm,hGp,hG0,⟨δ,hδ,hLow⟩,⟨ε,hε,hHigh⟩⟩ :=
    marked_homotopy_lift H L hY A hF h0
  letI : PathConnectedSpace J := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Ioo (0:ℝ) 1).isPathConnected ⟨(1/2:ℝ),by norm_num,by norm_num⟩)
  have hγc : Continuous γ := by
    exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).congr (fun t=>h1 t)
  have hγp : IsPreconnected (range γ) := isPreconnected_range hγc
  have hSub : range γ⊆⋃ e,O H L e := by
    rintro _ ⟨t,rfl⟩
    have he := hAvoid t
    simpa [K] using he
  obtain ⟨t₀,ht₀,_⟩ := choose_low_time hδ hδ
  have hγO : γ t₀∈O H L a.e :=
    ⟨G (1,t₀),hLow 1 t₀ ht₀,(hGp 1 t₀).trans (congrArg Subtype.val (h1 t₀))⟩
  let W : Set Y := ⋃ i : {i : ι // i≠a.e},O H L i.val
  have hW : IsOpen W := isOpen_iUnion fun i=>Oopen H L i.val
  have hD : Disjoint (O H L a.e) W := by
    rw [Set.disjoint_left]
    intro z hz hw
    obtain ⟨i,hi⟩ := mem_iUnion.1 hw
    exact Set.disjoint_left.1 (Odisj H L i.2.symm) hz hi
  have hCover : range γ⊆O H L a.e∪W := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.1 (hSub hz)
    by_cases he : i=a.e
    · exact Or.inl (he ▸ hi)
    · exact Or.inr (mem_iUnion.2 ⟨⟨i,he⟩,hi⟩)
  have hAllγ : ∀ t,γ t∈O H L a.e := fun t=>
    hγp.subset_left_of_subset_union (Oopen H L _) hW hD hCover ⟨γ t₀,mem_range_self _,hγO⟩ (mem_range_self t)
  have hAllG (t : J) : G (1,t)∈S (L.k a.e) := by
    let α := PathConnectedSpace.somePath t₀ t
    let b : C(unitInterval,ℂ) := ⟨fun s=>G (1,α s),
      G.continuous.comp (continuous_const.prodMk α.continuous)⟩
    have hb (s : unitInterval) : P a.e (b s)∈P a.e '' S (L.k a.e) := by
      change P a.e (G (1,α s))∈_
      rw [hGp,h1]
      exact hAllγ (α s)
    have hL := L.stays a.e b (fun s=>hGm 1 (α s)) hb (by
      change G (1,α 0)∈S (L.k a.e)
      rw [α.source];exact hLow 1 t₀ ht₀) 1
    change G (1,α 1)∈S (L.k a.e) at hL
    rwa [α.target] at hL
  obtain ⟨t₁,ht₁,_⟩ := choose_high_time hε hε
  exact a.N _ (S_mono (L.half a.e) (hAllG t₁)) (S_mono (L.half a.f) (hHigh 1 t₁ ht₁))

end
end GeneralMultibrot.PrimitiveCanonicalProperNontrivial

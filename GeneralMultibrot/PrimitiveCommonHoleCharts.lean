/-
SPDX-License-Identifier: Apache-2.0
Physical common-hole marking on an exterior and its covering subdomain.
Both universal strips are constructed from one and the same ordinary
normalized exterior chart, so the same-hole inclusion has genuine
degree one. No local connectivity assumption is introduced.
-/
module
public import GeneralMultibrot.PrimitivePhysicalLocalDegreeWidth
public import GeneralMultibrot.PrimitiveActualCompleteDiagram

@[expose] public section
open Set Filter Topology Complex Function Bornology
open scoped Classical
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalCoreArea
namespace GeneralMultibrot.PrimitiveCommonHoleCharts
noncomputable section
set_option maxHeartbeats 3000000

/-- A genuine universal annular end with a *specified* ordinary
normalized exterior marking, retaining both its marked log and
its derivative turn. -/
theorem actual_marked_hole_chart {K Y : Set ℂ} {φ θ : ℂ→ℂ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K) (hKfull : IsPreconnected Kᶜ)
    (hY : IsOpen Y) (hYb : IsBounded Y) (hYc : IsPreconnected Y) (hYK : Y⊆Kᶜ)
    (hnear : ∃ O,IsOpen O∧K⊆O∧O\K⊆Y) :
    ∃ P h,UniversalEnd Y (𝓝ˢ K) θ P h ∧ Turn P h (-1) := by
  obtain ⟨ρ,C⟩ := physical_inner_collar E hYK hYb hnear
  obtain ⟨p,D,_,ps⟩ := bounded_cover hY hYb hYc (C.maps (vertical_middle C.rho_pos))
  obtain ⟨P,h,W⟩ := exists_universal_end hY D ps C
  obtain ⟨lam,hlam,hlim⟩ := E.phi_norm
  refine ⟨P,h,W,inner_turn_of_physical_marking hK hKfull W.af (fun z hz=>hYK (W.af.maps hz)) ?_⟩
  intro y hy hyh a ha
  exact W.physical_winding (fun z hz=>E.theta_maps (hYK hz))
    (fun z hz=>E.right _ (hYK hz)) E.phi_diff
    (fun w hw he=>E.phi_maps hw (he ▸ ha)) hlam hlim y hy hyh

/-- Actual simultaneously marked inner charts for a punctured exterior
and a bounded connected punctured subdomain sharing precisely the
listed compact full holes. The target Sys is complete, including its
true outer end and compact exhaustion. -/
theorem actual_common_hole_system {p : ℕ} {U X : Set ℂ} {K : Fin p→Set ℂ}
    (L : PhysicalHoles U K) (hUb : IsBounded U) (hUs : IsSimplyConnected U)
    (hconn : ∀ i,IsPreconnected (K i)) (hfull : ∀ i,IsPreconnected (K i)ᶜ)
    (hn : ∀ i,(K i).Nontrivial)
    (hXo : IsOpen X) (hXb : IsBounded X) (hXc : IsPreconnected X)
    (hXY : X⊆physicalDomain U K)
    (hnear : ∀ i,∃ O,IsOpen O∧K i⊆O∧O\K i⊆X) :
    ∃ (P : Option (Fin p)→ℂ→ℂ) (h : Option (Fin p)→ℝ)
      (H : Sys (physicalDomain U K) (physicalF U K) P h)
      (R φ θ : Fin p→ℂ→ℂ) (k : Fin p→ℝ),
      IsPreconnected (physicalDomain U K) ∧ EndExhaustion (U:=U) (K:=K) P h ∧
      Turn (P none) (h none) 1 ∧ (∀ i,Turn (P (some i)) (h (some i)) (-1)) ∧
      (∀ i,ExteriorPair (K i) (φ i) (θ i)) ∧
      (∀ i,UniversalEnd X (𝓝ˢ (K i)) (θ i) (R i) (k i)) ∧
      ∀ i,UniversalEnd (physicalDomain U K) (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i)) := by
  let Y := physicalDomain U K
  have hY := L.openDomain
  have hYb : IsBounded Y := hUb.subset sdiff_subset
  have hYc := physical_domain_preconnected L hUs hconn hfull hn
  have hYne := physical_domain_nonempty L hUb hn
  obtain ⟨y,hy⟩ := hYne
  have hYK (i : Fin p) : Y⊆(K i)ᶜ := fun z hz hk=>hz.2 (mem_iUnion.mpr ⟨i,hk⟩)
  have hXK (i : Fin p) : X⊆(K i)ᶜ := hXY.trans (hYK i)
  choose φ θ E using fun i=>exterior_pair_exists (L.compact i) (hconn i) (hfull i) (hn i)
  choose R k A Ai using fun i=>actual_marked_hole_chart (E i) (L.compact i) (hfull i)
    hXo hXb hXc (hXK i) (hnear i)
  have hnearY (i : Fin p) : ∃ O,IsOpen O∧K i⊆O∧O\K i⊆Y := by
    obtain ⟨O,hOo,hKO,hOX⟩ := hnear i
    exact ⟨O,hOo,hKO,hOX.trans hXY⟩
  choose P' h' B Bi using fun i=>actual_marked_hole_chart (E i) (L.compact i) (hfull i)
    hY hYb hYc (hYK i) (hnearY i)
  let i₀ : Fin p := ⟨0,by have := L.two;omega⟩
  obtain ⟨P₀,h₀,A₀,O₀,T₀⟩ := actual_outer_end L.openU hUb hUs
    (L.compact i₀) (hconn i₀) (hfull i₀) (hn i₀)
    (isCompact_iUnion L.compact) (subset_iUnion K i₀) (iUnion_subset L.sub) hYc ⟨y,hy⟩
  let P : Option (Fin p)→ℂ→ℂ := fun e=>e.elim P₀ P'
  let h : Option (Fin p)→ℝ := fun e=>e.elim h₀ h'
  have HA : ∀ e,AF Y (physicalF U K e) (P e) (h e) := by
    rintro (_|i)
    · exact A₀
    · exact (B i).af
  let H := L.sys HA
  refine ⟨P,h,H,R,φ,θ,k,hYc,?_,T₀,Bi,E,A,B⟩
  refine ⟨?_,?_⟩
  · intro t ht
    obtain ⟨O,hO,hO'⟩ := O₀ t ht
    obtain ⟨C,hCU,hCc,hCO⟩ := hO
    refine ⟨C,hCU,hCc,fun z hz=>?_⟩
    have he := hO' ⟨hCO hz.2,hz.1⟩
    exact (image_mono (S_mono (min_le_left _ _))) he
  · intro i t ht
    obtain ⟨O,hO,hO'⟩ := (B i).onto t ht
    obtain ⟨V,hVo,hKV,hVO⟩ := mem_nhdsSet_iff_exists.mp hO
    refine ⟨V,hVo,hKV,fun z hz=>?_⟩
    have he := hO' ⟨hVO hz.1,hz.2⟩
    exact (image_mono (S_mono (min_le_left _ _))) he

end
end GeneralMultibrot.PrimitiveCommonHoleCharts

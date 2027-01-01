/-
Private general-degree Multibrot.
Actual annular-end AF from a genuine holomorphic strip universal
cover, period and actual low-collar marking. The holomorphic lifting
property is derived from covering-space lifting plus actual local
holomorphic inverse, not an independent hypothesis.
-/
module
public import GeneralMultibrot.CanonicalIdealA
public import GeneralMultibrot.BoundedUniversalCoverCore

@[expose] public section
open Set Filter Topology Complex Metric Function
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.BoundedUniversalCoverCore (hol_lift)

/-- Actual AF end system from the true globally defined universal-strip
cover onto its exterior domain and the geometrically marked low
collar. Each required holomorphic lift is constructed uniquely by
actual covering lifting; no arbitrary deck changes occur. -/
theorem af_of_actual_cover {Y : Set ℂ} {N : Filter ℂ}
    {P : ℂ → ℂ} {h : ℝ} (hh : 0 < h)
    (hd : DifferentiableOn ℂ P (S h)) (hder : ∀ z ∈ S h, deriv P z ≠ 0)
    (hm : MapsTo P (S h) Y) (hp : IsCoveringMap hm.restrict)
    (hs : Function.Surjective hm.restrict) (hper : ∀ z ∈ S h, P (z+1) = P z)
    (hlow : ∀ O ∈ N, ∃ ε > 0, ∀ z ∈ S h, z.im < ε → P z ∈ O)
    (hinj : ∃ ε > 0, ∀ z ∈ S h, ∀ w ∈ S h, z.im < ε → w.im < ε →
      P z = P w → ∃ n : ℤ, w = z+n) : AF Y N P h := by
  refine ⟨hh,hd,hm,hder,hper,fun y hy => ?_,?_,hlow,hinj⟩
  · obtain ⟨z,hz⟩ := hs ⟨y,hy⟩
    exact ⟨z,z.2,congrArg Subtype.val hz⟩
  · intro C hCo hCc g hg hgm y₀ hy₀ a ha hPa
    have : ContractibleSpace C := hCc.contractibleSpace ⟨y₀,hy₀⟩
    have : LocallyPathConnectedSpace C := hCo.locallyPathConnectedSpace
    let gC : C(C,Y) :=
      ⟨fun z => ⟨g z,hgm z.2⟩,(continuousOn_iff_continuous_domRestrict.mp hg.continuousOn).subtype_mk _⟩
    obtain ⟨L,⟨hL0,hL⟩,-⟩ := hp.existsUnique_continuousMap_lifts gC
      ⟨y₀,hy₀⟩ ⟨a,ha⟩ (Subtype.ext hPa)
    classical
    let G : ℂ → ℂ := fun z => if hz : z ∈ C then (L ⟨z,hz⟩ : ℂ) else a
    have hG (z : ℂ) (hz : z ∈ C) : G z = (L ⟨z,hz⟩ : ℂ) := dite_eq_left hz
    have hGc : ContinuousOn G C := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp L.continuous).congr fun z => (hG z z.2).symm
    have hGm : MapsTo G C (S h) := fun z hz => by rw [hG z hz]; exact (L _).2
    have hPG : ∀ z ∈ C, P (G z) = g z := fun z hz => by
      rw [hG z hz]
      exact congrArg Subtype.val (congrFun hL ⟨z,hz⟩)
    exact ⟨G,hol_lift hCo (isOpen_S h) hd hder hGc hGm hg hPG,
      hGm,hPG,by rw [hG y₀ hy₀,hL0]⟩

end GeneralMultibrot.CanonicalIdeal

/-
Private general-degree Multibrot. Any true full compact continuum A
in a prescribed bounded open W has an actual bounded simply connected
neighborhood O inside W. The ordinary exterior thin shell gives a
connected complement; taking the component containing A proves this
without filling foreign islands. Then an inner actual full compact
continuum K⊆A has a true one-hole universal AF in O, with full
integer fibers and actual reflected lower ordinary marking.
-/
module
public import GeneralMultibrot.CanonicalActualOneHoleDeckPath
public import GeneralMultibrot.CanonicalFanComponent
public import GeneralMultibrot.CanonicalSingleHoleSeparator

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.BoundedUniversalCoverCore
set_option maxHeartbeats 1800000

/-- An actual small simply connected outer domain containing the whole
fine island and avoiding every foreign compact obstacle already
excluded from W. No local connectivity of A. -/
theorem actual_small_simply_connected_neighborhood {A W : Set ℂ} {ψ ξ : ℂ→ℂ}
    (E : ExteriorPair A ψ ξ) (hA : IsCompact A) (hAc : IsPreconnected A)
    (hAn : A.Nonempty) (hW : IsOpen W) (hWb : IsBounded W) (hAW : A⊆W) :
    ∃ O : Set ℂ,IsOpen O∧IsSimplyConnected O∧IsBounded O∧A⊆O∧O⊆W := by
  obtain ⟨ρ,hρ,hLow⟩ := E.low hW hAW
  let R := Real.exp ρ
  have hR : 1<R := Real.one_lt_exp_iff.mpr hρ
  let N : Set ℂ := A∪(Aᶜ∩{z|‖ξ z‖<R})
  have hN : IsOpen N := by
    refine isOpen_iff_mem_nhds.mpr fun z hz=>?_
    rcases hz with hz|hz
    · filter_upwards [E.near hz hR] with w hw
      by_cases h : w∈A
      · exact Or.inl h
      · exact Or.inr ⟨h,hw h⟩
    · have hh : IsOpen (Aᶜ∩{z|‖ξ z‖<R}) :=
        E.theta_diff.continuousOn.norm.isOpen_inter_preimage hA.isClosed.isOpen_compl isOpen_Iio
      exact mem_of_superset (hh.mem_nhds hz) subset_union_right
  have hAN : A⊆N := subset_union_left
  have hNW : N⊆W := by
    rintro z (hz|hz)
    · exact hAW hz
    · rw [←E.right _ hz.1]
      exact hLow _ (E.theta_maps hz.1) hz.2
  let Out : Set ℂ := {w|R≤‖w‖}
  have hOut : Out=(fun z:ℂ=>(R:ℂ)*z) '' {w:ℂ|1≤‖w‖} := by
    ext w
    constructor
    · intro hw
      have hR0 : 0<R := zero_lt_one.trans hR
      have hR' : (R:ℂ)≠0 := ofReal_ne_zero.mpr hR0.ne'
      refine ⟨w/(R:ℂ),?_,mul_div_cancel₀ _ hR'⟩
      change 1≤‖w/(R:ℂ)‖
      rw [norm_div,norm_real,Real.norm_of_nonneg hR0.le,le_div_iff₀ hR0,one_mul]
      exact hw
    · rintro ⟨z,hz,rfl⟩
      change R≤‖(R:ℂ)*z‖
      rw [norm_mul,norm_real,Real.norm_of_nonneg (zero_lt_one.trans hR).le]
      simpa using mul_le_mul_of_nonneg_left hz (zero_lt_one.trans hR).le
  have hOutC : IsPreconnected Out := by
    rw [hOut]
    exact pre_out.image _ (by fun_prop)
  have hNe : Nᶜ=ψ '' Out := by
    ext z
    constructor
    · intro hz
      have hza : z∉A := fun he=>hz (hAN he)
      have hN' : R≤‖ξ z‖ := le_of_not_gt fun he=>hz (Or.inr ⟨hza,he⟩)
      exact ⟨ξ z,hN',E.right _ hza⟩
    · rintro ⟨w,hw,rfl⟩ hz
      have hwe : w∈exterior := hR.trans_le hw
      rcases hz with h|h
      · exact E.phi_maps hwe h
      · have he : ‖ξ (ψ w)‖<R := h.2
        rw [E.left _ hwe] at he
        exact (not_lt_of_ge hw) he
  have hNfull : IsPreconnected Nᶜ := by
    rw [hNe]
    exact hOutC.image _ (E.phi_diff.continuousOn.mono fun _ hw=>hR.trans_le hw)
  obtain ⟨p,hp⟩ := hAn
  let O := connectedComponentIn N p
  refine ⟨O,hN.connectedComponentIn,simply_connected_component_full_complement hN
      (hWb.subset hNW) hNfull (hAN hp),hWb.subset ((connectedComponentIn_subset _ _).trans hNW),
      hAc.subset_connectedComponentIn hp hAN,(connectedComponentIn_subset _ _).trans hNW⟩

/-- The true one-hole ordinary-marked universal cover inside this
actual outer neighborhood, retaining the existing inner exterior
pair so its marks compare to the global coarse marks. -/
theorem actual_one_hole_universal_end {K U : Set ℂ} {φ θ : ℂ→ℂ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K) (hKn : K.Nonempty)
    (hU : IsOpen U) (hUs : IsSimplyConnected U) (hUb : IsBounded U) (hKU : K⊆U) :
    ∃ P h,∃ A : UniversalEnd (U\K) (𝓝ˢ K) θ P h,
      (∀ z∈S h,∀ w∈S h,P z=P w→∃ n : ℤ,w=z+n)∧Nonempty (ReflectedOrdinaryEnd θ P h) := by
  let Y := U\K
  have hY : IsOpen Y := hU.sdiff hK.isClosed
  have hYb : IsBounded Y := hUb.subset sdiff_subset
  have hYc := E.conn_sdiff hK.isClosed hU hUs.isPathConnected.isConnected.isPreconnected hKU
  obtain ⟨ρ,C⟩ := physical_inner_collar (Y:=Y) E (fun _ hz=>hz.2) hYb ⟨U,hU,hKU,subset_rfl⟩
  obtain ⟨p,B,_,ps⟩ := bounded_cover hY hYb hYc (C.maps (vertical_middle C.rho_pos))
  obtain ⟨P,h,A⟩ := exists_universal_end hY B ps C
  exact ⟨P,h,A,single_hole_fibers hU hUs hUb hK hKU hKn E A,
    actual_ordinary_reflected_log E (show Y⊆Kᶜ from fun _ hz=>hz.2) A⟩

end GeneralMultibrot.CanonicalFullContinuum

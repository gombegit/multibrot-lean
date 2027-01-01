/-
Private general-degree Multibrot. The actual global dynamical Böttcher
pair itself satisfies the full canonical conformal exterior interface,
without any boundary continuity or local-connectivity hypothesis.
-/
module
public import GeneralMultibrot.CanonicalFullContinuumExterior
public import GeneralMultibrot.RigidityExteriorNormalization

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)
noncomputable section
namespace GeneralMultibrot.ActualCanonicalExteriorPair
set_option maxHeartbeats 1100000

theorem tends_cobounded_of_principal_normalization {g:ℂ→ℂ}
    (h:Tendsto (fun z=>g z-z) (cobounded ℂ) (𝓝 0)) :
    Tendsto g (cobounded ℂ) (cobounded ℂ) := by
  rw [←tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop.2 (fun R=>?_ )
  have hn:Tendsto (fun z:ℂ=>‖z‖) (cobounded ℂ) atTop:=tendsto_norm_cobounded_atTop
  have hsmall:∀ᶠ z:ℂ in cobounded ℂ,‖g z-z‖<1:=h.norm.eventually (Iio_mem_nhds (by norm_num:‖(0:ℂ)‖<1))
  filter_upwards [hsmall,hn.eventually_ge_atTop (R+1)] with z h1 h2
  have h3:=norm_sub_le (g z) (g z-z)
  rw [sub_sub_cancel] at h3
  linarith

theorem actual_global_exterior_pair {d:ℕ} (hd:2≤d) {c:ℂ}
    (hc:c∈multibrotSet d) :
    ExteriorPair (filledJuliaSet d c) (globalChi d hd c) (globalPhi d hd c) := by
  have hG0:=greenPotential_zero_of_mem hd hc
  have hdom (z:ℂ) (hz:z∈(filledJuliaSet d c)ᶜ):(c,z)∈dynamicalDomain d:=by
    change greenPotential d c 0<greenPotential d c z
    rw [hG0];exact greenPotential_pos_of_not_mem_filled hd hz
  have hround (w:ℂ) (hw:w∈exterior):(c,w)∈dynamicalRound d:=by
    change Real.exp (greenPotential d c 0)<‖w‖
    rwa [hG0,Real.exp_zero]
  refine ⟨globalChi_holomorphic d hd hc,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←actual_domain_eq_basin d hd hc]
    exact differentiableOn_globalPhi d hd c
  · intro w hw
    have e: (c,globalChi d hd c w)∈dynamicalDomain d:=(globalChart d hd).chi_maps (c,w) (hround w hw)
    change globalChi d hd c w∈{z:ℂ|greenPotential d c 0<greenPotential d c z} at e
    rwa [actual_domain_eq_basin d hd hc] at e
  · intro z hz
    change 1<‖globalPhi d hd c z‖
    rw [show ‖globalPhi d hd c z‖=Real.exp (greenPotential d c z) from (globalChart d hd).phi_norm (c,z) (hdom z hz)]
    exact Real.one_lt_exp_iff.2 (greenPotential_pos_of_not_mem_filled hd hz)
  · exact fun w hw=>(globalChart d hd).phi_chi (c,w) (hround w hw)
  · exact fun z hz=>(globalChart d hd).chi_phi (c,z) (hdom z hz)
  · exact tends_cobounded_of_principal_normalization (globalChi_principal_normalization d hd hc)
  · exact tends_cobounded_of_principal_normalization (global_principal_normalization d hd c)
  · refine ⟨1,one_ne_zero,?_⟩
    have h:=(globalChi_principal_normalization d hd hc).mul
      (show Tendsto (fun z:ℂ=>z⁻¹) (cobounded ℂ) (𝓝 0) from tendsto_inv₀_cobounded)
    have h':Tendsto (fun z:ℂ=>1+(globalChi d hd c z-z)*z⁻¹) (cobounded ℂ) (𝓝 1):=by
      simpa using h.const_add 1
    refine h'.congr' ?_
    filter_upwards [eventually_ne_zero_cobounded] with z hz
    field_simp
    <;> ring

end GeneralMultibrot.ActualCanonicalExteriorPair

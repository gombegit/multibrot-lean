/- Global marked exterior extension on a literal reciprocal compact
collar, and subsequent support-localized inner hybrid overwrite.
The outer collar need not be round in physical coordinates. -/
module
public import GeneralMultibrot.ActualAKLSCompactQCFragment
public import GeneralMultibrot.ActualAKLSQCFragmentInCell
public import GeneralMultibrot.ActualAKLSRadiusSeedBundle

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open NoWanderingDomains GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualAKLSCompactQCFragment
open GeneralMultibrot.ActualAKLSQCFragmentInCell
open GeneralMultibrot.ActualAKLSInversionLocalQC

namespace GeneralMultibrot.ActualPrimitiveExternalGlobalPatch
set_option maxHeartbeats 2600000

/-- In the reciprocal plane the whole physical exterior, including
infinity, is a compact disk. The already proved compact univalent
extension gives an actual exterior extension agreeing all the way
to infinity; shrinking to a much larger unrelated round radius
would not suffice here. -/
theorem actual_reciprocal_compact_exterior_extension
    {J:ℂ→ℂ}{U C:Set ℂ}(hU:IsOpen U)(hUs:IsSimplyConnected U)
    (hUb:Bornology.IsBounded U)(hC:IsCompact C)(h0:(0:ℂ)∈C)(hCU:C⊆U)
    {g:ℂ→ℂ}(hg:DifferentiableOn ℂ g U)(hgi:InjOn g U)(hg0:g 0=0)
    {O:Set ℂ}(hInv:∀z∈O,z⁻¹∈C∧z≠0∧g z⁻¹=(J z)⁻¹):
    ∃G:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic G β∧EqOn G J O:=by
  obtain ⟨A,α,hA,⟨V,hV,hCV,hVU,hEq⟩,R,hOut⟩:=
    actual_globalize_compact_univalent_supported hU hUs hUb hC
      ⟨0,h0⟩ hCU hg hgi
  have hA0:A 0=0:=(hEq (hCV h0)).trans hg0
  let S:=max R 1
  have hS:0<S:=zero_lt_one.trans_le (le_max_right R 1)
  obtain ⟨β,hB,_,_⟩:=actual_inversion_conj_compact_QC hA hA0 hS
    (fun z hz=>hOut z ((le_max_left R 1).trans hz))
  let G:=hB.1.1.homeomorph (invConj A)
  refine ⟨G,β,hB,?_⟩
  intro z hz
  obtain ⟨hzC,hz0,hJ⟩:=hInv z hz
  change (A z⁻¹)⁻¹=J z
  rw[hEq (hCV hzC),hJ,inv_inv]

/-- Preserve the entire exterior map and the same literal hybrid
near the filled set. The support is contained strictly inside the
actual source cell, not merely inside a huge round disk. -/
theorem actual_hybrid_overwrite_inside_actual_cell
    {U L:Set ℂ}(hU:IsOpen U)(hUs:IsSimplyConnected U)
    (hUb:Bornology.IsBounded U)(hL:IsCompact L)(hLn:L.Nonempty)(hLU:L⊆U)
    {G H:ℂ≃ₜℂ}{βG βH:BeltramiCoeff}
    (hG:IsQCAnalytic G βG)(hH:IsQCAnalytic H βH)
    (hHU:H '' L⊆G '' U):
    ∃A:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic A β∧
      (∃V:Set ℂ,IsOpen V∧L⊆V∧EqOn A H V)∧EqOn A G Uᶜ:=by
  have hGH:hG.1.1.homeomorph (⇑G)=G:=Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨βI,hI⟩:=hG.inverse_isQCAnalytic
  rw[hGH] at hI
  have hI':IsQCAnalytic G.symm βI:=hI
  obtain ⟨α,hα⟩:=qc_comp hI' hH
  let Q:ℂ→ℂ:=G.symm∘H
  have hQ:IsQCAnalytic Q α:=hα
  have hQU:Q '' L⊆U:=by
    rintro z ⟨w,hw,rfl⟩
    obtain ⟨v,hv,he⟩:=hHU ⟨w,hw,rfl⟩
    change G.symm (H w)∈U
    rw[←he,G.symm_apply_apply]
    exact hv
  obtain ⟨T,δ,hT,⟨V,hV,hLV,hTV⟩,C,hC,hCU,hOff⟩:=
    actual_QC_fragment_inside_cell hU hUs hUb hL hLn hLU hQ hQU
  obtain ⟨β,hA⟩:=qc_comp hG hT
  let A:=hA.1.1.homeomorph (G∘T)
  refine ⟨A,β,hA,⟨V,hV,hLV,?_⟩,?_⟩
  · intro z hz
    change G (T z)=H z
    rw[hTV hz]
    exact G.apply_symm_apply (H z)
  · intro z hz
    change G (T z)=G z
    rw[hOff z (fun h=>hz (hCU h))]

end GeneralMultibrot.ActualPrimitiveExternalGlobalPatch

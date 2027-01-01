/- AL6.5 exact actual global flower-class comparison. Two genuine
global vertical representatives staying in the same physical
old annular cell and ending on the same actual Green gate have
identical oriented ideal arc classes, by the real local lift and
actual proper-homotopy classification. This is the precise
gate-specific equivalence, not a claim that all vertical paths
through an old cell have the same class. -/
module
public import GeneralMultibrot.ActualALCutCellLocalAccess
public import GeneralMultibrot.PrimitiveCanonicalProperClass
public import GeneralMultibrot.CanonicalActualALClassType

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalActualALClassType
open GeneralMultibrot.ActualCutCellSetup GeneralMultibrot.ActualALCutCellLocalAccess GeneralMultibrot.ActualALCutCellSameGate
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualGlobalGateCount
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualGlobalGateCapIncidence
noncomputable section
namespace GeneralMultibrot.ActualALGlobalGateArcEqv
set_option maxHeartbeats 2900000

/-- A genuine proper strip representative of a true canonical
flower arc supplies the marked path data used by the actual
proper-homotopy equivalence theorem. -/
def actual_global_marked_path_of_proper {ι:Type}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (HS:Sys Y N P h)(a:Arc P h)(α:ProperIdealPath (h a.e) 0 (h a.e) univ a.J):
    MarkedPath (Y:=Y) a := by
  let j: Ioo (0:ℝ) 1→I:=fun t=>⟨t.1,t.2.1.le,t.2.2.le⟩
  have hj:Continuous j:=continuous_subtype_val.subtype_mk _
  have hInt(t:Ioo (0:ℝ) 1):j t∈Ioo (0:I) 1:=t.2
  let f:C(Ioo (0:ℝ) 1,ℂ):=⟨α.path∘j,α.path.continuous.comp hj⟩
  have hf(t:Ioo (0:ℝ) 1):f t∈S (h a.e):=α.interior _ (hInt t)
  refine ⟨fun t=>⟨P a.e (f t),(HS.af a.e).maps (hf t)⟩,f,hf,fun _=>rfl,?_,?_⟩
  · intro ε hε
    have he:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),((actualProperPath α).extend t).im<ε:=
      ((continuous_im.continuousAt.tendsto.comp ((actual_proper_lower_start_limit α).mono_right nhdsWithin_le_nhds))).eventually
        (gt_mem_nhds (by simpa using hε))
    obtain ⟨W,hW,hSub⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
    obtain ⟨δ,hδ,hδW⟩:=Metric.mem_nhds_iff.mp hW
    refine ⟨δ,hδ,fun t ht=>?_⟩
    have hV:t.1∈ball (0:ℝ) δ:=by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos t.2.1];exact ht
    have e:=hSub ⟨hδW hV,t.2.1⟩
    change ((actualProperPath α).extend (t:ℝ)).im<ε at e
    rw [Path.extend_apply _ (j t).2] at e
    exact e
  · intro ε hε
    obtain ⟨_,_,_,_,C⟩:=HS.cf a.L a.N
    obtain ⟨v,hv⟩:=C.lim_up a.L.m α.finish.1
    have hRep:α.path 1=((α.path 1).re:ℂ)+(h a.e)*Complex.I:=by apply Complex.ext <;> simp [α.finish.2]
    rw [←hRep] at hv
    have hEnd:=hv.comp (actual_AL_terminal_strip_limit α)
    have he:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),(a.T ((actualProperPath α).extend t)).im<ε:=
      ((continuous_im.tendsto (v:ℂ)).comp hEnd).eventually
        (gt_mem_nhds (show (v:ℂ).im<ε by simpa using hε))
    obtain ⟨W,hW,hSub⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
    obtain ⟨δ,hδ,hδW⟩:=Metric.mem_nhds_iff.mp hW
    refine ⟨δ,hδ,fun t ht=>?_⟩
    have hV:t.1∈ball (1:ℝ) δ:=by
      rw [mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr t.2.2)]
      linarith
    have e:=hSub ⟨hδW hV,t.2.2⟩
    change (a.T ((actualProperPath α).extend (t:ℝ))).im<ε at e
    rw [Path.extend_apply _ (j t).2] at e
    exact e

theorem actual_global_vertical_same_gate_eqv {d:ℕ}(hd:2≤d){c a₀:ℂ}(hc:c∈multibrotSet d)
    {H:ℝ}(hH:0<H){X K Y:Set ℂ}(hX:X.Finite)
    (hOld:∀x∈X,∃p,ExactPeriodicPoint d c x p∧1<‖cycleMultiplier d c x p‖)
    (hK:IsCompact K)(hKΩ:K⊆cell d hd c X H a₀)
    (B:CutCell hd c X (cell d hd c X H a₀) K H)
    (hKY:Disjoint K Y)(hΩY:cell d hd c X H a₀\K⊆Y)
    (hY:IsOpen Y)(hYHeight:∀z∈Y,greenPotential d c z<H)
    (g:↥(gatePairs hd c X (cell d hd c X H a₀) H))
    {ι:Type}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (HS:Sys Y N P h)(LS:LowSystem HS)(a b:Arc P h)
    {θ θ':ℂ→ℂ}(A:UniversalEnd Y (𝓝ˢ K) θ (P a.e) (h a.e))
    (A':UniversalEnd Y (𝓝ˢ K) θ' (P b.e) (h b.e))
    (α:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    (β:ProperIdealPath (h b.e) 0 (h b.e) univ b.J)
    (hα:∀t∈Ioo (0:I) 1,P a.e (α.path t)∈cell d hd c X H a₀\K)
    (hβ:∀t∈Ioo (0:I) 1,P b.e (β.path t)∈cell d hd c X H a₀\K)
    {u v:ℂ}(hu:u∈physicalStrip hd c '' ({H}×ˢIoo g.1.1 g.1.2))
    (hv:v∈physicalStrip hd c '' ({H}×ˢIoo g.1.1 g.1.2))
    (hFar:Tendsto (P a.e∘(actualProperPath α).extend) (𝓝[<] (1:ℝ)) (𝓝 u))
    (hFar':Tendsto (P b.e∘(actualProperPath β).extend) (𝓝[<] (1:ℝ)) (𝓝 v)):
    a.Eqv b:=by
  have hΩ:IsOpen (cell d hd c X H a₀):=
    (truncatedCuts_closed_connected hd hc hX hOld hH).1.isOpen_compl.connectedComponentIn
  have hCap:physicalStrip hd c '' ({H}×ˢIoo g.1.1 g.1.2)⊆frontier (cell d hd c X H a₀):=
    (image_mono (Set.prod_mono (Subset.rfl) Ioo_subset_Icc_self)).trans
      (actual_closed_gate_cap_in_frontier hd hc hX hOld hH g)
  obtain ⟨α₀,hα₀,hαp⟩:=actual_cutcell_global_to_local_proper B hΩ hK hKΩ A hΩY α hα (hCap hu) hFar
  obtain ⟨β₀,hβ₀,hβp⟩:=actual_cutcell_global_to_local_proper B hΩ hK hKΩ A' hΩY β hβ (hCap hv) hFar'
  obtain ⟨F,hF,hF0,hF1⟩:=actual_cutcell_same_gate_homotopy hd hc hH hX hOld hK B hKY hΩY hYHeight g α₀ β₀
    (hα₀.symm ▸ hu) (hβ₀.symm ▸ hv)
  let U:=actual_global_marked_path_of_proper HS a α
  let V:=actual_global_marked_path_of_proper HS b β
  apply actual_homotopy_eqv HS LS hY U V
  refine ⟨F,hF,fun t=>Subtype.ext ?_,fun t=>Subtype.ext ?_⟩
  · rw [hF0,hαp _ t.2]
    rfl
  · rw [hF1,hβp _ t.2]
    rfl

end GeneralMultibrot.ActualALGlobalGateArcEqv

/- AL6.5. Actual CutCell gate class equivalence. The true
local annular coordinates of two access paths terminating in the
same actual physical Green cap can differ by an arbitrary deck
turn; the true boundary path lift selects that turn, and the
convex local proper homotopy remains proper in the whole global
flower complement. No old-center boundary is filled in. -/
module
public import GeneralMultibrot.ActualALGateBoundaryLift
public import GeneralMultibrot.ActualALSameGateProperHomotopy
public import GeneralMultibrot.ActualCutCellSetup
public import GeneralMultibrot.ActualGlobalGateCapIncidence

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.ActualCutCellSetup GeneralMultibrot.ActualAnnularGateCuts
open GeneralMultibrot.ActualALGateBoundaryLift GeneralMultibrot.ActualALSameGateProperHomotopy
open GeneralMultibrot.ActualGlobalGateCapIncidence GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualGlobalGateCount GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalBoettcher
noncomputable section
namespace GeneralMultibrot.ActualALCutCellSameGate
set_option maxHeartbeats 2600000

theorem actual_cutcell_horizontal_upper_limit {d:ℕ}{hd:2≤d}{c:ℂ}{X Ω K:Set ℂ}{H:ℝ}
    (B:CutCell hd c X Ω K H)(a:ℝ):
    Tendsto (fun z=>B.R (-Complex.I*z)) (𝓝[S B.h] ((a:ℂ)+(B.h:ℂ)*Complex.I)) (𝓝 (B.Q (-a))) := by
  have ht:Tendsto (fun z:ℂ=>-Complex.I*z) (𝓝[S B.h] ((a:ℂ)+(B.h:ℂ)*Complex.I))
      (𝓝[verticalStrip B.h] ((B.h:ℂ)+((-a:ℝ):ℂ)*Complex.I)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have e:-Complex.I*((a:ℂ)+(B.h:ℂ)*Complex.I)=(B.h:ℂ)+((-a:ℝ):ℂ)*Complex.I:=by
        push_cast
        linear_combination -(B.h:ℂ)*Complex.I_sq
      rw [←e]
      exact ((continuous_const.mul continuous_id).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact rotate_to_vertical hz
  exact (B.Qlimit (-a)).comp ht

theorem actual_cutcell_same_gate_homotopy {d:ℕ}(hd:2≤d){c a:ℂ}(hc:c∈multibrotSet d)
    {H:ℝ}(hH:0<H){X K Y:Set ℂ}(hX:X.Finite)
    (hOld:∀x∈X,∃p,ExactPeriodicPoint d c x p∧1<‖cycleMultiplier d c x p‖)
    (hK:IsCompact K)
    (B:CutCell hd c X (cell d hd c X H a) K H)
    (hKY:Disjoint K Y)(hΩY:cell d hd c X H a\K⊆Y)
    (hYHeight:∀z∈Y,greenPotential d c z<H)
    (g:↥(gatePairs hd c X (cell d hd c X H a) H))
    (α β:ProperIdealPath B.h 0 B.h univ univ)
    (hα:B.Q (-(α.path 1).re)∈physicalStrip hd c '' ({H}×ˢIoo g.1.1 g.1.2))
    (hβ:B.Q (-(β.path 1).re)∈physicalStrip hd c '' ({H}×ˢIoo g.1.1 g.1.2)):
    ∃ F:I×(Ioo (0:ℝ) 1)→Y,IsProperMap F∧
      (∀t:Ioo (0:ℝ) 1,(F (0,t):ℂ)=B.R (-Complex.I*α.path ⟨t.1,t.2.1.le,t.2.2.le⟩))∧
      ∀t:Ioo (0:ℝ) 1,(F (1,t):ℂ)=B.R (-Complex.I*β.path ⟨t.1,t.2.1.le,t.2.2.le⟩):=by
  let Ω:=cell d hd c X H a
  let P:ℂ→ℂ:=fun z=>B.R (-Complex.I*z)
  let Q:ℝ→ℂ:=fun x=>B.Q (-x)
  let G:=physicalStrip hd c '' ({H}×ˢIoo g.1.1 g.1.2)
  have hΩ:IsOpen Ω:=(truncatedCuts_closed_connected hd hc hX hOld hH).1.isOpen_compl.connectedComponentIn
  let A:=actual_annular_as_lower_AF (hΩ.sdiff hK.isClosed) B.ann B.onto B.fibers B.low
  have hQc:Continuous Q:=B.Qcontinuous.comp continuous_neg
  have hFib(s t:ℝ):Q s=Q t↔∃n:ℤ,t=s+n:=by
    dsimp[Q]
    rw [B.Qfibers]
    constructor
    · rintro ⟨n,hn⟩
      exact ⟨-n,by push_cast;linarith⟩
    · rintro ⟨n,hn⟩
      exact ⟨-n,by push_cast;linarith⟩
  have hGR:G⊆range Q:=by
    intro z hz
    have hzFr:=actual_closed_gate_cap_in_frontier hd hc hX hOld hH g
      (image_mono (Set.prod_mono (Subset.rfl) Ioo_subset_Icc_self) hz)
    obtain ⟨v,hv⟩:=B.Qsurj z hzFr
    exact ⟨-v,by dsimp [Q];rwa [neg_neg]⟩
  obtain ⟨⟨uH,u⟩,⟨huH,hu⟩,he⟩:=hα
  obtain ⟨⟨vH,v⟩,⟨hvH,hv⟩,hf⟩:=hβ
  change uH=H at huH
  change vH=H at hvH
  subst uH
  subst vH
  have e₀:Q (α.path 1).re=physicalStrip hd c (H,u):=he.symm
  have e₁:Q (β.path 1).re=physicalStrip hd c (H,v):=hf.symm
  let f:I→ℝ×ℝ:=fun t=>(H,(1-(t:ℝ))*u+(t:ℝ)*v)
  have hfC:Continuous f:=by fun_prop
  have hfS:∀t:I,f t∈{H}×ˢIoo g.1.1 g.1.2:=by
    intro t
    refine ⟨rfl,?_⟩
    have h:=convex_Ioo (𝕜:=ℝ) g.1.1 g.1.2 hu hv
      (show 0≤1-(t:ℝ) by linarith [t.2.2]) t.2.1 (by ring)
    simpa only [smul_eq_mul] using h
  have hfP:Continuous (physicalStrip hd c∘f):=(continuousOn_physicalStrip hd hc).comp_continuous hfC
    (fun t=>hH)
  let γ:Path (Q (α.path 1).re) (Q (β.path 1).re):=
    ⟨⟨physicalStrip hd c∘f,hfP⟩,by simp [f,e₀],by simp [f,e₁]⟩
  have hγ:∀t:I,γ t∈G:=fun t=>⟨f t,hfS t,rfl⟩
  obtain ⟨n,hn⟩:=actual_boundary_gate_path_lift hQc hFib γ hγ hGR
  let J:=uIcc (α.path 1).re ((β.path 1).re+n)
  let α':ProperIdealPath B.h 0 B.h univ J:=
    ⟨α.path,α.interior,α.start,⟨left_mem_uIcc,α.finish.2⟩⟩
  let β':ProperIdealPath B.h 0 B.h univ J:=
    ⟨⟨fun t=>β.path t+n,β.path.continuous.add continuous_const⟩,
      fun t ht=>add_mem (β.interior t ht) n,⟨trivial,by simpa using β.start.2⟩,
      ⟨by simpa[J] using (right_mem_uIcc (a:=(α.path 1).re) (b:=((β.path 1).re+n))),by simpa using β.finish.2⟩⟩
  have hQout(x:ℝ)(hx:x∈J):Q x∉Y:=by
    obtain ⟨⟨s,θ⟩,⟨hs,hθ⟩,he⟩:=hn ⟨x,hx,rfl⟩
    change s=H at hs
    subst s
    have hEq:greenPotential d c (Q x)=H:=by rw [←he,physicalStrip_green hd hc hH]
    exact fun hy=>(hYHeight _ hy).ne hEq
  obtain ⟨F,hF,hF0,hF1⟩:=actual_same_gate_proper_homotopy hKY hΩY A (convex_uIcc _ _) hQout
    (fun x _=>actual_cutcell_horizontal_upper_limit B x) α' β'
  refine ⟨F,hF,hF0,fun t=>?_⟩
  rw [hF1]
  change P (β.path ⟨t.1,t.2.1.le,t.2.2.le⟩+n)=P (β.path ⟨t.1,t.2.1.le,t.2.2.le⟩)
  exact A.per (β.interior _ t.2) n

end GeneralMultibrot.ActualALCutCellSameGate

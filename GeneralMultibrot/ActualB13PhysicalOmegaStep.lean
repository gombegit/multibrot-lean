/- The recursive actual B13 outer-access step. The old
literal arm, its chart radial bridge, and the actual selected
middle metric path τ form one full path in the physical
positive-postcritical complement. The new ω is obtained by
the genuine child-chart radial push. Thus Side.step is a
derived homotopy, not a separately chosen class. -/
module
public import GeneralMultibrot.ActualB13PhysicalSideRegionAvoidance
public import GeneralMultibrot.ActualB13PhysicalCapFromRayPt
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualB13LandedPathClass
set_option maxHeartbeats 3300000
local notation "I₁"=>Icc (0:ℝ) 1

theorem FullPath.mono {U V:Set ℂ}{x y:ℂ}{g:ℝ→ℂ}(G:FullPath U x y g)(hUV:U⊆V):FullPath V x y g:=
  ⟨G.1,G.2.1.mono_right hUV,G.2.2⟩

def physicalChartRadial (χ:ℂ≃ₜℂ)(Λ:ℝ)(t:ℝ):ℂ:=χ.symm ((1-t*(1-1/Λ):ℝ):ℂ)

theorem actual_chart_radial_bridge_path (χ:ℂ≃ₜℂ){Λ:ℝ}(hΛ:1≤Λ):
    FullPath {z:ℂ|1≤Λ*‖χ z‖∧‖χ z‖≤1}
      (χ.symm 1) (χ.symm ((1/Λ:ℝ):ℂ)) (physicalChartRadial χ Λ):=by
  have hL0:0<Λ:=zero_lt_one.trans_le hΛ
  have hL1:0≤1-1/Λ:=sub_nonneg.2 ((div_le_one hL0).2 hΛ)
  have hL2:0≤1/Λ:=(one_div_pos.2 hL0).le
  refine ⟨χ.symm.continuous.comp_continuousOn (by fun_prop),?_,?_,?_⟩
  · intro t ht
    have hA:1/Λ≤1-t*(1-1/Λ):=by nlinarith[mul_nonneg (sub_nonneg.2 ht.2) hL1]
    have hB:1-t*(1-1/Λ)≤1:=by nlinarith[mul_nonneg ht.1 hL1]
    change 1≤Λ*‖χ (physicalChartRadial χ Λ t)‖∧‖χ (physicalChartRadial χ Λ t)‖≤1
    rw[physicalChartRadial,χ.apply_symm_apply,norm_real,Real.norm_of_nonneg (hL2.trans hA)]
    constructor
    · have h:=mul_le_mul_of_nonneg_left hA hL0.le
      rwa[mul_one_div_cancel hL0.ne'] at h
    · exact hB
  · simp[physicalChartRadial]
  · simp[physicalChartRadial]

def physicalHighJoin {d:ℕ}(hd:2≤d)(c:ℂ)(s e:ℝ×ℝ)(t:ℝ):ℂ:=
  directPhysicalStrip hd c ((1-t)*s.1+t*e.1,(1-t)*s.2+t*e.2)

theorem actual_high_join_path {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {δ:ℝ}(hδ:0<δ){s e:ℝ×ℝ}(hs:δ≤s.1)(he:δ≤e.1):
    FullPath ({z:ℂ|δ≤greenPotential d c z}∩(positivePostcritical d c)ᶜ)
      (directPhysicalStrip hd c s) (directPhysicalStrip hd c e) (physicalHighJoin hd c s e):=by
  let f:ℝ→ℝ×ℝ:=fun t=>((1-t)*s.1+t*e.1,(1-t)*s.2+t*e.2)
  have hF:Continuous f:=by dsimp[f];fun_prop
  have hG(t:ℝ)(ht:t∈I₁):δ≤(f t).1:=by
    dsimp[f]
    have h1:=mul_le_mul_of_nonneg_left hs (sub_nonneg.2 ht.2)
    have h2:=mul_le_mul_of_nonneg_left he ht.1
    linarith
  have hP(t:ℝ)(ht:t∈I₁):0<(f t).1:=hδ.trans_le (hG t ht)
  refine ⟨(continuousOn_directPhysicalStrip hd hc).comp hF.continuousOn (fun t ht=>hP t ht),?_,?_,?_⟩
  · intro t ht
    have hEq:greenPotential d c (physicalHighJoin hd c s e t)=(f t).1:=directPhysicalStrip_green hd hc (hP t ht)
    refine ⟨?_ ,?_⟩
    · change δ≤greenPotential d c (physicalHighJoin hd c s e t)
      rw[hEq];exact hG t ht
    · intro hBad
      have h0:=greenPotential_zero_of_mem_filled hd (actual_positive_postcritical_in_filled hd hc hBad)
      rw[hEq] at h0
      exact (hP t ht).ne' h0
  · simp[physicalHighJoin]
  · simp[physicalHighJoin]

/-- The returned new omega is literal radial push of the
same old path and the same given real metric τ. All full
orbit avoidance follows from the actual side-scale geometry. -/
theorem actual_physical_omega_step {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {ι κ:Type*}
    (χ:ι→ℂ≃ₜℂ)(Ψ:κ→ℂ≃ₜℂ)(par:κ→ι)
    {r Λ δ:ℝ}(hr:1<r)(hΛ:r≤Λ)(hδ:0<δ)
    (hSib:∀i i':ι,i≠i'→∀z,‖χ i z‖ < r → r ≤ ‖χ i' z‖)
    (hSib':∀j j':κ,j≠j'→∀z,‖Ψ j z‖ < r → r ≤ ‖Ψ j' z‖)
    (hNest:∀j:κ,∀z,‖Ψ j z‖ < r → Λ*‖χ (par j) z‖≤1/r)
    (hMark:∀z∈positivePostcritical d c,∃i:ι,Λ*‖χ i z‖≤1/r)
    (hMark':∀z∈positivePostcritical d c,∃j:κ,Λ*‖Ψ j z‖≤1/r)
    (hFar:∀z:ℂ,δ≤greenPotential d c z→∀j:κ,1≤‖Ψ j z‖)
    (j:κ){s e:ℝ×ℝ}(hs:δ≤s.1)(he:δ≤e.1)
    {ω τ:ℝ→ℂ}
    (O:FullPath ({z:ℂ|1≤‖χ (par j) z‖}∩(positivePostcritical d c)ᶜ)
      (directPhysicalStrip hd c e) ((χ (par j)).symm 1) ω)
    (T:FullPath {z:ℂ|Λ*‖χ (par j) z‖<r∧∀j':κ,par j'=par j→1/r<‖Ψ j' z‖}
      ((χ (par j)).symm ((1/Λ:ℝ):ℂ)) ((Ψ j).symm 1) τ):
    let γ:=join (physicalHighJoin hd c s e) (join ω (join (physicalChartRadial (χ (par j)) Λ) τ))
    FullPath ({z:ℂ|1≤‖Ψ j z‖}∩(positivePostcritical d c)ᶜ)
      (directPhysicalStrip hd c s) ((Ψ j).symm 1) (chartPush (Ψ j)∘γ)∧
    Lnd (positivePostcritical d c)ᶜ (chartPush (Ψ j)∘γ) γ:=by
  intro γ
  let P: Set ℂ:={z:ℂ|1/r<‖Ψ j z‖}∩(positivePostcritical d c)ᶜ
  have hL:1≤Λ:=hr.le.trans hΛ
  have hR:1/r<1:=(div_lt_one (show 0<r by linarith)).2 hr
  have hJ:FullPath P (directPhysicalStrip hd c s) (directPhysicalStrip hd c e)
      (physicalHighJoin hd c s e):=
    (actual_high_join_path hd hc hδ hs he).mono (fun z hz=>⟨hR.trans_le (hFar z hz.1 j),hz.2⟩)
  have hO:FullPath P (directPhysicalStrip hd c e) ((χ (par j)).symm 1) ω:=
    O.mono (fun z hz=>⟨(hR.trans hr).trans_le (actual_chart_outer_excludes_child hr (hNest j)
      (hz.1.trans (le_mul_of_one_le_left (norm_nonneg _) hL))),hz.2⟩)
  have hG:FullPath P ((χ (par j)).symm 1) ((χ (par j)).symm ((1/Λ:ℝ):ℂ))
      (physicalChartRadial (χ (par j)) Λ):=
    (actual_chart_radial_bridge_path _ hL).mono (fun z hz=>⟨
      (hR.trans hr).trans_le (actual_chart_outer_excludes_child hr (hNest j) hz.1),
      actual_chart_ring_avoids_all_marks χ hr hΛ hSib hMark (par j)
        (hR.trans_le hz.1) (hz.2.trans_lt hr)⟩)
  have hT:FullPath P ((χ (par j)).symm ((1/Λ:ℝ):ℂ)) ((Ψ j).symm 1) τ:=
    T.mono (fun z hz=>⟨hz.2 j rfl,actual_chart_child_piece_avoids_all_marks
      χ Ψ par hr hΛ hSib hNest hMark' (par j) hz.1 hz.2⟩)
  have hγ:FullPath P (directPhysicalStrip hd c s) ((Ψ j).symm 1) γ:=hJ.cat (hO.cat (hG.cat hT))
  have hStart:1≤‖Ψ j (directPhysicalStrip hd c s)‖:=
    (hJ.2.2.1 ▸ hFar _ ((actual_high_join_path hd hc hδ hs he).2.1 zI).1 j)
  have hEnd:1≤‖Ψ j ((Ψ j).symm 1)‖:=by simp
  obtain ⟨hP,hC⟩:=actual_chart_radial_push_class (Ψ j) hr
    (fun z h1 h2=>actual_chart_push_band_avoids_all_marks Ψ hr hΛ hSib' hMark' j h1 h2) hγ hStart hEnd
  exact ⟨hP,hC.symm⟩

end GeneralMultibrot.ActualB13LandedPathClass
